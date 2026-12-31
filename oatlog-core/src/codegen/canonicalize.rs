use crate::{
    codegen::{
        CodegenCtx, aggregate, analysis, best_enode, ident, query,
        rules::{CguShards, combine_trigger_with_custom, trigger_condition},
    },
    ids::{GlobalId, RelationId, TypeId},
    lir::{IndexInfo, RelationData, RelationKind, TypeKind},
    typed_vec::TVec,
};
use itertools::Itertools as _;
use proc_macro2::{Ident, TokenStream};
use quote::{format_ident, quote};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn emit_mask_dispatch(
    mask_ident: &Ident,
    arms_per_word: &[Vec<TokenStream>],
) -> TokenStream {
    let word_loops: Vec<TokenStream> = arms_per_word
        .iter()
        .enumerate()
        .filter(|(_, arms)| !arms.is_empty())
        .map(|(w, arms)| {
            quote! {
                let mut __w = #mask_ident[#w];
                while __w != 0 {
                    let __b = __w.trailing_zeros();
                    __w &= __w - 1;
                    match __b {
                        #(#arms)*
                        _ => {}
                    }
                }
            }
        })
        .collect();
    quote! { #(#word_loops)* }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn codegen_canonicalize(
    ctx: &CodegenCtx<'_>,
    table_rels: &[(usize, RelationId, &RelationData)],
    table_bit_index: &BTreeMap<RelationId, usize>,
    num_mask_words: usize,
    global_idx: &TVec<GlobalId, usize>,
    best_direct: &BTreeMap<RelationId, query::BestRelDirectInfo>,
    named_ruleset_last_run_fields: &[Ident],
    init_strings: &[&str],
    agg_force_sync_idents: &[Ident],
    agg_limit_resets: &[TokenStream],
    best_needs_sync_idents: &[Ident],
    best_enode_resets: &[TokenStream],
    shards: &mut CguShards<'_>,
) -> TokenStream {
    let theory = ctx.theory;
    let ctx_param_decl = &ctx.ctx_param_decl;
    let ctx_arg_pass = &ctx.ctx_arg_pass;
    let ctx_arg_sole = &ctx.ctx_arg_sole;
    let ctx_local_bind = &ctx.ctx_local_bind;

    let relation_ident: Vec<_> = table_rels.iter().map(|&(_, _, rel)| ident::rel_var(rel)).collect();

    let types_used_in_global_variables = theory
        .global_variable_types
        .iter()
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|ty| &theory.types[ty])
        .filter(|ty| ty.name != "unit")
        .collect_vec();
    let global_type_update_stmts: Vec<TokenStream> = types_used_in_global_variables
        .iter()
        .filter_map(|ty| {
            let field = ident::type_global(ty);
            let uf = ident::type_uf(ty);
            match ty.kind {
                TypeKind::Symbolic => Some(quote! { self.#field.update(&mut self.uf.#uf); }),
                TypeKind::Slotted => Some(quote! {
                    self.#field.update_with(|x| self.uf.#uf.find_applied(&mut self.uf.slots, x));
                }),
                TypeKind::Primitive { .. } => None,
            }
        })
        .collect();
    let global_type = types_used_in_global_variables
        .iter()
        .map(|ty| ident::type_global(ty))
        .collect_vec();

    let mut clear_new_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
    let mut subsume_raw_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
    let mut update_begin_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
    let mut update_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
    let mut fd_clear_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
    let mut subsume_deferred_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
    let mut delete_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
    let mut finalize_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
    let mut has_new_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];

    let mut fd_rel_mask = vec![0u64; num_mask_words];
    let mut analysis_target_mask = vec![0u64; num_mask_words];
    let mut agg_src_mask = vec![0u64; num_mask_words];
    let mut sort_rel_masks: BTreeMap<TypeId, Vec<u64>> = BTreeMap::new();

    for &(bit_idx, _, rel) in table_rels {
        let w = bit_idx / 64;
        let b = (bit_idx % 64) as u32;
        let bit = 1u64 << b;
        let rel_var = ident::rel_var(rel);
        let d_row = ident::delta_row(rel);
        let RelationKind::Table {
            index_to_info,
            can_subsume,
            can_delete,
            is_analysis_target,
            is_aggregate_target,
            is_aggregate_source,
            ..
        } = &rel.kind
        else {
            continue;
        };

        clear_new_arms[w].push(quote! { #b => self.#rel_var.clear_new(), });
        update_begin_arms[w].push(quote! {
            #b => self.#rel_var.update_begin(&mut self.delta.#d_row, &mut self.uf, ctx, self.latest_timestamp),
        });
        update_arms[w].push(quote! {
            #b => {
                progress |= self.#rel_var.update(&mut self.delta.#d_row, &mut self.uf, ctx, self.latest_timestamp);
            }
        });
        finalize_arms[w].push(quote! {
            #b => self.#rel_var.update_finalize(&mut self.delta.#d_row, &mut self.uf, ctx, self.latest_timestamp),
        });
        has_new_arms[w].push(quote! {
            #b => { changed |= self.#rel_var.has_new(); }
        });

        if *can_subsume {
            let s_field = ident::delta_subsume_field(rel);
            subsume_raw_arms[w].push(quote! { #b => self.#rel_var.apply_subsumes_raw(&mut self.delta.#s_field), });
            subsume_deferred_arms[w].push(quote! { #b => self.#rel_var.apply_subsumes_deferred(&mut self.uf), });
        }
        if *can_delete {
            let d_field = ident::delta_delete_field(rel);
            delete_arms[w].push(quote! {
                #b => { any_deleted |= self.#rel_var.apply_deletes(&mut self.delta.#d_field, &mut self.uf); }
            });
        }
        if index_to_info.iter().any(|info| matches!(info, IndexInfo::Fd { .. })) {
            fd_rel_mask[w] |= bit;
            fd_clear_arms[w].push(quote! { #b => self.delta.#d_row.clear(), });
        }
        if *is_analysis_target {
            analysis_target_mask[w] |= bit;
        }
        if *is_aggregate_source {
            agg_src_mask[w] |= bit;
        }
        if !*is_aggregate_target {
            for &col_ty in rel.columns.iter() {
                if theory.types[col_ty].is_eclass() {
                    sort_rel_masks
                        .entry(col_ty)
                        .or_insert_with(|| vec![0u64; num_mask_words])[w] |= bit;
                }
            }
        }
    }

    let uf_sorts_with_masks: Vec<(Ident, Ident, Vec<u64>)> = theory
        .types
        .iter_enumerate()
        .filter_map(|(ty_id, ty)| {
            ty.is_eclass().then(|| {
                let uf = ident::type_uf(ty);
                let seen_var = format_ident!("__seen_uprooted_{}", ty_id.0);
                let mask = sort_rel_masks
                    .get(&ty_id)
                    .cloned()
                    .unwrap_or_else(|| vec![0u64; num_mask_words]);
                (uf, seen_var, mask)
            })
        })
        .collect();
    let seen_uprooted_inits: Vec<TokenStream> = uf_sorts_with_masks
        .iter()
        .map(|(_, seen_var, _)| quote! { let mut #seen_var: usize = 0; })
        .collect();
    let collect_iter_mask_stmts: Vec<TokenStream> = uf_sorts_with_masks
        .iter()
        .map(|(uf, seen_var, mask)| {
            let or_words: Vec<TokenStream> = mask
                .iter()
                .enumerate()
                .filter(|&(_, &v)| v != 0)
                .map(|(wi, &v)| quote! { __iter_mask[#wi] |= #v; })
                .collect();
            quote! {
                {
                    let __cur_u = self.uf.#uf.num_uprooted();
                    if __cur_u != #seen_var {
                        #seen_var = __cur_u;
                        #(#or_words)*
                    }
                }
            }
        })
        .collect();
    let check_more_uproots_stmts: Vec<TokenStream> = uf_sorts_with_masks
        .iter()
        .map(|(uf, seen_var, _)| quote! { __more_uproots |= self.uf.#uf.num_uprooted() != #seen_var; })
        .collect();

    let dispatch_clear_new = emit_mask_dispatch(&format_ident!("__prev_clear"), &clear_new_arms);
    let dispatch_subsume_raw = emit_mask_dispatch(&format_ident!("__sm"), &subsume_raw_arms);
    let dispatch_update_begin = emit_mask_dispatch(&format_ident!("__im"), &update_begin_arms);
    let dispatch_update = emit_mask_dispatch(&format_ident!("__iter_mask"), &update_arms);
    let dispatch_fd_clear = emit_mask_dispatch(&format_ident!("__fd_clear_mask"), &fd_clear_arms);
    let dispatch_subsume_deferred =
        emit_mask_dispatch(&format_ident!("__deferred_subsume_mask"), &subsume_deferred_arms);
    let dispatch_delete = emit_mask_dispatch(&format_ident!("__dm"), &delete_arms);
    let dispatch_finalize = emit_mask_dispatch(&format_ident!("__finalize_mask"), &finalize_arms);
    let dispatch_has_new = emit_mask_dispatch(&format_ident!("__finalize_mask"), &has_new_arms);

    let mark_analysis_targets: Vec<TokenStream> = analysis_target_mask
        .iter()
        .enumerate()
        .filter(|&(_, &v)| v != 0)
        .map(|(wi, &v)| {
            quote! {
                self.populated_mask[#wi] |= #v;
                __touched_mask[#wi] |= #v;
            }
        })
        .collect();

    let confluent_analysis_rels: BTreeSet<_> =
        theory.confluents.iter().map(|c| c.analysis_rel).collect();
    let analysis_propagate = analysis::codegen_analysis_propagate(theory, &confluent_analysis_rels);
    let (confluent_snapshots, confluent_propagate) = analysis::codegen_confluent_propagate(theory);
    let best_enode_propagate =
        best_enode::codegen_best_enode_propagate(theory, best_direct, table_bit_index);
    let aggregate_propagate = aggregate::codegen_aggregate_propagate(theory, table_bit_index);

    let has_confluents = !theory.confluents.is_empty();
    let track_uprooted_init = if has_confluents {
        quote! { let mut __uprooted_in_iter = [0u64; #num_mask_words]; }
    } else {
        quote! {}
    };
    let track_uprooted_or = if has_confluents {
        quote! { __uprooted_in_iter[__wi] |= __iter_mask[__wi]; }
    } else {
        quote! {}
    };
    let fd_clear_step = if has_confluents {
        quote! {
            // FD tables have already consumed their delta rows; clear them before confluent hooks push new ones.
            const __FD_REL_MASK: [u64; #num_mask_words] = [#(#fd_rel_mask),*];
            let mut __fd_clear_mask = [0u64; #num_mask_words];
            for __wi in 0..#num_mask_words {
                __fd_clear_mask[__wi] = (__im[__wi] | __uprooted_in_iter[__wi]) & __FD_REL_MASK[__wi];
            }
            #dispatch_fd_clear
        }
    } else {
        quote! {}
    };

    let settle_core = quote! {
        // apply explicit subsumes on raw pre-uproot keys so cross-key merges stay live-wins
        let __sm = self.delta.subsume_mask;
        self.delta.subsume_mask = [0u64; #num_mask_words];
        for __wi in 0..#num_mask_words {
            __touched_mask[__wi] |= __sm[__wi];
        }
        #dispatch_subsume_raw

        // initial
        let __im = self.delta.insert_mask;
        self.delta.insert_mask = [0u64; #num_mask_words];
        for __wi in 0..#num_mask_words {
            self.populated_mask[__wi] |= __im[__wi];
            __touched_mask[__wi] |= __im[__wi];
        }
        #dispatch_update_begin

        // fixpoint
        #track_uprooted_init
        loop {
            let mut __iter_mask = [0u64; #num_mask_words];
            #(#collect_iter_mask_stmts)*
            let mut __any_active = false;
            for __wi in 0..#num_mask_words {
                __iter_mask[__wi] &= self.populated_mask[__wi];
                __any_active |= __iter_mask[__wi] != 0;
            }
            let mut progress = false;
            if __any_active {
                for __wi in 0..#num_mask_words {
                    __touched_mask[__wi] |= __iter_mask[__wi];
                    #track_uprooted_or
                }
                #dispatch_update
            }
            progress |= self.uf.canonicalize_containers();
            let mut __more_uproots = false;
            #(#check_more_uproots_stmts)*
            if !progress && !__more_uproots {
                break;
            }
        }

        #fd_clear_step

        // apply deferred subsumes (for rows inserted+subsumed in this tick) and deletes
        let __deferred_subsume_mask = __sm;
        #dispatch_subsume_deferred
        let __dm = self.delta.delete_mask;
        self.delta.delete_mask = [0u64; #num_mask_words];
        for __wi in 0..#num_mask_words {
            __touched_mask[__wi] |= __dm[__wi];
        }
        #dispatch_delete
    };

    let inner_settle_body = if !has_confluents {
        let call_analyses = if theory.analyses.is_empty() {
            quote! {}
        } else {
            let fn_ident = format_ident!("settle_analyses");
            let body = quote! {
                #ctx_local_bind
                #analysis_propagate
            };
            let call = shards.emit_helper(
                quote! { #[allow(unused_mut, unused_variables)] },
                &fn_ident,
                ctx_param_decl.clone(),
                quote! {},
                body,
                ctx_arg_pass.clone(),
                false,
            );
            if shards.enabled {
                quote! { #call; }
            } else {
                quote! { self.#fn_ident(#ctx_arg_sole); }
            }
        };
        quote! {
            let mut __touched_mask = [0u64; #num_mask_words];
            #(#seen_uprooted_inits)*
            let mut any_deleted = false;
            #settle_core
            // eager e-class analyses
            #call_analyses
            #(#mark_analysis_targets)*
        }
    } else {
        let fn_ident = format_ident!("settle_analyses_and_confluents");
        let body = quote! {
            #ctx_local_bind
            // snapshot newly inserted/re-canonicalized rows before analysis_propagate drains `analysis_new`
            #confluent_snapshots
            // eager e-class analyses
            #analysis_propagate
            if !run_confluent {
                return false;
            }
            let mut __confluent_hook_fired = false;
            #confluent_propagate
            __confluent_hook_fired
        };
        let call = shards.emit_helper(
            quote! { #[allow(unused_mut, unused_variables)] },
            &fn_ident,
            quote! { , run_confluent: bool #ctx_param_decl },
            quote! { -> bool },
            body,
            quote! { , __hook_iter < 15 #ctx_arg_pass },
            false,
        );
        let call_expr = if shards.enabled {
            call
        } else {
            quote! { self.#fn_ident(__hook_iter < 15 #ctx_arg_pass) }
        };
        quote! {
            let mut __touched_mask = [0u64; #num_mask_words];
            #(#seen_uprooted_inits)*
            let mut any_deleted = false;
            for __hook_iter in 0..16usize {
                #settle_core
                let __confluent_hook_fired = #call_expr;
                #(#mark_analysis_targets)*
                if !__confluent_hook_fired {
                    break;
                }
            }
        }
    };

    let confluent_steps: Vec<TokenStream> = theory
        .named_rulesets
        .iter()
        .filter(|plan| plan.confluent && (!plan.rule_tries.is_empty() || !plan.custom_rules.is_empty()))
        .map(|plan| {
            let last_run_field = ident::ruleset_last_run(plan.name);
            let apply_fn = ident::ruleset_apply(plan.name);
            let cond = combine_trigger_with_custom(
                trigger_condition(&plan.rule_tries, &plan.rule_variables, theory, global_idx, best_direct),
                plan.rule_tries.is_empty(),
                &plan.custom_rules,
                theory,
            )
            .unwrap_or_else(|| quote! { true });
            quote! {
                {
                    let since = self.#last_run_field;
                    if #cond {
                        self.#last_run_field = self.latest_timestamp;
                        let __t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
                        self.#apply_fn(since #ctx_arg_pass);
                        if let Some(__t0) = __t0 {
                            let __dt = __t0.elapsed();
                            self.stats.confluent_time += __dt;
                        }
                        __confluent_fired = true;
                    }
                }
            }
        })
        .collect();

    let confluent_driver = if confluent_steps.is_empty() {
        quote! {
            #[allow(unused_mut, unused_variables)]
            #[inline(never)]
            pub fn canonicalize(&mut self #ctx_param_decl) -> bool {
                self.canonicalize_once(#ctx_arg_sole)
            }
        }
    } else {
        quote! {
            #[allow(unused_mut, unused_variables)]
            #[inline(never)]
            pub fn canonicalize(&mut self #ctx_param_decl) -> bool {
                let mut any_changed = self.canonicalize_once(#ctx_arg_sole);
                if !any_changed {
                    return false;
                }
                for _ in 0..32 {
                    let mut __confluent_fired = false;
                    #(#confluent_steps)*
                    if !__confluent_fired {
                        break;
                    }
                    if !self.canonicalize_once(#ctx_arg_sole) {
                        break;
                    }
                    any_changed = true;
                }
                any_changed
            }
        }
    };

    quote! {
        #confluent_driver
        #[allow(unused_mut, unused_variables)]
        #[inline(never)]
        fn canonicalize_once(&mut self #ctx_param_decl) -> bool {
            #ctx_local_bind
            let __canon_t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
            if runtime::STATS_ENABLED {
                self.stats.canonicalize_calls += 1;
            }
            let has_pending_globals = false #(|| self.#global_type.has_pending())*;
            let has_pending_agg = false #(|| self.#agg_force_sync_idents)*;
            let has_pending_best = false #(|| self.#best_needs_sync_idents)*;
            if !self.delta.has_new_inserts() && self.uf.num_uprooted() == 0 && !has_pending_globals && !has_pending_agg && !has_pending_best {
                return false;
            }
            self.latest_timestamp.0 += 1;
            let __prev_clear = self.needs_clear_mask;
            self.needs_clear_mask = [0u64; #num_mask_words];
            #dispatch_clear_new

            let __settle_t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
            #inner_settle_body
            if let Some(__t) = __settle_t0 {
                self.stats.settle_time += __t.elapsed();
            }

            // finalize
            const __AGG_SRC_MASK: [u64; #num_mask_words] = [#(#agg_src_mask),*];
            let mut __finalize_mask = [0u64; #num_mask_words];
            for __wi in 0..#num_mask_words {
                __finalize_mask[__wi] = __touched_mask[__wi] | (__prev_clear[__wi] & __AGG_SRC_MASK[__wi]);
                self.needs_clear_mask[__wi] |= __finalize_mask[__wi];
            }
            let __fin_t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
            #dispatch_finalize
            if let Some(__t) = __fin_t0 {
                self.stats.finalize_time += __t.elapsed();
            }

            #(#global_type_update_stmts)*
            let mut changed = self.uf.num_uprooted() > 0 || any_deleted;
            let __best_t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
            #best_enode_propagate
            if let Some(__t) = __best_t0 {
                self.stats.best_sync_time += __t.elapsed();
            }
            let __agg_t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
            #aggregate_propagate
            if let Some(__t) = __agg_t0 {
                self.stats.aggregate_time += __t.elapsed();
            }
            #( changed |= self.#global_type.update_finalize(self.latest_timestamp); )*
            #dispatch_has_new
            self.uf.reset_num_uprooted();
            if let Some(__t) = __canon_t0 {
                self.stats.canonicalize_time += __t.elapsed();
            }
            if runtime::STATS_ENABLED && changed {
                self.stats.canonicalize_changed += 1;
            }
            changed
        }
        fn deferred_update(&mut self) {
            #(self.#relation_ident.deferred_update();)*
        }
        #[allow(unreachable_pub)]
        pub fn clear_delta(&mut self) {
            self.delta.clear();
        }
        #[allow(dead_code, unreachable_pub)]
        #[inline]
        pub fn latest_timestamp(&self) -> runtime::TimeStamp {
            self.latest_timestamp
        }
        #[allow(unreachable_pub)]
        #[inline(never)]
        pub fn reset(&mut self #ctx_param_decl) {
            self.latest_timestamp = TimeStamp(0);
            self.last_run = TimeStamp(0);
            #(self.#named_ruleset_last_run_fields = TimeStamp(0);)*
            self.delta.clear();
            self.uf.clear();
            self.strings.clear();
            #(let _ = self.strings.intern_str(#init_strings);)*
            #(self.#global_type.clear();)*
            #(self.#relation_ident.clear();)*
            self.populated_mask = [0u64; #num_mask_words];
            self.needs_clear_mask = [0u64; #num_mask_words];
            #(#agg_limit_resets)*
            #(#best_enode_resets)*
            self.match_cap = 0;
            self.match_count = 0;
            self.cp_stack.clear();
            self.snapshots.clear();
            self.init(#ctx_arg_sole);
            if runtime::STATS_ENABLED {
                self.stats.clear();
            }
        }
        #[allow(unreachable_pub)]
        pub fn sync_all_rulesets(&mut self) {
            self.last_run = self.latest_timestamp;
            #(self.#named_ruleset_last_run_fields = self.latest_timestamp;)*
        }
    }
}
