use crate::{
    codegen::{ident, query, serde_skip},
    ids::{ColumnId, RelationId, TypeId},
    lir::{IndexInfo, RelationKind, Theory},
};
use itertools::Itertools as _;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use std::collections::{BTreeMap, BTreeSet};
pub(crate) fn build_best_direct_map(
    theory: &Theory,
) -> BTreeMap<crate::ids::RelationId, query::BestRelDirectInfo> {
    use heck::ToSnakeCase as _;
    let mut map = BTreeMap::new();
    for spec in &theory.best_enodes {
        let sort_ty_data = &theory.types[spec.sort];
        let sort_snake = sort_ty_data.name.to_snake_case();
        let best_field = format_ident!("best_{sort_snake}");
        let sort_enode_ty = ident::sort_enode_ty(sort_ty_data);
        let sort_uf = ident::type_uf(sort_ty_data);
        let sort_is_slotted = sort_ty_data.is_slotted();
        for &(ctor_id, best_id) in &spec.best_rels {
            let ctor_rel = theory.relations[ctor_id].as_ref().unwrap();
            let best_rel = theory.relations[best_id].as_ref().unwrap();
            let log_field = format_ident!("best_log_{}", best_rel.name.to_snake_case());
            let RelationKind::Table {
                index_to_info,
                commutative,
                ..
            } = &ctor_rel.kind
            else {
                continue;
            };
            let RelationKind::Table {
                is_analysis_source,
                is_aggregate_source,
                ..
            } = &best_rel.kind
            else {
                continue;
            };
            let Some((key_cols, out_col)) = index_to_info.iter().find_map(|info| match info {
                IndexInfo::Fd {
                    key_columns,
                    value_columns,
                    ..
                } if value_columns.len() == 1 => Some((
                    key_columns.iter().copied().collect_vec(),
                    *value_columns.keys().next().unwrap(),
                )),
                _ => None,
            }) else {
                continue;
            };
            let prim_key_cols: BTreeSet<ColumnId> = key_cols
                .iter()
                .copied()
                .filter(|&c| {
                    let ty = &theory.types[ctor_rel.columns[c]];
                    !ty.is_slotted() && ty.name != "Slot"
                })
                .collect();
            map.insert(
                best_id,
                query::BestRelDirectInfo {
                    best_field: best_field.clone(),
                    log_field,
                    sort_enode_ty: sort_enode_ty.clone(),
                    ctor_variant: ident::rel_enode_ty(ctor_rel),
                    out_col,
                    key_cols,
                    prim_key_cols,
                    sort_is_slotted,
                    sort_uf: sort_uf.clone(),
                    commutative: *commutative,
                    materialized: *is_analysis_source || *is_aggregate_source,
                },
            );
        }
    }

    fn scan_tries(
        tries: &[crate::lir::RuleTrie],
        bound_vars: &mut BTreeSet<crate::ids::VariableId>,
        map: &mut BTreeMap<crate::ids::RelationId, query::BestRelDirectInfo>,
    ) {
        use crate::lir::{Premise, PremiseKind};
        for trie in tries {
            let mut added = Vec::new();
            match &trie.premise {
                Premise::Relation {
                    relation,
                    args,
                    kind: PremiseKind::Join { .. } | PremiseKind::SemiJoin { .. },
                } => {
                    if let Some(binfo) = map.get_mut(relation) {
                        let bound_cols: BTreeSet<ColumnId> = args
                            .iter_enumerate()
                            .filter(|(_, v)| bound_vars.contains(*v))
                            .map(|(c, _)| c)
                            .collect();
                        if !binfo.can_direct(&bound_cols) {
                            binfo.materialized = true;
                        }
                    }
                    for &v in args.iter() {
                        if bound_vars.insert(v) {
                            added.push(v);
                        }
                    }
                }
                Premise::Relation { args, .. } => {
                    for &v in args.iter() {
                        if bound_vars.insert(v) {
                            added.push(v);
                        }
                    }
                }
                Premise::Forall { variable, .. } => {
                    if bound_vars.insert(*variable) {
                        added.push(*variable);
                    }
                }
                Premise::IfEq(..) => {}
            }
            scan_tries(&trie.then, bound_vars, map);
            for v in added {
                bound_vars.remove(&v);
            }
        }
    }

    if !map.is_empty() {
        let mut bound = BTreeSet::new();
        scan_tries(&theory.rule_tries, &mut bound, &mut map);
        for plan in &theory.named_rulesets {
            bound.clear();
            scan_tries(&plan.rule_tries, &mut bound, &mut map);
        }
        for plan in &theory.check_plans {
            bound.clear();
            scan_tries(&plan.rule_tries, &mut bound, &mut map);
        }
    }

    map
}


pub(crate) fn codegen_best_enode_propagate(
    theory: &Theory,
    best_direct: &BTreeMap<crate::ids::RelationId, query::BestRelDirectInfo>,
    table_bit_index: &BTreeMap<crate::ids::RelationId, usize>,
) -> TokenStream {
    if theory.best_enodes.is_empty() {
        return quote! {};
    }
    use heck::ToSnakeCase as _;
    let has_ctx = theory.context_ty.is_some();
    let mut blocks = TokenStream::new();

    for spec in &theory.best_enodes {
        let sort_ty_data = &theory.types[spec.sort];
        let sort_is_slotted = sort_ty_data.is_slotted();
        let sort_snake = sort_ty_data.name.to_snake_case();
        let sort_ty = ident::type_ty(sort_ty_data);
        let sort_raw_ty = ident::type_raw_ty(sort_ty_data);
        let sort_uf = ident::type_uf(sort_ty_data);
        let sort_enode_ty = ident::sort_enode_ty(sort_ty_data);
        let for_each_since_fn = format_ident!("{}_since", ident::sort_for_each_enode(sort_ty_data));

        let best_field = format_ident!("best_{sort_snake}");
        let best_undo_field = format_ident!("best_undo_{sort_snake}");

        // Collect all extractable single-output constructors producing `spec.sort`.
        let mut ctor_vars: Vec<syn::Ident> = Vec::new();
        let mut branch_ctor_vars: Vec<syn::Ident> = Vec::new();
        let mut dirty_ctor_vars: Vec<syn::Ident> = Vec::new();
        let mut live_match_arms: Vec<TokenStream> = Vec::new();
        let mut default_cost_arms: Vec<TokenStream> = Vec::new();
        for rel in &theory.relations {
            let Some(rel) = rel.as_ref() else { continue };
            let RelationKind::Table {
                index_to_info,
                extract_cost: Some(ec),
                can_subsume,
                can_delete,
                ..
            } = &rel.kind
            else {
                continue;
            };
            let Some((key_columns, out_col)) = index_to_info.iter().find_map(|info| match info {
                IndexInfo::Fd {
                    key_columns,
                    value_columns,
                    ..
                } if value_columns.len() == 1 => {
                    Some((key_columns, *value_columns.keys().next().unwrap()))
                }
                _ => None,
            }) else {
                continue;
            };
            if rel.columns[out_col] != spec.sort {
                continue;
            }
            let ctor_var = ident::rel_var(rel);
            let rel_enode_ty = ident::rel_enode_ty(rel);
            let pat_vars: Vec<syn::Ident> =
                key_columns.iter().copied().map(ident::column).collect();
            ctor_vars.push(ctor_var.clone());
            if key_columns.iter().any(|&c| rel.columns[c] == spec.sort) {
                branch_ctor_vars.push(ctor_var.clone());
            }
            if *can_subsume || *can_delete {
                dirty_ctor_vars.push(ctor_var.clone());
            }
            live_match_arms.push(quote! {
                #sort_enode_ty::#rel_enode_ty(#(#pat_vars,)*) => {
                    self.#ctor_var.is_key_live(&(#(#pat_vars,)*))
                }
            });
            default_cost_arms.push(quote! {
                #sort_enode_ty::#rel_enode_ty(..) => #ec,
            });
        }

        let find_root_raw = |raw_expr: TokenStream| {
            if sort_is_slotted {
                quote! { self.uf.#sort_uf.find_root_imm(#sort_raw_ty(#raw_expr)).0 }
            } else {
                quote! { self.uf.#sort_uf.find_imm(#sort_raw_ty(#raw_expr)).0 }
            }
        };
        let find_raw_root = |raw_id_expr: TokenStream| {
            if sort_is_slotted {
                quote! { self.uf.#sort_uf.find_root_imm(#raw_id_expr).0 }
            } else {
                quote! { self.uf.#sort_uf.find_imm(#raw_id_expr).0 }
            }
        };
        let find_val_root = |val_expr: TokenStream| {
            if sort_is_slotted {
                quote! { self.uf.#sort_uf.find_root_imm(#val_expr.id).0 }
            } else {
                quote! { self.uf.#sort_uf.find_imm(#val_expr).0 }
            }
        };

        let find_root_u = find_root_raw(quote!(__u));
        let find_root_r = find_root_raw(quote!(__r));
        let find_val_r = find_val_root(quote!(__val));
        let find_dr_r = find_raw_root(quote!(__dr));
        let find_ar_r = find_raw_root(quote!(__ar));
        let find_c_r = find_raw_root(quote!(__c));

        let slot_map_valid_check = if sort_is_slotted {
            quote! {
                && __old_val.map == self.uf.#sort_uf.live_slots(#sort_raw_ty(__r))
                && !__old_node.has_dangling_slot(&self.uf.slots, __old_val.map)
            }
        } else {
            quote! {}
        };
        let cand_dangling_skip = if sort_is_slotted {
            quote! {
                if __node.has_dangling_slot(&self.uf.slots, __val.map) {
                    return;
                }
            }
        } else {
            quote! {}
        };

        let node_cost_code = |val_expr: TokenStream,
                              node_expr: TokenStream,
                              root_u32: TokenStream| {
            if let Some(cost_fn_str) = spec.cost_fn {
                let cost_fn_tok: TokenStream =
                    cost_fn_str.parse().expect("valid best-enode cost fn path");
                match (spec.analysis_rel, has_ctx) {
                    (Some(arel), true) => {
                        let a_var = ident::rel_var(theory.relations[arel].as_ref().unwrap());
                        quote! {
                            #cost_fn_tok(#val_expr, #node_expr, self.#a_var.get_analysis(#sort_raw_ty(#root_u32)), &*ctx)
                        }
                    }
                    (Some(arel), false) => {
                        let a_var = ident::rel_var(theory.relations[arel].as_ref().unwrap());
                        quote! {
                            #cost_fn_tok(#val_expr, #node_expr, self.#a_var.get_analysis(#sort_raw_ty(#root_u32)))
                        }
                    }
                    (None, true) => quote! {
                        #cost_fn_tok(#val_expr, #node_expr, &*ctx)
                    },
                    (None, false) => quote! {
                        #cost_fn_tok(#val_expr, #node_expr)
                    },
                }
            } else {
                quote! {
                    match #node_expr {
                        #(#default_cost_arms)*
                    }
                }
            }
        };
        let old_node_cost = node_cost_code(quote!(__old_val), quote!(__old_node), quote!(__r));
        let cand_node_cost = node_cost_code(quote!(__val), quote!(__node), quote!(__r));

        // Companion `:best` relation diff buffers and match arms
        let mut buf_inits: Vec<TokenStream> = Vec::new();
        let mut rem_arms: Vec<TokenStream> = Vec::new();
        let mut add_arms: Vec<TokenStream> = Vec::new();
        let mut apply_calls: Vec<TokenStream> = Vec::new();
        let mut uproot_only_calls: Vec<TokenStream> = Vec::new();

        for (idx, &(ctor_id, best_id)) in spec.best_rels.iter().enumerate() {
            let ctor_rel = theory.relations[ctor_id].as_ref().unwrap();
            let best_rel = theory.relations[best_id].as_ref().unwrap();
            let best_rel_var = ident::rel_var(best_rel);
            let best_rel_ty = ident::rel_ty(best_rel);
            let rel_enode_ty = ident::rel_enode_ty(ctor_rel);
            let binfo = best_direct.get(&best_id);
            let is_materialized = binfo.is_none_or(|b| b.materialized);

            if !is_materialized {
                let log_field = &binfo.unwrap().log_field;
                rem_arms.push(quote! {
                    #sort_enode_ty::#rel_enode_ty(..) => {
                        __best_any_changed = true;
                    }
                });
                add_arms.push(quote! {
                    #sort_enode_ty::#rel_enode_ty(..) => {
                        self.#log_field.push((self.latest_timestamp, __r));
                        __best_any_changed = true;
                    }
                });
                continue;
            }

            let rem_buf = format_ident!("__best_rem_{sort_snake}_{idx}");
            let add_buf = format_ident!("__best_add_{sort_snake}_{idx}");

            let RelationKind::Table { index_to_info, .. } = &ctor_rel.kind else {
                panic!("best ctor must be a table");
            };
            let key_columns = index_to_info
                .iter()
                .find_map(|info| match info {
                    IndexInfo::Fd {
                        key_columns,
                        value_columns,
                        ..
                    } if value_columns.len() == 1 => Some(key_columns),
                    _ => None,
                })
                .expect("best ctor must have single-output FD");
            let pat_vars: Vec<syn::Ident> =
                key_columns.iter().copied().map(ident::column).collect();

            buf_inits.push(quote! {
                let mut #rem_buf: Vec<<#best_rel_ty as Relation>::Row> = Vec::new();
                let mut #add_buf: Vec<<#best_rel_ty as Relation>::Row> = Vec::new();
            });
            rem_arms.push(quote! {
                #sort_enode_ty::#rel_enode_ty(#(#pat_vars,)*) => {
                    #rem_buf.push((#(#pat_vars,)* __ov,));
                }
            });
            add_arms.push(quote! {
                #sort_enode_ty::#rel_enode_ty(#(#pat_vars,)*) => {
                    #add_buf.push((#(#pat_vars,)* __nv,));
                }
            });
            let bit_idx = table_bit_index[&best_id];
            let mask_w = bit_idx / 64;
            let mask_bit = 1u64 << (bit_idx % 64);
            apply_calls.push(quote! {
                if !#rem_buf.is_empty() || !#add_buf.is_empty() || __has_any_uproots {
                    if self.#best_rel_var.apply_best_diff(
                        &#rem_buf,
                        &#add_buf,
                        &mut self.uf,
                        self.latest_timestamp,
                    ) {
                        self.populated_mask[#mask_w] |= #mask_bit;
                        self.needs_clear_mask[#mask_w] |= #mask_bit;
                        __best_any_changed = true;
                    }
                }
            });
            uproot_only_calls.push(quote! {
                if self.#best_rel_var.apply_best_diff(
                    &[],
                    &[],
                    &mut self.uf,
                    self.latest_timestamp,
                ) {
                    self.populated_mask[#mask_w] |= #mask_bit;
                    self.needs_clear_mask[#mask_w] |= #mask_bit;
                    __best_any_changed = true;
                }
            });
        }

        let diff_flush = if spec.best_rels.is_empty() {
            quote! {
                for (&__r, &__old_opt) in &__touched_old {
                    let __new_full = self.#best_field.best[__r as usize];
                    let __old_vn = __old_opt.map(|(_, v, n)| (v, n));
                    let __new_vn = __new_full.map(|(_, _, v, n)| (v, n));
                    if __old_vn == __new_vn {
                        if let (Some((__old_ts, _, _)), Some((__nc, _, __nv, __nn))) =
                            (__old_opt, __new_full)
                        {
                            self.#best_field.best[__r as usize] = Some((__nc, __old_ts, __nv, __nn));
                        }
                    } else if let Some((__nc, _, __nv, __nn)) = __new_full {
                        self.#best_field.best[__r as usize] =
                            Some((__nc, self.latest_timestamp, __nv, __nn));
                    }
                }
            }
        } else {
            let empty_uproot_flush = if uproot_only_calls.is_empty() {
                quote! {}
            } else {
                quote! {
                    else if self.uf.num_uprooted() > 0 {
                        #(#uproot_only_calls)*
                    }
                }
            };
            quote! {
                if !__touched_old.is_empty() {
                    let __has_any_uproots = self.uf.num_uprooted() > 0;
                    #(#buf_inits)*
                    for (&__r, &__old_opt) in &__touched_old {
                        let __new_full = self.#best_field.best[__r as usize];
                        let __old_vn = __old_opt.map(|(_, v, n)| (v, n));
                        let __new_vn = __new_full.map(|(_, _, v, n)| (v, n));
                        if __old_vn == __new_vn {
                            if let (Some((__old_ts, _, _)), Some((__nc, _, __nv, __nn))) =
                                (__old_opt, __new_full)
                            {
                                self.#best_field.best[__r as usize] = Some((__nc, __old_ts, __nv, __nn));
                            }
                            continue;
                        }
                        if let Some((_, __ov, __on)) = __old_opt {
                            match __on {
                                #(#rem_arms)*
                                #[allow(unreachable_patterns)]
                                _ => {}
                            }
                        }
                        if let Some((__nc, _, __nv, __nn)) = __new_full {
                            self.#best_field.best[__r as usize] =
                                Some((__nc, self.latest_timestamp, __nv, __nn));
                            match __nn {
                                #(#add_arms)*
                                #[allow(unreachable_patterns)]
                                _ => {}
                            }
                        }
                    }
                    #(#apply_calls)*
                } #empty_uproot_flush
            }
        };

        let (cp_push_uproot, cp_push_inval, cp_push_parent_inval, cp_push_cand) =
            if theory.features.checkpoints {
                (
                    quote! { self.#best_undo_field.record(__u, Some(__old)); },
                    quote! { self.#best_undo_field.record(__r, self.#best_field.best[__r as usize]); },
                    quote! { self.#best_undo_field.record(__p, self.#best_field.best[__p as usize]); },
                    quote! { self.#best_undo_field.record(__r, __prev); },
                )
            } else {
                (quote! {}, quote! {}, quote! {}, quote! {})
            };

        blocks.extend(quote! {
            if !self.#best_field.track {
                self.#best_field.needs_sync = false;
                #(
                    self.#dirty_ctor_vars.best_dirty_roots.clear();
                )*
                self.#best_field.analysis_dirty.clear();
            } else if !self.#best_field.paused {
                self.#best_field.needs_sync = false;
                let __uf_len = self.uf.#sort_uf.len();
                self.#best_field.ensure_len(__uf_len);
                let __prev_ts = self.#best_field.prev_ts;
                let __uproot_cursor = self.#best_field.uproot_cursor;
                let __uprooted_end = self.uf.#sort_uf.total_uprooted();
                let mut __dirty_roots = std::mem::take(&mut self.#best_field.dirty_roots);
                __dirty_roots.clear();
                let mut __touched_old = std::mem::take(&mut self.#best_field.touched_old);
                __touched_old.clear();

                let mut __uproot_roots = std::mem::take(&mut self.#best_field.uproot_roots);
                __uproot_roots.clear();
                if __uprooted_end > __uproot_cursor {
                    for &__u in self.uf.#sort_uf.uprooted_since(__uproot_cursor) {
                        let __r = #find_root_u;
                        if __r != __u {
                            if let Some(__old) = self.#best_field.best[__u as usize].take() {
                                #cp_push_uproot
                                __touched_old
                                    .entry(__u)
                                    .or_insert(Some((__old.1, __old.2, __old.3)));
                            }
                        }
                        __uproot_roots.push(__r);
                        __dirty_roots.push(__r);
                    }
                    __uproot_roots.sort_unstable();
                    __uproot_roots.dedup();
                }

                self.#for_each_since_fn(__prev_ts, |__val, _| {
                    __dirty_roots.push(#find_val_r);
                });

                #(
                    for __dr in self.#dirty_ctor_vars.best_dirty_roots.drain(..) {
                        __dirty_roots.push(#find_dr_r);
                    }
                )*

                for __ar in self.#best_field.analysis_dirty.drain(..) {
                    __dirty_roots.push(#find_ar_r);
                }

                if !__dirty_roots.is_empty() {
                    for &__r in &__uproot_roots {
                        #(
                            self.#branch_ctor_vars.for_each_parent_root_of(__r, &self.uf, |__pr| {
                                __dirty_roots.push(__pr.0);
                            });
                        )*
                    }
                    __dirty_roots.sort_unstable();
                    __dirty_roots.dedup();

                    let mut __invalidated = std::mem::take(&mut self.#best_field.invalidated);
                    __invalidated.clear();
                    let mut __child_buf = std::mem::take(&mut self.#best_field.child_buf);
                    __child_buf.clear();

                    for &__r in &__dirty_roots {
                        if let Some((__old_cost, __old_ts, __old_val, __old_node)) =
                            self.#best_field.best[__r as usize]
                        {
                            let __still_live = (match __old_node {
                                #(#live_match_arms)*
                            }) #slot_map_valid_check;
                            let __needs_inval = if !__still_live {
                                true
                            } else {
                                let __base = #old_node_cost;
                                if __base == u64::MAX {
                                    true
                                } else {
                                    __old_node.same_sort_children(&mut __child_buf);
                                    let mut __sum = __base;
                                    let mut __ok = true;
                                    for &__c in &__child_buf {
                                        let __cr = #find_c_r;
                                        if __cr == __r || __cr != __c.0 {
                                            __ok = false;
                                            break;
                                        }
                                        if let Some((__cc, _, _, _)) = self.#best_field.best[__cr as usize] {
                                            __sum = __sum.saturating_add(__cc);
                                        } else {
                                            __ok = false;
                                            break;
                                        }
                                    }
                                    !__ok || __sum > __old_cost
                                }
                            };
                            if __needs_inval {
                                #cp_push_inval
                                __touched_old
                                    .entry(__r)
                                    .or_insert(Some((__old_ts, __old_val, __old_node)));
                                self.#best_field.best[__r as usize] = None;
                                __invalidated.push(__r);
                            }
                        }
                    }

                    let mut __inv_idx = 0usize;
                    while __inv_idx < __invalidated.len() {
                        let __dead = __invalidated[__inv_idx];
                        __inv_idx += 1;
                        #(
                            self.#branch_ctor_vars.for_each_parent_root_of(__dead, &self.uf, |__pr| {
                                let __p = __pr.0;
                                if let Some((_, __pts, __pval, __pnode)) = self.#best_field.best[__p as usize] {
                                    __pnode.same_sort_children(&mut __child_buf);
                                    if __child_buf.iter().any(|&__c| #find_c_r == __dead) {
                                        #cp_push_parent_inval
                                        __touched_old
                                            .entry(__p)
                                            .or_insert(Some((__pts, __pval, __pnode)));
                                        self.#best_field.best[__p as usize] = None;
                                        __invalidated.push(__p);
                                        __dirty_roots.push(__p);
                                    }
                                }
                            });
                        )*
                    }

                    let __wl_tag = self.#best_field.begin_worklist(__uf_len);
                    let mut __wl_gen = std::mem::take(&mut self.#best_field.wl_gen);
                    let mut __worklist = std::mem::take(&mut self.#best_field.worklist);
                    for &__r in &__dirty_roots {
                        if __wl_gen[__r as usize] != __wl_tag {
                            __wl_gen[__r as usize] = __wl_tag;
                            __worklist.push_back(__r);
                        }
                    }

                    while let Some(__r) = __worklist.pop_front() {
                        __wl_gen[__r as usize] = 0;
                        if #find_root_r != __r {
                            continue;
                        }
                        let __prev = self.#best_field.best[__r as usize];
                        let mut __cand: Option<runtime::BestEntry<#sort_ty, #sort_enode_ty>> = __prev;
                        let __root_id = #sort_raw_ty(__r);
                        #(
                            self.#ctor_vars.for_each_live_enode_of_root(__root_id, &self.uf, |__val, __node| {
                                #cand_dangling_skip
                                let __base = #cand_node_cost;
                                if __base == u64::MAX {
                                    return;
                                }
                                __node.same_sort_children(&mut __child_buf);
                                let mut __sum = __base;
                                for &__c in &__child_buf {
                                    let __cr = #find_c_r;
                                    if __cr == __r {
                                        return;
                                    }
                                    let Some((__cc, _, _, _)) = self.#best_field.best[__cr as usize] else {
                                        return;
                                    };
                                    __sum = __sum.saturating_add(__cc);
                                }
                                let __better = match __cand {
                                    None => true,
                                    Some((__old_c, _, _, __old_n)) => {
                                        __sum < __old_c || (__sum == __old_c && __node < __old_n)
                                    }
                                };
                                if __better {
                                    __cand = Some((__sum, self.latest_timestamp, __val, __node));
                                }
                            });
                        )*
                        if __cand != __prev {
                            #cp_push_cand
                            __touched_old
                                .entry(__r)
                                .or_insert_with(|| __prev.map(|(_, ts, v, n)| (ts, v, n)));
                            self.#best_field.best[__r as usize] = __cand;
                            let __improved = match (__prev, __cand) {
                                (None, Some(_)) => true,
                                (Some((__oc, _, _, _)), Some((__nc, _, _, _))) => __nc < __oc,
                                _ => false,
                            };
                            if __improved {
                                #(
                                    self.#branch_ctor_vars.for_each_parent_root_of(__r, &self.uf, |__pr| {
                                        let __p = __pr.0;
                                        if __wl_gen[__p as usize] != __wl_tag {
                                            __wl_gen[__p as usize] = __wl_tag;
                                            __worklist.push_back(__p);
                                        }
                                    });
                                )*
                            }
                        }
                    }

                    self.#best_field.invalidated = __invalidated;
                    self.#best_field.child_buf = __child_buf;
                    self.#best_field.wl_gen = __wl_gen;
                    self.#best_field.worklist = __worklist;
                }

                self.#best_field.uproot_roots = __uproot_roots;
                self.#best_field.prev_ts = self.latest_timestamp;
                self.#best_field.uproot_cursor = __uprooted_end;

                #diff_flush

                self.#best_field.dirty_roots = __dirty_roots;
                self.#best_field.touched_old = __touched_old;
            }
        });
    }

    quote! {
        let mut __best_any_changed = false;
        #blocks
        changed |= __best_any_changed;
    }
}


pub(crate) fn codegen_subst_best_method(
    theory: &Theory,
    spec: &crate::lir::BestEnodeSpec,
) -> (TokenStream, TokenStream) {
    use heck::{ToPascalCase as _, ToSnakeCase as _};
    let sort_ty_data = &theory.types[spec.sort];
    let sort_is_slotted = sort_ty_data.is_slotted();
    let sort_snake = sort_ty_data.name.to_snake_case();
    let sort_pascal = sort_ty_data.name.to_pascal_case();
    let sort_ty = ident::type_ty(sort_ty_data);
    let sort_uf = ident::type_uf(sort_ty_data);
    let sort_enode_ty = ident::sort_enode_ty(sort_ty_data);
    let theory_delta_ty = ident::theory_delta_ty(theory);
    let best_field = format_ident!("best_{sort_snake}");
    let subst_fn = format_ident!("subst_best_{sort_snake}");
    let subst_fields_fn = format_ident!("subst_best_{sort_snake}_fields");
    let subst_rec_fn = format_ident!("subst_best_{sort_snake}_rec");
    let subst_view_ty = format_ident!("BestSubstView{sort_pascal}");

    let mut view_ctor_vars: Vec<syn::Ident> = Vec::new();
    let mut view_ctor_fields: Vec<TokenStream> = Vec::new();
    let mut match_arms: Vec<TokenStream> = Vec::new();
    for rel in &theory.relations {
        let Some(rel) = rel.as_ref() else { continue };
        let RelationKind::Table {
            index_to_info,
            extract_cost: Some(_),
            ..
        } = &rel.kind
        else {
            continue;
        };
        let Some((fd_info, key_columns, out_col, merge_ty)) =
            index_to_info.iter().find_map(|info| match info {
                IndexInfo::Fd {
                    key_columns,
                    value_columns,
                    ..
                } if value_columns.len() == 1 => {
                    let (&oc, mt) = value_columns.iter().next().unwrap();
                    Some((info, key_columns, oc, mt))
                }
                _ => None,
            })
        else {
            continue;
        };
        if rel.columns[out_col] != spec.sort || !matches!(merge_ty, crate::lir::MergeTy::Union) {
            continue;
        }
        let has_same_sort_child = key_columns.iter().any(|&c| rel.columns[c] == spec.sort);
        if !has_same_sort_child {
            continue;
        }
        let ctor_var = ident::rel_var(rel);
        let ctor_rel_ty = ident::rel_ty(rel);
        let rel_enode_ty = ident::rel_enode_ty(rel);
        let entry_ident = ident::index(ident::Q::Entry, fd_info);
        let pat_vars: Vec<syn::Ident> = key_columns.iter().copied().map(ident::column).collect();
        view_ctor_vars.push(ctor_var.clone());
        view_ctor_fields.push(quote! { #ctor_var: &'a #ctor_rel_ty, });

        if sort_is_slotted {
            let mut transport_stmts: Vec<TokenStream> = Vec::new();
            let mut recurse_stmts: Vec<TokenStream> = Vec::new();
            let mut rebuilt_args: Vec<syn::Ident> = Vec::new();

            for (&c, pat_v) in key_columns.iter().zip(pat_vars.iter()) {
                let col_ty = &theory.types[rel.columns[c]];
                let t_var = format_ident!("__sb_t_{}", c.0);
                if col_ty.name == "Slot" {
                    transport_stmts.push(quote! {
                        let #t_var = runtime::transport_slot(
                            &mut uf.slots,
                            __tmap,
                            &mut __extras,
                            #pat_v,
                        );
                    });
                } else if col_ty.is_slotted() {
                    transport_stmts.push(quote! {
                        let #t_var = runtime::transport_applied(
                            &mut uf.slots,
                            __tmap,
                            &mut __extras,
                            #pat_v,
                        );
                    });
                } else {
                    transport_stmts.push(quote! {
                        let #t_var = #pat_v;
                    });
                }

                if rel.columns[c] == spec.sort {
                    let n_var = format_ident!("__sb_n_{}", c.0);
                    let chg_var = format_ident!("__sb_c_{}", c.0);
                    recurse_stmts.push(quote! {
                        let (#n_var, #chg_var) = Self::#subst_rec_fn(
                            view,
                            delta,
                            uf,
                            #t_var,
                            subs,
                            all_closed,
                            memo,
                            unchanged,
                            visiting,
                        );
                        __any_chg |= #chg_var;
                    });
                    rebuilt_args.push(n_var);
                } else {
                    rebuilt_args.push(t_var);
                }
            }

            match_arms.push(quote! {
                #sort_enode_ty::#rel_enode_ty(#(#pat_vars,)*) => {
                    let __tmap = if __best_val.map == runtime::SlotMapId::EMPTY
                        && __cur.map == runtime::SlotMapId::EMPTY
                    {
                        runtime::SlotMapId::EMPTY
                    } else if uf.slots.is_identity(__best_val.map)
                        && uf.slots.same_domain(__best_val.map, __cur.map)
                    {
                        __cur.map
                    } else {
                        let __inv = uf.slots.invert(__best_val.map);
                        uf.slots.compose(__inv, __cur.map)
                    };
                    let mut __extras = runtime::SlotExtras::new();
                    #(#transport_stmts)*
                    let mut __any_chg = false;
                    #(#recurse_stmts)*
                    if __any_chg {
                        let (__out,) = view.#ctor_var.#entry_ident(
                            (#(#rebuilt_args,)*),
                            delta,
                            uf,
                        );
                        (__out, true)
                    } else {
                        (__cur, false)
                    }
                }
            });
        } else {
            let mut recurse_stmts: Vec<TokenStream> = Vec::new();
            let mut rebuilt_args: Vec<syn::Ident> = Vec::new();

            for (&c, pat_v) in key_columns.iter().zip(pat_vars.iter()) {
                if rel.columns[c] == spec.sort {
                    let n_var = format_ident!("__sb_n_{}", c.0);
                    let chg_var = format_ident!("__sb_c_{}", c.0);
                    recurse_stmts.push(quote! {
                        let (#n_var, #chg_var) = Self::#subst_rec_fn(
                            view,
                            delta,
                            uf,
                            #pat_v,
                            subs,
                            memo,
                            visiting,
                        );
                        __any_chg |= #chg_var;
                    });
                    rebuilt_args.push(n_var);
                } else {
                    rebuilt_args.push(pat_v.clone());
                }
            }

            match_arms.push(quote! {
                #sort_enode_ty::#rel_enode_ty(#(#pat_vars,)*) => {
                    let mut __any_chg = false;
                    #(#recurse_stmts)*
                    if __any_chg {
                        let (__out,) = view.#ctor_var.#entry_ident(
                            (#(#rebuilt_args,)*),
                            delta,
                            uf,
                        );
                        (__out, true)
                    } else {
                        (__cur, false)
                    }
                }
            });
        }
    }

    let view_struct_def = quote! {
        #[allow(dead_code, unreachable_pub, unnameable_types)]
        struct #subst_view_ty<'a> {
            best: &'a [Option<runtime::BestEntry<#sort_ty, #sort_enode_ty>>],
            #(#view_ctor_fields)*
        }
    };

    let methods = if sort_is_slotted {
        quote! {
            /// Substitute `subs` (`&[(from, to)]`) along the current `:best` DAG of `root`,
            /// alpha-renaming binders cleanly, preserving DAG sharing via memoization, and
            /// reusing unchanged subtrees without allocating new e-nodes.
            #[allow(dead_code, unreachable_pub)]
            pub fn #subst_fn(
                &mut self,
                root: #sort_ty,
                subs: &[(#sort_ty, #sort_ty)],
            ) -> #sort_ty {
                let __sb_view = #subst_view_ty {
                    best: &self.#best_field.best,
                    #(#view_ctor_vars: &self.#view_ctor_vars,)*
                };
                Self::#subst_fields_fn(&__sb_view, &mut self.delta, &mut self.uf, root, subs)
            }

            #[allow(dead_code)]
            fn #subst_fields_fn(
                view: &#subst_view_ty<'_>,
                delta: &mut #theory_delta_ty,
                uf: &mut Unification,
                root: #sort_ty,
                subs: &[(#sort_ty, #sort_ty)],
            ) -> #sort_ty {
                let root = uf.#sort_uf.find_applied(&mut uf.slots, root);
                if subs.is_empty() {
                    return root;
                }
                let mut canon_subs: Vec<(#sort_ty, #sort_ty)> = Vec::with_capacity(subs.len());
                let mut all_closed = true;
                for &(f, t) in subs {
                    let cf = uf.#sort_uf.find_applied(&mut uf.slots, f);
                    let ct = uf.#sort_uf.find_applied(&mut uf.slots, t);
                    if cf.map != runtime::SlotMapId::EMPTY {
                        all_closed = false;
                    }
                    canon_subs.push((cf, ct));
                }
                let mut memo: runtime::HashMap<#sort_ty, (#sort_ty, bool)> =
                    runtime::HashMap::default();
                let mut unchanged: runtime::HashSet<u32> = runtime::HashSet::default();
                let mut visiting: runtime::HashSet<u32> = runtime::HashSet::default();
                Self::#subst_rec_fn(
                    view,
                    delta,
                    uf,
                    root,
                    &canon_subs,
                    all_closed,
                    &mut memo,
                    &mut unchanged,
                    &mut visiting,
                )
                .0
            }

            #[allow(dead_code, unused_variables, unreachable_patterns, clippy::too_many_arguments)]
            fn #subst_rec_fn(
                view: &#subst_view_ty<'_>,
                delta: &mut #theory_delta_ty,
                uf: &mut Unification,
                cur: #sort_ty,
                subs: &[(#sort_ty, #sort_ty)],
                all_closed: bool,
                memo: &mut runtime::HashMap<#sort_ty, (#sort_ty, bool)>,
                unchanged: &mut runtime::HashSet<u32>,
                visiting: &mut runtime::HashSet<u32>,
            ) -> (#sort_ty, bool) {
                let __cur = uf.#sort_uf.find_applied(&mut uf.slots, cur);
                for &(__from, __to) in subs {
                    if __cur.id == __from.id
                        && uf.#sort_uf.are_equal_applied(&mut uf.slots, __cur, __from)
                    {
                        return (__to, __to != __cur);
                    }
                }
                if all_closed && unchanged.contains(&__cur.id.0) {
                    return (__cur, false);
                }
                if let Some(&__hit) = memo.get(&__cur) {
                    return __hit;
                }
                let Some((_, _, __best_val, __best_node)) =
                    view.best.get(__cur.id.0 as usize).copied().flatten()
                else {
                    return (__cur, false);
                };
                if !visiting.insert(__cur.id.0) {
                    return (__cur, false);
                }
                let __res = match __best_node {
                    #(#match_arms)*
                    _ => (__cur, false),
                };
                visiting.remove(&__cur.id.0);
                if all_closed && !__res.1 {
                    unchanged.insert(__cur.id.0);
                }
                memo.insert(__cur, __res);
                __res
            }
        }
    } else {
        quote! {
            /// Substitute `subs` (`&[(from, to)]`) along the current `:best` DAG of `root`,
            /// preserving DAG sharing via memoization and reusing unchanged subtrees without
            /// allocating new e-nodes.
            #[allow(dead_code, unreachable_pub)]
            pub fn #subst_fn(
                &mut self,
                root: #sort_ty,
                subs: &[(#sort_ty, #sort_ty)],
            ) -> #sort_ty {
                let __sb_view = #subst_view_ty {
                    best: &self.#best_field.best,
                    #(#view_ctor_vars: &self.#view_ctor_vars,)*
                };
                Self::#subst_fields_fn(&__sb_view, &mut self.delta, &mut self.uf, root, subs)
            }

            #[allow(dead_code)]
            fn #subst_fields_fn(
                view: &#subst_view_ty<'_>,
                delta: &mut #theory_delta_ty,
                uf: &mut Unification,
                root: #sort_ty,
                subs: &[(#sort_ty, #sort_ty)],
            ) -> #sort_ty {
                let root = uf.#sort_uf.find(root);
                if subs.is_empty() {
                    return root;
                }
                let canon_subs: Vec<(#sort_ty, #sort_ty)> = subs
                    .iter()
                    .map(|&(f, t)| (uf.#sort_uf.find(f), uf.#sort_uf.find(t)))
                    .collect();
                let mut memo: runtime::HashMap<#sort_ty, (#sort_ty, bool)> =
                    runtime::HashMap::default();
                let mut visiting: runtime::HashSet<u32> = runtime::HashSet::default();
                Self::#subst_rec_fn(view, delta, uf, root, &canon_subs, &mut memo, &mut visiting).0
            }

            #[allow(dead_code, unused_variables, unreachable_patterns, clippy::too_many_arguments)]
            fn #subst_rec_fn(
                view: &#subst_view_ty<'_>,
                delta: &mut #theory_delta_ty,
                uf: &mut Unification,
                cur: #sort_ty,
                subs: &[(#sort_ty, #sort_ty)],
                memo: &mut runtime::HashMap<#sort_ty, (#sort_ty, bool)>,
                visiting: &mut runtime::HashSet<u32>,
            ) -> (#sort_ty, bool) {
                let __cur = uf.#sort_uf.find(cur);
                for &(__from, __to) in subs {
                    if __cur == __from {
                        return (__to, __to != __cur);
                    }
                }
                if let Some(&__hit) = memo.get(&__cur) {
                    return __hit;
                }
                let Some((_, _, _, __best_node)) =
                    view.best.get(__cur.0 as usize).copied().flatten()
                else {
                    return (__cur, false);
                };
                if !visiting.insert(__cur.0) {
                    return (__cur, false);
                }
                let __res = match __best_node {
                    #(#match_arms)*
                    _ => (__cur, false),
                };
                visiting.remove(&__cur.0);
                memo.insert(__cur, __res);
                __res
            }
        }
    };

    (view_struct_def, methods)
}

#[derive(Default)]
pub(crate) struct BestEnodeStateCodegen {
    pub(crate) fields: Vec<TokenStream>,
    pub(crate) state_idents: Vec<syn::Ident>,
    pub(crate) resets: Vec<TokenStream>,
    pub(crate) methods: Vec<TokenStream>,
    pub(crate) cp_field_decls: Vec<TokenStream>,
    pub(crate) cp_captures: Vec<TokenStream>,
    pub(crate) cp_pushes: Vec<TokenStream>,
    pub(crate) cp_commits: Vec<TokenStream>,
    pub(crate) cp_restores: Vec<TokenStream>,
}

pub(crate) fn codegen_best_enode_state(
    theory: &Theory,
    best_direct: &BTreeMap<RelationId, query::BestRelDirectInfo>,
    subst_best_methods_by_sort: &mut BTreeMap<TypeId, TokenStream>,
) -> BestEnodeStateCodegen {
    use heck::ToSnakeCase as _;
    let mut out = BestEnodeStateCodegen::default();
    for spec in &theory.best_enodes {
        let sort_ty_data = &theory.types[spec.sort];
        let sort_snake = sort_ty_data.name.to_snake_case();
        let sort_ty = ident::type_ty(sort_ty_data);
        let sort_raw_ty = ident::type_raw_ty(sort_ty_data);
        let sort_uf = ident::type_uf(sort_ty_data);
        let sort_enode_ty = ident::sort_enode_ty(sort_ty_data);
        let best_field = format_ident!("best_{sort_snake}");
        let best_undo_field = format_ident!("best_undo_{sort_snake}");
        out.state_idents.push(best_field.clone());
        let accessor_fn = format_ident!("best_{sort_snake}");
        let set_track_fn = format_ident!("set_track_best_{sort_snake}");
        let pause_fn = format_ident!("pause_best_{sort_snake}");
        let resume_fn = format_ident!("resume_best_{sort_snake}");
        let subst_method = subst_best_methods_by_sort
            .remove(&spec.sort)
            .expect("subst_best method pre-generated");
        let serde_skip_local = serde_skip();
        let find_root = if sort_ty_data.is_slotted() {
            quote! { self.uf.#sort_uf.find_root_imm(raw) }
        } else {
            quote! { self.uf.#sort_uf.find_imm(raw) }
        };
        let mut direct_log_fields = Vec::new();
        let mut direct_log_resets = Vec::new();
        let mut direct_log_cp_decls = Vec::new();
        let mut direct_log_cp_captures = Vec::new();
        let mut direct_log_cp_restores = Vec::new();
        for &(_, best_id) in &spec.best_rels {
            if let Some(binfo) = best_direct.get(&best_id)
                && !binfo.materialized
            {
                let log_field = &binfo.log_field;
                let cp_log_len = format_ident!("{log_field}_len");
                direct_log_fields.push(quote! { #log_field: Vec<(TimeStamp, u32)>, });
                direct_log_resets.push(quote! { self.#log_field.clear(); });
                direct_log_cp_decls.push(quote! { #cp_log_len: usize, });
                direct_log_cp_captures.push(quote! { #cp_log_len: self.#log_field.len(), });
                direct_log_cp_restores.push(quote! { self.#log_field.truncate(cp.#cp_log_len); });
            }
        }
        let best_undo_field_decl = theory.features.checkpoints.then(|| {
            quote! {
                #serde_skip_local
                #best_undo_field: runtime::BestEnodeUndo<#sort_ty, #sort_enode_ty>,
            }
        });
        let best_undo_reset = theory
            .features
            .checkpoints
            .then(|| quote! { self.#best_undo_field.clear(); });
        out.fields.push(quote! {
            #best_field: runtime::BestEnodeState<#sort_ty, #sort_enode_ty, #sort_raw_ty>,
            #(#direct_log_fields)*
            #best_undo_field_decl
        });
        out.resets.push(quote! {
            self.#best_field.clear();
            #(#direct_log_resets)*
            #best_undo_reset
        });
        if theory.features.checkpoints {
            out.cp_field_decls.push(quote! { #(#direct_log_cp_decls)* });
            out.cp_captures.push(quote! { #(#direct_log_cp_captures)* });
            out.cp_pushes
                .push(quote! { self.#best_undo_field.checkpoint(&self.#best_field); });
            out.cp_commits
                .push(quote! { self.#best_undo_field.commit_checkpoint(); });
            out.cp_restores.push(quote! {
                self.#best_undo_field.rollback(&mut self.#best_field);
                #(#direct_log_cp_restores)*
            });
        }
        let reenable_clear = if direct_log_resets.is_empty() {
            quote! { let _ = self.#best_field.set_track(enabled); }
        } else {
            quote! {
                if self.#best_field.set_track(enabled) {
                    #(#direct_log_resets)*
                }
            }
        };
        out.methods.push(quote! {
            #[allow(dead_code, unreachable_pub)]
            #[inline]
            pub fn #accessor_fn(&self, raw: #sort_raw_ty) -> Option<(u64, #sort_ty, #sort_enode_ty)> {
                let r = #find_root;
                self.#best_field.get(r.0 as usize)
            }
            #[allow(dead_code, unreachable_pub)]
            #[inline]
            pub fn #set_track_fn(&mut self, enabled: bool) {
                #reenable_clear
            }
            #[allow(dead_code, unreachable_pub)]
            #[inline]
            pub fn #pause_fn(&mut self) {
                self.#best_field.pause();
            }
            #[allow(dead_code, unreachable_pub)]
            #[inline]
            pub fn #resume_fn(&mut self) {
                self.#best_field.resume();
            }
            #subst_method
        });
    }
    out
}
