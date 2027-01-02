use crate::{
    ids::{ColumnId, RelationId, TypeId},
    lir::{IndexInfo, RelationData, RelationKind, Theory, TypeKind},
};
use itertools::Itertools as _;
use proc_macro2::{Ident, TokenStream};
use quote::{format_ident, quote};
use std::collections::{BTreeMap, BTreeSet};

mod aggregate;
mod analysis;
mod best_enode;
mod canonicalize;
mod containers;
mod extract;
mod ident;
mod query;
mod relation;
mod rules;
mod schedules;

macro_rules! impl_unzip_iter {
    () => { pub(crate) trait MultiUnzipVec<FromI>: Iterator { fn collect_vecs(self) -> FromI; } };
    ($T:ident $(, $TS:ident)*) => (
        impl_unzip_iter!($($TS),*);
        impl<IT: Iterator<Item = ($T, $($TS,)*)>, $T, $($TS),* > MultiUnzipVec<(Vec<$T>, $(Vec<$TS>,)*)> for IT {
            fn collect_vecs(self) -> (Vec<$T>, $(Vec<$TS>,)*) {
                self.collect()
            }
        }
    );
}
impl_unzip_iter!(A, B, C, D, E, F, G, H, I, J, K, L);

// TODO: emit identifiers with correct spans.

pub(crate) fn serde_derive() -> TokenStream {
    if cfg!(feature = "serde") {
        quote! {
            #[derive(runtime::serde::Serialize, runtime::serde::Deserialize)]
            #[serde(crate = "oatlog::runtime::serde")]
        }
    } else {
        quote! {}
    }
}

pub(crate) fn serde_skip() -> TokenStream {
    if cfg!(feature = "serde") {
        quote! { #[serde(skip)] }
    } else {
        quote! {}
    }
}

pub(crate) fn serde_map_attr() -> TokenStream {
    if cfg!(feature = "serde") {
        quote! { #[serde(with = "oatlog::runtime::serde_map")] }
    } else {
        quote! {}
    }
}

/// Shared codegen context threaded through theory-level codegen helpers.
pub(crate) struct CodegenCtx<'a> {
    pub(crate) theory: &'a Theory,
    pub(crate) has_slotted: bool,
    pub(crate) ctx_param_decl: TokenStream,
    pub(crate) ctx_param_sole: TokenStream,
    pub(crate) ctx_arg_pass: TokenStream,
    pub(crate) ctx_arg_sole: TokenStream,
    pub(crate) ctx_local_bind: TokenStream,
}

impl<'a> CodegenCtx<'a> {
    fn new(theory: &'a Theory) -> Self {
        let has_slotted = theory.types.iter().any(|t| t.is_slotted());
        let has_ctx = theory.context_ty.is_some();
        let ctx_param_decl = match theory.context_ty {
            Some(path) => {
                let ty: TokenStream = path.parse().unwrap();
                quote! { , ctx: &mut #ty }
            }
            None => quote! {},
        };
        let ctx_param_sole = match theory.context_ty {
            Some(path) => {
                let ty: TokenStream = path.parse().unwrap();
                quote! { ctx: &mut #ty }
            }
            None => quote! {},
        };
        let ctx_arg_pass = if has_ctx {
            quote! { , ctx }
        } else {
            quote! {}
        };
        let ctx_arg_sole = if has_ctx {
            quote! { ctx }
        } else {
            quote! {}
        };
        let ctx_local_bind = if has_ctx {
            quote! {}
        } else {
            quote! { let mut _unit_ctx = (); let ctx = &mut _unit_ctx; }
        };
        Self {
            theory,
            has_slotted,
            ctx_param_decl,
            ctx_param_sole,
            ctx_arg_pass,
            ctx_arg_sole,
            ctx_local_bind,
        }
    }
}

fn codegen_relation(rel: &RelationData, theory: &Theory) -> (TokenStream, TokenStream) {
    match &rel.kind {
        RelationKind::Global { .. } => (quote! {}, quote! {}),
        RelationKind::ExternConst { expr } => {
            let const_ident = ident::extern_const(rel);
            let ty_tok = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
            let expr_tok: TokenStream = expr.parse().expect("valid rust const expression");
            (
                quote! {
                    #[allow(dead_code)]
                    const #const_ident: #ty_tok = #expr_tok;
                },
                quote! {},
            )
        }
        RelationKind::Table { .. } => relation::codegen_table(rel, theory),
        RelationKind::Primitive { codegen, .. } => (codegen.clone(), quote! {}),
    }
}

fn codegen_delta(
    theory: &Theory,
    table_rels: &[(usize, RelationId, &RelationData)],
    num_mask_words: usize,
) -> TokenStream {
    let mut delta_functions = Vec::new();
    let mut delta_fields = Vec::new();
    let mut delta_field_name = Vec::new();

    for &(bit_idx, _, rel) in table_rels {
        let RelationKind::Table {
            index_to_info,
            can_subsume,
            can_delete,
            ..
        } = &rel.kind
        else {
            continue;
        };
        let mask_w = bit_idx / 64;
        let mask_bit = 1u64 << (bit_idx % 64);
        let field = ident::delta_row(rel);
        let relation_ty = ident::rel_ty(rel);
        let insert_ident = ident::delta_insert_row(rel);
        delta_functions.push(quote! {
            #[inline]
            pub fn #insert_ident(&mut self, x: <#relation_ty as Relation>::Row) {
                self.#field.push(x);
                self.insert_mask[#mask_w] |= #mask_bit;
            }
        });
        delta_fields.push(quote! { #field : Vec<<#relation_ty as Relation>::Row>, });
        delta_field_name.push(field);

        if *can_subsume {
            let key_ty = index_to_info
                .iter()
                .find_map(|info| match info {
                    IndexInfo::Fd { key_columns, .. } => Some(
                        key_columns
                            .iter()
                            .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]))
                            .collect_vec(),
                    ),
                    IndexInfo::NonFd { .. } => None,
                })
                .expect("subsumable table must have an FD index");
            let s_field = ident::delta_subsume_field(rel);
            let s_fn = ident::delta_subsume_row(rel);
            delta_functions.push(quote! {
                #[inline]
                pub fn #s_fn(&mut self, x: (#(#key_ty,)*)) {
                    self.#s_field.push(x);
                    self.subsume_mask[#mask_w] |= #mask_bit;
                }
            });
            delta_fields.push(quote! { #s_field : Vec<(#(#key_ty,)*)>, });
            delta_field_name.push(s_field);
        }

        if *can_delete {
            let key_ty = index_to_info
                .iter()
                .find_map(|info| match info {
                    IndexInfo::Fd { key_columns, .. } => Some(
                        key_columns
                            .iter()
                            .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]))
                            .collect_vec(),
                    ),
                    IndexInfo::NonFd { .. } => None,
                })
                .unwrap_or_else(|| {
                    rel.columns
                        .iter()
                        .map(|ty| ident::type_ty(&theory.types[ty]))
                        .collect_vec()
                });
            let d_field = ident::delta_delete_field(rel);
            let d_fn = ident::delta_delete_row(rel);
            delta_functions.push(quote! {
                #[inline]
                pub fn #d_fn(&mut self, x: (#(#key_ty,)*)) {
                    self.#d_field.push(x);
                    self.delete_mask[#mask_w] |= #mask_bit;
                }
            });
            delta_fields.push(quote! { #d_field : Vec<(#(#key_ty,)*)>, });
            delta_field_name.push(d_field);
        }
    }

    let theory_delta_ty = ident::theory_delta_ty(theory);
    let serde_attr = serde_derive();

    quote! {
        #[allow(unreachable_pub, unnameable_types)]
        #[derive(Clone, Debug, Default)]
        #serde_attr
        pub struct #theory_delta_ty {
            insert_mask: [u64; #num_mask_words],
            subsume_mask: [u64; #num_mask_words],
            delete_mask: [u64; #num_mask_words],
            #(#delta_fields)*
        }
        #[allow(unreachable_pub)]
        impl #theory_delta_ty {
            fn new() -> Self { Self::default() }
            pub fn clear(&mut self) {
                self.insert_mask = [0u64; #num_mask_words];
                self.subsume_mask = [0u64; #num_mask_words];
                self.delete_mask = [0u64; #num_mask_words];
                #(self.#delta_field_name.clear();)*
            }
            #[inline]
            fn has_new_inserts(&self) -> bool {
                self.insert_mask.iter().any(|&w| w != 0)
                    || self.subsume_mask.iter().any(|&w| w != 0)
                    || self.delete_mask.iter().any(|&w| w != 0)
            }
            #(#delta_functions)*
        }
    }
}

pub(crate) fn codegen(theory: &Theory) -> TokenStream {
    let ctx = CodegenCtx::new(theory);
    let has_slotted = ctx.has_slotted;
    let ctx_param_decl = &ctx.ctx_param_decl;
    let ctx_param_sole = &ctx.ctx_param_sole;
    let ctx_arg_sole = &ctx.ctx_arg_sole;

    let (uf_ident, uf_raw_ty, uf_col_ty, uf_ty_names, uf_is_slotted) = theory
        .types
        .iter()
        .filter_map(|type_| match type_.kind {
            TypeKind::Primitive { .. } => None,
            TypeKind::Symbolic => Some((
                ident::type_uf(type_),
                ident::type_raw_ty(type_),
                ident::type_ty(type_),
                type_.name,
                false,
            )),
            TypeKind::Slotted => Some((
                ident::type_uf(type_),
                ident::type_raw_ty(type_),
                ident::type_ty(type_),
                type_.name,
                true,
            )),
        })
        .collect_vecs();

    let (global_variable_fields, global_variables_map, theory_initial) =
        schedules::codegen_globals_and_initial(theory, ctx_arg_sole);

    let relations: Vec<TokenStream> = theory
        .relations
        .iter()
        .filter_map(|rel| {
            let (primary_def, heavy_impls) = codegen_relation(rel.as_ref()?, theory);
            Some(quote! { #primary_def #heavy_impls })
        })
        .collect_vec();

    let best_direct = best_enode::build_best_direct_map(theory);
    let mut subst_best_views = Vec::new();
    let mut subst_best_methods_by_sort: BTreeMap<TypeId, TokenStream> = BTreeMap::new();
    for spec in &theory.best_enodes {
        let (view_def, methods_tok) = best_enode::codegen_subst_best_method(theory, spec);
        subst_best_views.push(view_def);
        subst_best_methods_by_sort.insert(spec.sort, methods_tok);
    }

    let default_split_tries =
        rules::split_large_tries(&theory.rule_tries, rules::MAX_BRANCH_TRIE_SIZE);
    let named_split_tries: Vec<Vec<crate::lir::RuleTrie>> = theory
        .named_rulesets
        .iter()
        .map(|plan| rules::split_large_tries(&plan.rule_tries, rules::MAX_BRANCH_TRIE_SIZE))
        .collect();
    let total_branch_helpers =
        default_split_tries.len() + named_split_tries.iter().map(Vec::len).sum::<usize>();
    let mut shards = rules::CguShards::new(theory, total_branch_helpers);

    let default_ruleset_methods = rules::codegen_ruleset_methods(
        &ctx,
        None,
        &theory.rule_tries,
        &default_split_tries,
        &theory.rule_variables,
        &global_variables_map,
        &best_direct,
        &mut shards,
    );

    let (named_ruleset_fields, named_ruleset_methods, named_ruleset_last_run_fields): (
        Vec<TokenStream>,
        Vec<TokenStream>,
        Vec<Ident>,
    ) = theory
        .named_rulesets
        .iter()
        .zip(&named_split_tries)
        .map(|(plan, split_tries)| {
            let last_run_field = ident::ruleset_last_run(plan.name);
            let methods = rules::codegen_ruleset_methods(
                &ctx,
                Some(plan.name),
                &plan.rule_tries,
                split_tries,
                &plan.rule_variables,
                &global_variables_map,
                &best_direct,
                &mut shards,
            );
            (
                quote! { #last_run_field: TimeStamp, },
                methods,
                last_run_field,
            )
        })
        .collect_vecs();

    let check_methods = rules::codegen_check_methods(&ctx, &global_variables_map, &best_direct);

    let table_rels: Vec<(usize, RelationId, &RelationData)> = theory
        .relations
        .iter_enumerate()
        .filter_map(|(rel_id, rel)| {
            let rel = rel.as_ref()?;
            matches!(rel.kind, RelationKind::Table { .. }).then_some((rel_id, rel))
        })
        .enumerate()
        .map(|(bit_idx, (rel_id, rel))| (bit_idx, rel_id, rel))
        .collect();
    let table_bit_index: BTreeMap<RelationId, usize> = table_rels
        .iter()
        .map(|&(bit_idx, rel_id, _)| (rel_id, bit_idx))
        .collect();
    let num_mask_words: usize = table_rels.len().div_ceil(64).max(1);

    let delta = codegen_delta(theory, &table_rels, num_mask_words);
    let init_strings: Vec<&str> = theory.interner.iter_strings().collect();

    let agg_state = aggregate::codegen_aggregate_state(theory);
    let best_state =
        best_enode::codegen_best_enode_state(theory, &best_direct, &mut subst_best_methods_by_sort);

    let canonicalize = canonicalize::codegen_canonicalize(
        &ctx,
        &table_rels,
        &table_bit_index,
        num_mask_words,
        &global_variables_map,
        &best_direct,
        &named_ruleset_last_run_fields,
        &init_strings,
        &agg_state.ctrl_idents,
        &agg_state.resets,
        &best_state.state_idents,
        &best_state.resets,
        &mut shards,
    );

    let (stored_relations, stored_relation_types, stored_relations_names) = table_rels
        .iter()
        .map(|&(_, _, rel)| (ident::rel_var(rel), ident::rel_ty(rel), rel.name))
        .collect_vecs();

    let theory_ty = ident::theory_ty(theory);
    let theory_delta_ty = ident::theory_delta_ty(theory);

    let (extract_impl, per_sort_enode_methods) = extract::codegen_extract(theory);
    let typed_api_methods = extract::codegen_typed_api(theory);
    let containers::ContainerCodegen {
        prim_wrappers: prim_container_wrappers,
        struct_def: containers_struct_def,
        canonicalize_body: canonicalize_containers_body,
        reset_body: reset_containers_body,
        api_methods: container_api_methods,
    } = containers::codegen_containers(theory);

    let named_global_accessors: Vec<TokenStream> = theory
        .named_globals
        .iter()
        .filter_map(|&(name, global_id)| {
            let ty_data = &theory.types[theory.global_variable_types[global_id]];
            if ty_data.is_zero_sized() {
                return None;
            }
            let fn_ident = ident::global_accessor(name);
            let field = ident::type_global(ty_data);
            let ty_tok = ident::type_ty(ty_data);
            let idx = global_variables_map[global_id];
            Some(quote! {
                #[allow(dead_code, unreachable_pub)]
                #[inline]
                pub fn #fn_ident(&self) -> #ty_tok {
                    self.#field.get(#idx)
                }
            })
        })
        .collect();

    let named_schedule_methods: Vec<TokenStream> = theory
        .named_schedules
        .iter()
        .map(|(name, sched)| {
            let fn_ident = ident::schedule_run(name);
            let body = schedules::codegen_schedule(theory, sched, &quote!(self), ctx_arg_sole);
            quote! {
                #[allow(dead_code, unreachable_pub)]
                pub fn #fn_ident(&mut self #ctx_param_decl) -> bool {
                    #body
                }
            }
        })
        .collect();

    let rel_release_methods: Vec<TokenStream> = table_rels
        .iter()
        .map(|&(bit_idx, _, rel)| {
            use heck::ToSnakeCase as _;
            let fn_ident = format_ident!("release_{}", rel.name.to_snake_case());
            let rel_field = ident::rel_var(rel);
            let delta_field = ident::delta_row(rel);
            let mask_w = bit_idx / 64;
            let clear_bit = !(1u64 << (bit_idx % 64));
            let RelationKind::Table {
                can_subsume,
                can_delete,
                ..
            } = &rel.kind
            else {
                unreachable!()
            };
            let clear_subsume = can_subsume.then(|| {
                let sf = ident::delta_subsume_field(rel);
                quote! { self.delta.#sf.clear(); }
            });
            let clear_delete = can_delete.then(|| {
                let df = ident::delta_delete_field(rel);
                quote! { self.delta.#df.clear(); }
            });
            quote! {
                #[allow(dead_code, unreachable_pub)]
                pub fn #fn_ident(&mut self) {
                    self.#rel_field.release();
                    self.delta.#delta_field.clear();
                    #clear_subsume
                    #clear_delete
                    self.delta.insert_mask[#mask_w] &= #clear_bit;
                    self.delta.subsume_mask[#mask_w] &= #clear_bit;
                    self.delta.delete_mask[#mask_w] &= #clear_bit;
                    self.populated_mask[#mask_w] &= #clear_bit;
                    self.needs_clear_mask[#mask_w] &= #clear_bit;
                }
            }
        })
        .collect();

    let (uf_union_rule, uf_union_explicit): (Vec<_>, Vec<_>) = theory
        .types
        .iter()
        .filter_map(|type_| match type_.kind {
            TypeKind::Primitive { .. } => None,
            TypeKind::Symbolic | TypeKind::Slotted => Some((
                ident::type_union_rule(type_),
                ident::type_union_explicit(type_),
            )),
        })
        .unzip();

    let serde_attr = serde_derive();
    let serde_skip_attr = serde_skip();
    let eclass_serde_attr = vec![serde_attr.clone(); uf_raw_ty.len()];

    let uf_fields: Vec<TokenStream> = uf_ident
        .iter()
        .zip(&uf_raw_ty)
        .zip(&uf_is_slotted)
        .map(|((ident, raw_ty), &slotted)| {
            if slotted {
                quote! { pub #ident: runtime::SlottedUnionFind<#raw_ty>, }
            } else {
                quote! { pub #ident: UnionFind<#raw_ty>, }
            }
        })
        .collect();
    let slots_field = has_slotted.then(|| quote! { pub slots: runtime::SlotMapArena, });
    let clear_slots = has_slotted.then(|| quote! { self.slots.clear(); });
    let cp_slots_field = has_slotted.then(|| quote! { slots_cp: (usize, u32), });
    let cp_slots_capture = has_slotted.then(|| quote! { slots_cp: self.uf.slots.checkpoint(), });
    let cp_slots_restore = has_slotted.then(|| quote! { self.uf.slots.rollback(cp.slots_cp); });

    let non_zst_global_tys: Vec<_> = theory
        .global_variable_types
        .iter()
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|ty| &theory.types[ty])
        .filter(|ty| !ty.is_zero_sized())
        .collect();
    let cp_global_fields: Vec<Ident> = non_zst_global_tys
        .iter()
        .map(|ty| ident::type_global(ty))
        .collect();
    let cp_global_decls: Vec<TokenStream> = non_zst_global_tys
        .iter()
        .map(|ty| {
            let field = ident::type_global(ty);
            let ty_tok = ident::type_ty(ty);
            quote! { #field: GlobalVars<#ty_tok>, }
        })
        .collect();
    let cp_containers_decl =
        (!theory.containers.is_empty()).then(|| quote! { containers: Containers, });
    let cp_containers_capture =
        (!theory.containers.is_empty()).then(|| quote! { containers: self.uf.containers.clone(), });
    let cp_containers_restore =
        (!theory.containers.is_empty()).then(|| quote! { self.uf.containers = cp.containers; });
    let theory_cp_ty = format_ident!("{theory_ty}Checkpoint");

    let emit_checkpoints = theory.features.checkpoints;
    let emit_explanations = theory.features.explanations;
    let emit_match_cap = theory.features.match_cap;
    let emit_stats = theory.features.stats;

    let uf_union_methods: Vec<TokenStream> = uf_ident
        .iter()
        .zip(&uf_col_ty)
        .zip(&uf_ty_names)
        .zip(&uf_union_rule)
        .zip(&uf_union_explicit)
        .zip(&uf_is_slotted)
        .map(|(((((ident, col_ty), ty_name), union_rule), union_explicit), &slotted)| {
            let (find_a, find_b, inner_a, inner_b, do_union) = if slotted {
                (
                    quote! { self.#ident.find_applied(&mut self.slots, a) },
                    quote! { self.#ident.find_applied(&mut self.slots, b) },
                    quote! { a.id.inner() },
                    quote! { b.id.inner() },
                    quote! { self.#ident.union_applied(&mut self.slots, ra, rb) },
                )
            } else {
                (
                    quote! { self.#ident.find(a) },
                    quote! { self.#ident.find(b) },
                    quote! { a.inner() },
                    quote! { b.inner() },
                    quote! { self.#ident.union(ra, rb) },
                )
            };
            if emit_explanations {
                quote! {
                    #[inline]
                    pub fn #union_rule(&mut self, a: #col_ty, b: #col_ty, label: &'static str) -> #col_ty {
                        let ra = #find_a;
                        let rb = #find_b;
                        if ra != rb {
                            if let Some(ex) = &mut self.explain {
                                ex.record_union(#ty_name, #inner_a, #inner_b, RawReason::Rule(label.to_owned()));
                            }
                            #do_union
                        } else {
                            ra
                        }
                    }
                    #[inline]
                    pub fn #union_explicit(&mut self, a: #col_ty, b: #col_ty, label: &'static str) -> #col_ty {
                        let ra = #find_a;
                        let rb = #find_b;
                        if ra != rb {
                            if let Some(ex) = &mut self.explain {
                                ex.record_union(#ty_name, #inner_a, #inner_b, RawReason::Explicit(label.to_owned()));
                            }
                            #do_union
                        } else {
                            ra
                        }
                    }
                }
            } else {
                quote! {
                    #[inline]
                    pub fn #union_rule(&mut self, a: #col_ty, b: #col_ty, _label: &'static str) -> #col_ty {
                        let ra = #find_a;
                        let rb = #find_b;
                        if ra != rb {
                            #do_union
                        } else {
                            ra
                        }
                    }
                    #[inline]
                    pub fn #union_explicit(&mut self, a: #col_ty, b: #col_ty, _label: &'static str) -> #col_ty {
                        let ra = #find_a;
                        let rb = #find_b;
                        if ra != rb {
                            #do_union
                        } else {
                            ra
                        }
                    }
                }
            }
        })
        .collect();

    let explain_match_arms: Vec<TokenStream> = uf_raw_ty
        .iter()
        .zip(&uf_ty_names)
        .zip(&uf_is_slotted)
        .map(|((raw_ty, ty_name), &slotted)| {
            let (ia, ib) = if slotted {
                (quote! { a.id.inner() }, quote! { b.id.inner() })
            } else {
                (quote! { a.inner() }, quote! { b.inner() })
            };
            quote! {
                (Eclass::#raw_ty(a), Eclass::#raw_ty(b)) => ex.explain(#ty_name, #ia, #ib),
            }
        })
        .collect();

    let eclass_provider_impls: Vec<TokenStream> = uf_ident
        .iter()
        .zip(&uf_col_ty)
        .zip(&uf_union_explicit)
        .zip(&uf_is_slotted)
        .map(|(((ident, col_ty), union_explicit), &slotted)| {
            let (make_body, find_body) = if slotted {
                (
                    quote! { runtime::Applied::closed(self.uf.#ident.add_closed()) },
                    quote! { self.uf.#ident.find_applied(&mut self.uf.slots, t) },
                )
            } else {
                (
                    quote! { self.uf.#ident.add_eclass() },
                    quote! { self.uf.#ident.find(t) },
                )
            };
            quote! {
                impl EclassProvider<#col_ty> for #theory_ty {
                    fn make(&mut self) -> #col_ty { #make_body }
                    fn find(&mut self, t: #col_ty) -> #col_ty { #find_body }
                    fn union(&mut self, a: #col_ty, b: #col_ty) { let _ = self.uf.#union_explicit(a, b, "union"); }
                }
            }
        })
        .collect();

    let fresh_slot_method = has_slotted.then(|| {
        quote! {
            #[allow(dead_code, unreachable_pub)]
            #[inline]
            pub fn fresh_slot(&mut self) -> runtime::Slot {
                self.uf.slots.fresh_slot()
            }
        }
    });

    let inline_theory_methods = std::mem::take(&mut shards.inline_methods);
    let cgu_shard_mods = shards.into_shard_mods();

    let agg_fields = &agg_state.fields;
    let agg_cp_field_decls = &agg_state.cp_field_decls;
    let agg_cp_captures = &agg_state.cp_captures;
    let agg_cp_restores = &agg_state.cp_restores;
    let agg_limit_methods = &agg_state.methods;

    let best_fields = &best_state.fields;
    let best_cp_field_decls = &best_state.cp_field_decls;
    let best_cp_captures = &best_state.cp_captures;
    let best_cp_pushes = &best_state.cp_pushes;
    let best_cp_commits = &best_state.cp_commits;
    let best_cp_restores = &best_state.cp_restores;
    let best_enode_methods = &best_state.methods;

    let uf_explain_field = emit_explanations.then(|| {
        quote! {
            #serde_skip_attr
            pub explain: Option<ExplainForest>,
        }
    });
    let uf_explain_clear = emit_explanations.then(|| {
        quote! {
            if let Some(ex) = &mut self.explain {
                ex.clear();
            }
        }
    });
    let uf_cp_methods = emit_checkpoints.then(|| {
        let ex_cp = emit_explanations.then(|| {
            quote! {
                if let Some(ex) = &mut self.explain {
                    ex.checkpoint();
                }
            }
        });
        let ex_commit = emit_explanations.then(|| {
            quote! {
                if let Some(ex) = &mut self.explain {
                    ex.commit_checkpoint();
                }
            }
        });
        let ex_rollback = emit_explanations.then(|| {
            quote! {
                if let Some(ex) = &mut self.explain {
                    ex.rollback();
                }
            }
        });
        quote! {
            fn checkpoint(&mut self) {
                #(self.#uf_ident.checkpoint();)*
                #ex_cp
            }
            fn commit_checkpoint(&mut self) {
                #(self.#uf_ident.commit_checkpoint();)*
                #ex_commit
            }
            fn rollback(&mut self) {
                #(self.#uf_ident.rollback();)*
                #ex_rollback
            }
        }
    });

    let theory_cp_struct = emit_checkpoints.then(|| {
        quote! {
            #[allow(dead_code, unreachable_pub, unnameable_types)]
            #[derive(Clone, Debug)]
            struct #theory_cp_ty {
                latest_timestamp: TimeStamp,
                last_run: TimeStamp,
                #(#named_ruleset_last_run_fields: TimeStamp,)*
                strings_len: usize,
                #cp_slots_field
                #cp_containers_decl
                #(#cp_global_decls)*
                #(#agg_cp_field_decls)*
                #(#best_cp_field_decls)*
                populated_mask: [u64; #num_mask_words],
                needs_clear_mask: [u64; #num_mask_words],
            }
        }
    });

    let stats_field = emit_stats.then(|| {
        quote! {
            #serde_skip_attr
            pub stats: runtime::TheoryStats,
        }
    });
    let stats_clear_new = emit_stats.then(|| {
        quote! {
            if runtime::STATS_ENABLED {
                theory.stats.clear();
            }
        }
    });
    let stats_method = emit_stats.then(|| {
        quote! {
            pub fn stats(&self) -> &runtime::TheoryStats { &self.stats }
        }
    });
    let match_cap_fields = emit_match_cap.then(|| {
        quote! {
            #serde_skip_attr
            match_cap: usize,
            #serde_skip_attr
            match_count: usize,
        }
    });
    let match_cap_rollback = emit_match_cap.then(|| {
        quote! {
            self.match_cap = 0;
            self.match_count = 0;
        }
    });
    let cp_stack_field = emit_checkpoints.then(|| {
        quote! {
            #serde_skip_attr
            cp_stack: Vec<#theory_cp_ty>,
        }
    });
    let snap_clear_cp_stack = emit_checkpoints.then(|| quote! { snap.cp_stack.clear(); });
    let restore_clear_cp_stack = emit_checkpoints.then(|| quote! { snapshot.cp_stack.clear(); });
    let checkpoint_methods = emit_checkpoints.then(|| {
        quote! {
            /// Push an `O(1)` undo-log checkpoint. Subsequent speculative mutations can be
            /// reverted in `O(Δ)` time with [`Self::rollback`] or kept with [`Self::commit_checkpoint`].
            #[allow(dead_code, unreachable_pub)]
            #[inline(never)]
            pub fn checkpoint(&mut self) {
                let cp_ts = self.latest_timestamp;
                self.cp_stack.push(#theory_cp_ty {
                    latest_timestamp: self.latest_timestamp,
                    last_run: self.last_run,
                    #(#named_ruleset_last_run_fields: self.#named_ruleset_last_run_fields,)*
                    strings_len: self.strings.checkpoint(),
                    #cp_slots_capture
                    #cp_containers_capture
                    #(#cp_global_fields: self.#cp_global_fields.clone(),)*
                    #(#agg_cp_captures)*
                    #(#best_cp_captures)*
                    populated_mask: self.populated_mask,
                    needs_clear_mask: self.needs_clear_mask,
                });
                self.uf.checkpoint();
                #(self.#stored_relations.checkpoint(cp_ts);)*
                #(#best_cp_pushes)*
            }
            /// Discard the most recent checkpoint, keeping all changes made since it.
            #[allow(dead_code, unreachable_pub)]
            #[inline(never)]
            pub fn commit_checkpoint(&mut self) {
                if self.cp_stack.pop().is_none() {
                    return;
                }
                self.uf.commit_checkpoint();
                #(self.#stored_relations.commit_checkpoint();)*
                #(#best_cp_commits)*
            }
            /// Roll back all mutations performed since the most recent [`Self::checkpoint`]
            /// in `O(Δ)` time. Returns `false` if no checkpoint is active.
            #[allow(dead_code, unreachable_pub)]
            #[inline(never)]
            pub fn rollback(&mut self) -> bool {
                let Some(cp) = self.cp_stack.pop() else {
                    return false;
                };
                self.delta.clear();
                self.uf.rollback();
                #cp_slots_restore
                #cp_containers_restore
                #(self.#stored_relations.rollback(&self.uf);)*
                self.strings.rollback(cp.strings_len);
                #(self.#cp_global_fields = cp.#cp_global_fields;)*
                self.latest_timestamp = cp.latest_timestamp;
                self.last_run = cp.last_run;
                #(self.#named_ruleset_last_run_fields = cp.#named_ruleset_last_run_fields;)*
                #(#agg_cp_restores)*
                #(#best_cp_restores)*
                self.populated_mask = cp.populated_mask;
                self.needs_clear_mask = cp.needs_clear_mask;
                #match_cap_rollback
                true
            }
        }
    });
    let new_with_explanations_method = emit_explanations.then(|| {
        quote! {
            #[allow(clippy::let_and_return, unused_mut)]
            pub fn new_with_explanations(#ctx_param_sole) -> Self {
                let mut theory = Self::default();
                theory.uf.explain = Some(ExplainForest::new());
                #(let _ = theory.strings.intern_str(#init_strings);)*
                theory.init(#ctx_arg_sole);
                #stats_clear_new
                theory
            }
        }
    });
    let explain_api_methods = emit_explanations.then(|| {
        quote! {
            pub fn enable_explanations(&mut self) {
                if self.uf.explain.is_none() {
                    self.uf.explain = Some(ExplainForest::new());
                }
            }
            #[must_use]
            pub fn explanations_enabled(&self) -> bool {
                self.uf.explain.is_some()
            }
            #[allow(unreachable_code, unused_variables, clippy::match_same_arms)]
            #[must_use]
            pub fn explain(&self, a: impl Into<Eclass>, b: impl Into<Eclass>) -> Option<Explanation> {
                let ex = self.uf.explain.as_ref()?;
                match (a.into(), b.into()) {
                    #(#explain_match_arms)*
                    #[allow(unreachable_patterns)]
                    _ => None,
                }
            }
        }
    });

    quote! {
        use oatlog::runtime::{self, *};

        #(eclass_wrapper_ty!(#eclass_serde_attr #uf_raw_ty);)*
        #(#prim_container_wrappers)*
        #(#relations)*
        #delta
        #extract_impl
        #(#subst_best_views)*
        #containers_struct_def

        #[allow(unreachable_pub, unnameable_types)]
        #[derive(Clone, Debug, Default)]
        #serde_attr
        pub struct Unification {
            #(#uf_fields)*
            #slots_field
            pub containers: Containers,
            #uf_explain_field
        }
        #[allow(unreachable_pub, dead_code)]
        impl Unification {
            fn clear(&mut self) {
                #(self.#uf_ident.clear();)*
                #clear_slots
                self.containers.clear();
                #uf_explain_clear
            }
            #uf_cp_methods
            fn num_uprooted(&mut self) -> usize {
                let mut ret = 0;
                #(ret += self.#uf_ident.num_uprooted();)*
                ret
            }
            fn reset_num_uprooted(&mut self) {
                #(self.#uf_ident.reset_num_uprooted();)*
                #reset_containers_body
            }
            #[allow(unused_mut)]
            fn canonicalize_containers(&mut self) -> bool {
                let mut progress = false;
                #canonicalize_containers_body
                progress
            }
            #(#uf_union_methods)*
        }

        #theory_cp_struct

        #[allow(unreachable_pub, unnameable_types)]
        #[derive(Clone, Debug, Default)]
        #serde_attr
        pub struct #theory_ty {
            pub latest_timestamp: TimeStamp,
            last_run: TimeStamp,
            #(#named_ruleset_fields)*
            #stats_field
            pub delta: #theory_delta_ty,
            pub uf: Unification,
            pub strings: StringIntern,
            #(#global_variable_fields)*
            #(pub #stored_relations: #stored_relation_types,)*
            populated_mask: [u64; #num_mask_words],
            needs_clear_mask: [u64; #num_mask_words],
            #(#agg_fields)*
            #(#best_fields)*
            #match_cap_fields
            #cp_stack_field
            #serde_skip_attr
            snapshots: Vec<Self>,
        }
        #[allow(unreachable_pub, clippy::unwrap_used, clippy::panic, clippy::expect_used, clippy::same_name_method)]
        impl #theory_ty {
            #[allow(clippy::let_and_return, unused_mut, unused_variables)]
            #[inline(never)]
            fn init(&mut self #ctx_param_decl) {
                let theory = self;
                #(#theory_initial)*
            }
            #[allow(clippy::let_and_return, unused_mut)]
            pub fn new(#ctx_param_sole) -> Self {
                let mut theory = Self::default();
                #(let _ = theory.strings.intern_str(#init_strings);)*
                theory.init(#ctx_arg_sole);
                #stats_clear_new
                theory
            }
            #new_with_explanations_method
            #stats_method
            pub fn intern_str(&mut self, s: &str) -> IString { self.strings.intern_str(s) }
            #[must_use]
            pub fn resolve_str(&self, id: IString) -> &str { self.strings.lookup(id) }
            #[must_use]
            pub fn try_resolve_str(&self, id: IString) -> Option<&str> { self.strings.try_lookup(id) }
            #[inline(never)]
            pub fn push(&mut self) {
                let mut stack = std::mem::take(&mut self.snapshots);
                let snap = self.clone();
                stack.push(snap);
                self.snapshots = stack;
            }
            #[inline(never)]
            pub fn pop(&mut self) -> bool {
                let mut stack = std::mem::take(&mut self.snapshots);
                if let Some(prev) = stack.pop() {
                    *self = prev;
                    self.snapshots = stack;
                    true
                } else {
                    self.snapshots = stack;
                    false
                }
            }
            #[must_use]
            #[inline(never)]
            pub fn snapshot(&self) -> Self {
                let mut snap = self.clone();
                snap.snapshots.clear();
                #snap_clear_cp_stack
                snap
            }
            #[inline(never)]
            pub fn restore(&mut self, mut snapshot: Self) {
                snapshot.snapshots = std::mem::take(&mut self.snapshots);
                #restore_clear_cp_stack
                *self = snapshot;
            }
            #checkpoint_methods
            #default_ruleset_methods
            #(#inline_theory_methods)*
            #(#named_ruleset_methods)*
            #(#named_schedule_methods)*
            #(#rel_release_methods)*
            #(#agg_limit_methods)*
            #(#best_enode_methods)*
            #(#check_methods)*
            #(#named_global_accessors)*
            #per_sort_enode_methods
            #typed_api_methods
            #fresh_slot_method
            #container_api_methods
            pub fn get_total_relation_entry_count(&self) -> usize {
                self.get_relation_entry_count().values().sum()
            }
            pub fn get_relation_entry_count(&self) -> std::collections::BTreeMap<&'static str, usize> {
                [#((#stored_relations_names, self.#stored_relations.len()),)*].into_iter().collect()
            }
            pub fn get_total_uf_count(&self) -> (usize, usize) {
                self.get_uf_count().values().fold((0, 0), |(at, ar), (t, r)| (at + t, ar + r))
            }
            pub fn get_uf_count(&self) -> std::collections::BTreeMap<&'static str, (usize, usize)> {
                [#((#uf_ty_names, (self.uf.#uf_ident.len(), self.uf.#uf_ident.num_roots())),)*]
                    .into_iter()
                    .collect()
            }
            #[allow(clippy::let_and_return, unused_variables)]
            #[inline(never)]
            pub fn serialize(&self, out: &mut Vec<(Enode, Eclass)>) {
                #(self.#stored_relations.serialize(out);)*
            }
            /// Perform bottom-up tree extraction honoring `:cost` and `:unextractable`.
            pub fn extract(&self, target: impl Into<Eclass>) -> Option<ExtractExpr> {
                #[allow(unreachable_code, unused_variables)]
                let target: Eclass = target.into();
                #[allow(unreachable_code)]
                let mut serialized_egraph = Vec::new();
                self.serialize(&mut serialized_egraph);
                runtime::extract(serialized_egraph.into_iter(), target)
            }
            /// Perform bottom-up tree extraction using a custom [`CostFunction`].
            pub fn extract_with_cost<C: CostFunction<Enode, Eclass>>(
                &self,
                target: impl Into<Eclass>,
                cost_fn: &mut C,
            ) -> Option<ExtractExpr> {
                #[allow(unreachable_code, unused_variables)]
                let target: Eclass = target.into();
                #[allow(unreachable_code)]
                let mut serialized_egraph = Vec::new();
                self.serialize(&mut serialized_egraph);
                runtime::extract_with_cost(serialized_egraph.into_iter(), target, cost_fn)
            }
            /// Perform deduplicated DAG extraction honoring `:cost` and `:unextractable`.
            pub fn extract_dag(&self, target: impl Into<Eclass>) -> Option<ExtractedDag<Enode>> {
                self.extract_dag_with_cost(target, &mut DefaultCost)
            }
            /// Perform deduplicated DAG extraction using a custom [`CostFunction`].
            pub fn extract_dag_with_cost<C: CostFunction<Enode, Eclass>>(
                &self,
                target: impl Into<Eclass>,
                cost_fn: &mut C,
            ) -> Option<ExtractedDag<Enode>> {
                #[allow(unreachable_code, unused_variables)]
                let target: Eclass = target.into();
                #[allow(unreachable_code)]
                let mut serialized_egraph = Vec::new();
                self.serialize(&mut serialized_egraph);
                runtime::extract_dag_with_cost(serialized_egraph.into_iter(), target, cost_fn)
            }
            /// Perform deduplicated DAG extraction for multiple roots using a custom [`CostFunction`].
            pub fn extract_many_dag_with_cost<C: CostFunction<Enode, Eclass>>(
                &self,
                targets: impl IntoIterator<Item = Eclass>,
                cost_fn: &mut C,
            ) -> Option<ExtractedDag<Enode>> {
                #[allow(unreachable_code)]
                let mut serialized_egraph = Vec::new();
                self.serialize(&mut serialized_egraph);
                runtime::extract_many_dag_with_cost(serialized_egraph.into_iter(), targets, cost_fn)
            }
            #explain_api_methods
            pub fn emit_graphviz(&self) -> String {
                let mut serialized_egraph = Vec::new();
                self.serialize(&mut serialized_egraph);
                runtime::emit_graphviz(serialized_egraph.into_iter())
            }
            #canonicalize
        }

        #(#eclass_provider_impls)*

        impl std::ops::Deref for #theory_ty {
            type Target = #theory_delta_ty;
            fn deref(&self) -> &Self::Target { &self.delta }
        }
        impl std::ops::DerefMut for #theory_ty {
            fn deref_mut(&mut self) -> &mut Self::Target { &mut self.delta }
        }
        #(#cgu_shard_mods)*
    }
}
