use crate::{
    codegen::{ident, serde_skip},
    lir::Theory,
};
use itertools::Itertools as _;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use std::collections::BTreeMap;
pub(crate) fn codegen_aggregate_propagate(
    theory: &Theory,
    table_bit_index: &BTreeMap<crate::ids::RelationId, usize>,
) -> TokenStream {
    if theory.aggregates.is_empty() {
        return quote! {};
    }
    let mut blocks = TokenStream::new();
    for agg in &theory.aggregates {
        let src_rel = theory.relations[agg.source_rel]
            .as_ref()
            .expect("aggregate source relation must exist in LIR");
        let dst_rel = theory.relations[agg.target_rel]
            .as_ref()
            .expect("aggregate target relation must exist in LIR");
        let src_var = ident::rel_var(src_rel);
        let dst_var = ident::rel_var(dst_rel);
        let src_cols = src_rel.columns.enumerate().map(ident::column).collect_vec();

        let key_group_tys: Vec<TokenStream> = agg
            .key_cols
            .iter()
            .map(|&c| {
                let ty = &theory.types[src_rel.columns[c]];
                if ty.is_slotted() {
                    ident::type_raw_ty(ty)
                } else {
                    ident::type_ty(ty)
                }
            })
            .collect();
        let key_group_exprs: Vec<TokenStream> = agg
            .key_cols
            .iter()
            .map(|&c| {
                let col = ident::column(c);
                let ty = &theory.types[src_rel.columns[c]];
                if ty.is_slotted() {
                    quote! { #col.id }
                } else {
                    quote! { #col }
                }
            })
            .collect();
        let key_unpacked: Vec<syn::Ident> = (0..agg.key_cols.len())
            .map(|i| format_ident!("__ak_{i}"))
            .collect();
        let key_reconstructed: Vec<TokenStream> = agg
            .key_cols
            .iter()
            .enumerate()
            .map(|(i, &c)| {
                let kv = &key_unpacked[i];
                let ty = &theory.types[src_rel.columns[c]];
                if ty.is_slotted() {
                    let uf = ident::type_uf(ty);
                    quote! { runtime::Applied::new(#kv, self.uf.#uf.live_slots(#kv)) }
                } else {
                    quote! { #kv }
                }
            })
            .collect();

        let build_rows = match &agg.op {
            crate::lir::AggregateOp::Count => quote! {
                let mut __groups: std::collections::BTreeMap<(#(#key_group_tys,)*), i64> =
                    std::collections::BTreeMap::new();
                for (#(#src_cols,)*) in self.#src_var.iter_all() {
                    *__groups.entry((#(#key_group_exprs,)*)).or_insert(0i64) += 1i64;
                }
                let mut __agg_rows = Vec::with_capacity(__groups.len());
                for ((#(#key_unpacked,)*), __val) in __groups {
                    __agg_rows.push((#(#key_reconstructed,)* __val,));
                }
            },
            crate::lir::AggregateOp::Sum(val_col) => {
                let val_ty_data = &theory.types[src_rel.columns[*val_col]];
                let val_ty = ident::type_ty(val_ty_data);
                let val_id = ident::column(*val_col);
                let update_stmt = if val_ty_data.name == "f64" {
                    quote! {
                        __groups
                            .entry((#(#key_group_exprs,)*))
                            .and_modify(|e| *e = OrdF64(e.0 + #val_id.0))
                            .or_insert(#val_id);
                    }
                } else {
                    quote! {
                        *__groups.entry((#(#key_group_exprs,)*)).or_insert(0i64) += #val_id;
                    }
                };
                quote! {
                    let mut __groups: std::collections::BTreeMap<(#(#key_group_tys,)*), #val_ty> =
                        std::collections::BTreeMap::new();
                    for (#(#src_cols,)*) in self.#src_var.iter_all() {
                        #update_stmt
                    }
                    let mut __agg_rows = Vec::with_capacity(__groups.len());
                    for ((#(#key_unpacked,)*), __val) in __groups {
                        __agg_rows.push((#(#key_reconstructed,)* __val,));
                    }
                }
            }
            crate::lir::AggregateOp::Min(val_col) => {
                let val_ty = ident::type_ty(&theory.types[src_rel.columns[*val_col]]);
                let val_id = ident::column(*val_col);
                quote! {
                    let mut __groups: std::collections::BTreeMap<(#(#key_group_tys,)*), #val_ty> =
                        std::collections::BTreeMap::new();
                    for (#(#src_cols,)*) in self.#src_var.iter_all() {
                        __groups
                            .entry((#(#key_group_exprs,)*))
                            .and_modify(|e| { if #val_id < *e { *e = #val_id; } })
                            .or_insert(#val_id);
                    }
                    let mut __agg_rows = Vec::with_capacity(__groups.len());
                    for ((#(#key_unpacked,)*), __val) in __groups {
                        __agg_rows.push((#(#key_reconstructed,)* __val,));
                    }
                }
            }
            crate::lir::AggregateOp::Max(val_col) => {
                let val_ty = ident::type_ty(&theory.types[src_rel.columns[*val_col]]);
                let val_id = ident::column(*val_col);
                quote! {
                    let mut __groups: std::collections::BTreeMap<(#(#key_group_tys,)*), #val_ty> =
                        std::collections::BTreeMap::new();
                    for (#(#src_cols,)*) in self.#src_var.iter_all() {
                        __groups
                            .entry((#(#key_group_exprs,)*))
                            .and_modify(|e| { if #val_id > *e { *e = #val_id; } })
                            .or_insert(#val_id);
                    }
                    let mut __agg_rows = Vec::with_capacity(__groups.len());
                    for ((#(#key_unpacked,)*), __val) in __groups {
                        __agg_rows.push((#(#key_reconstructed,)* __val,));
                    }
                }
            }
            crate::lir::AggregateOp::TopK {
                item_cols,
                score_cols,
                k,
                min_score,
                ascending,
            } => {
                use heck::ToSnakeCase as _;
                let agg_snake = dst_rel.name.to_snake_case();
                let limit_field = format_ident!("agg_limit_{agg_snake}");
                let min_score_field = format_ident!("agg_min_score_{agg_snake}");
                let item_group_tys: Vec<TokenStream> = item_cols
                    .iter()
                    .map(|&c| {
                        let ty = &theory.types[src_rel.columns[c]];
                        if ty.is_slotted() {
                            ident::type_raw_ty(ty)
                        } else {
                            ident::type_ty(ty)
                        }
                    })
                    .collect();
                let item_extracts: Vec<TokenStream> = item_cols
                    .iter()
                    .map(|&c| {
                        let id = ident::column(c);
                        let ty = &theory.types[src_rel.columns[c]];
                        if ty.is_slotted() {
                            quote! { #id.id }
                        } else {
                            quote! { #id }
                        }
                    })
                    .collect();
                let item_unpacked: Vec<syn::Ident> = (0..item_cols.len())
                    .map(|i| format_ident!("__ai_{i}"))
                    .collect();
                let item_reconstructs: Vec<TokenStream> = item_cols
                    .iter()
                    .enumerate()
                    .map(|(i, &c)| {
                        let iv = &item_unpacked[i];
                        let ty = &theory.types[src_rel.columns[c]];
                        if ty.is_slotted() {
                            let uf = ident::type_uf(ty);
                            quote! { runtime::Applied::new(#iv, self.uf.#uf.live_slots(#iv)) }
                        } else {
                            quote! { #iv }
                        }
                    })
                    .collect();
                let score_tys: Vec<TokenStream> = score_cols
                    .iter()
                    .map(|&c| ident::type_ty(&theory.types[src_rel.columns[c]]))
                    .collect();
                let score_ids: Vec<syn::Ident> =
                    score_cols.iter().copied().map(ident::column).collect();
                let first_score_id = &score_ids[0];
                let first_score_is_i64 = theory.types[src_rel.columns[score_cols[0]]].name == "i64";
                let min_filter = if first_score_is_i64 {
                    let default_min = match min_score {
                        Some(m) => quote! { Some(#m) },
                        None => quote! { None },
                    };
                    quote! {
                        if let Some(__min_s) = self.#min_score_field.unwrap_or(#default_min) {
                            if #first_score_id < __min_s {
                                continue;
                            }
                        }
                    }
                } else {
                    quote! {}
                };
                let cmp_expr = if *ascending {
                    quote! { a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)) }
                } else {
                    quote! { b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)) }
                };
                quote! {
                    let __k_limit = self.#limit_field.unwrap_or(#k);
                    let mut __groups: std::collections::BTreeMap<
                        (#(#key_group_tys,)*),
                        Vec<((#(#score_tys,)*), (#(#item_group_tys,)*))>
                    > = std::collections::BTreeMap::new();
                    for (#(#src_cols,)*) in self.#src_var.iter_all() {
                        #min_filter
                        __groups
                            .entry((#(#key_group_exprs,)*))
                            .or_default()
                            .push(((#(#score_ids,)*), (#(#item_extracts,)*)));
                    }
                    let mut __agg_rows = Vec::new();
                    for ((#(#key_unpacked,)*), mut __cands) in __groups {
                        __cands.sort_unstable_by(|a, b| #cmp_expr);
                        let mut __taken: Vec<(#(#item_group_tys,)*)> = Vec::with_capacity(__k_limit);
                        for (_, __item) in __cands {
                            if __taken.len() >= __k_limit {
                                break;
                            }
                            if !__taken.contains(&__item) {
                                __taken.push(__item);
                                let (#(#item_unpacked,)*) = __item;
                                __agg_rows.push((#(#key_reconstructed,)* #(#item_reconstructs,)*));
                            }
                        }
                    }
                }
            }
        };

        let dst_bit_idx = table_bit_index[&agg.target_rel];
        let dst_w = dst_bit_idx / 64;
        let dst_bit = 1u64 << (dst_bit_idx % 64);
        let force_check = if matches!(agg.op, crate::lir::AggregateOp::TopK { .. }) {
            use heck::ToSnakeCase as _;
            let agg_snake = dst_rel.name.to_snake_case();
            let force_field = format_ident!("agg_force_sync_{agg_snake}");
            quote! {
                let __forced = std::mem::take(&mut self.#force_field);
                if self.#src_var.changed_last_tick() || __forced {
                    #build_rows
                    if self.#dst_var.sync_aggregate_rows(__agg_rows, self.latest_timestamp) {
                        self.populated_mask[#dst_w] |= #dst_bit;
                        self.needs_clear_mask[#dst_w] |= #dst_bit;
                        __agg_any_changed = true;
                    }
                }
            }
        } else {
            quote! {
                if self.#src_var.changed_last_tick() {
                    #build_rows
                    if self.#dst_var.sync_aggregate_rows(__agg_rows, self.latest_timestamp) {
                        self.populated_mask[#dst_w] |= #dst_bit;
                        self.needs_clear_mask[#dst_w] |= #dst_bit;
                        __agg_any_changed = true;
                    }
                }
            }
        };

        blocks.extend(force_check);
    }

    quote! {
        let mut __agg_any_changed = false;
        #blocks
        changed |= __agg_any_changed;
    }
}


#[derive(Default)]
pub(crate) struct AggregateStateCodegen {
    pub(crate) fields: Vec<TokenStream>,
    pub(crate) force_sync_idents: Vec<syn::Ident>,
    pub(crate) resets: Vec<TokenStream>,
    pub(crate) methods: Vec<TokenStream>,
    pub(crate) cp_field_decls: Vec<TokenStream>,
    pub(crate) cp_captures: Vec<TokenStream>,
    pub(crate) cp_restores: Vec<TokenStream>,
}

pub(crate) fn codegen_aggregate_state(theory: &Theory) -> AggregateStateCodegen {
    use heck::ToSnakeCase as _;
    let mut out = AggregateStateCodegen::default();
    for agg in &theory.aggregates {
        if let crate::lir::AggregateOp::TopK { score_cols, .. } = &agg.op {
            let dst_rel = theory.relations[agg.target_rel].as_ref().unwrap();
            let src_rel = theory.relations[agg.source_rel].as_ref().unwrap();
            let agg_snake = dst_rel.name.to_snake_case();
            let limit_field = format_ident!("agg_limit_{agg_snake}");
            let min_score_field = format_ident!("agg_min_score_{agg_snake}");
            let force_field = format_ident!("agg_force_sync_{agg_snake}");
            let set_limit_fn = format_ident!("set_limit_{agg_snake}");
            let set_min_score_fn = format_ident!("set_min_score_{agg_snake}");
            let first_score_is_i64 = theory.types[src_rel.columns[score_cols[0]]].name == "i64";
            let serde_skip_local = serde_skip();
            let serde_default_attr = if cfg!(feature = "serde") {
                quote! { #[serde(default)] }
            } else {
                quote! {}
            };
            out.fields.push(quote! {
                #serde_default_attr
                #limit_field: Option<usize>,
                #serde_skip_local
                #force_field: bool,
            });
            out.cp_field_decls.push(quote! {
                #limit_field: Option<usize>,
                #force_field: bool,
            });
            out.cp_captures.push(quote! {
                #limit_field: self.#limit_field,
                #force_field: self.#force_field,
            });
            out.cp_restores.push(quote! {
                self.#limit_field = cp.#limit_field;
                self.#force_field = cp.#force_field;
            });
            out.resets.push(quote! {
                self.#limit_field = None;
                self.#force_field = false;
            });
            out.methods.push(quote! {
                #[allow(dead_code, unreachable_pub)]
                pub fn #set_limit_fn(&mut self, k: usize) {
                    if self.#limit_field != Some(k) {
                        self.#limit_field = Some(k);
                        self.#force_field = true;
                    }
                }
            });
            if first_score_is_i64 {
                out.fields.push(quote! {
                    #serde_default_attr
                    #min_score_field: Option<Option<i64>>,
                });
                out.cp_field_decls.push(quote! {
                    #min_score_field: Option<Option<i64>>,
                });
                out.cp_captures.push(quote! {
                    #min_score_field: self.#min_score_field,
                });
                out.cp_restores.push(quote! {
                    self.#min_score_field = cp.#min_score_field;
                });
                out.resets.push(quote! {
                    self.#min_score_field = None;
                });
                out.methods.push(quote! {
                    #[allow(dead_code, unreachable_pub)]
                    pub fn #set_min_score_fn(&mut self, min_score: Option<i64>) {
                        if self.#min_score_field != Some(min_score) {
                            self.#min_score_field = Some(min_score);
                            self.#force_field = true;
                        }
                    }
                });
            }
            out.force_sync_idents.push(force_field);
        }
    }
    out
}
