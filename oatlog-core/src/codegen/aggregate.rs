use crate::{codegen::ident, lir::Theory};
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

        let key_extracts: Vec<TokenStream> = agg
            .key_cols
            .iter()
            .map(|&c| {
                let col = ident::column(c);
                if theory.types[src_rel.columns[c]].is_slotted() {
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
                let __agg_rows: Vec<_> = runtime::aggregate_count(
                    self.#src_var.iter_all().map(|(#(#src_cols,)*)| (#(#key_extracts,)*)),
                )
                .into_iter()
                .map(|((#(#key_unpacked,)*), __val)| (#(#key_reconstructed,)* __val,))
                .collect();
            },
            crate::lir::AggregateOp::Sum(val_col)
            | crate::lir::AggregateOp::Min(val_col)
            | crate::lir::AggregateOp::Max(val_col) => {
                let val_id = ident::column(*val_col);
                let agg_fn = match &agg.op {
                    crate::lir::AggregateOp::Sum(_) => {
                        if theory.types[src_rel.columns[*val_col]].name == "f64" {
                            quote! { runtime::aggregate_sum_f64 }
                        } else {
                            quote! { runtime::aggregate_sum_i64 }
                        }
                    }
                    crate::lir::AggregateOp::Min(_) => quote! { runtime::aggregate_min },
                    crate::lir::AggregateOp::Max(_) => quote! { runtime::aggregate_max },
                    _ => unreachable!(),
                };
                quote! {
                    let __agg_rows: Vec<_> = #agg_fn(
                        self.#src_var.iter_all().map(|(#(#src_cols,)*)| ((#(#key_extracts,)*), #val_id)),
                    )
                    .into_iter()
                    .map(|((#(#key_unpacked,)*), __val)| (#(#key_reconstructed,)* __val,))
                    .collect();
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
                let ctrl_field = format_ident!("agg_ctrl_{}", dst_rel.name.to_snake_case());
                let item_extracts: Vec<TokenStream> = item_cols
                    .iter()
                    .map(|&c| {
                        let id = ident::column(c);
                        if theory.types[src_rel.columns[c]].is_slotted() {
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
                let score_ids: Vec<syn::Ident> =
                    score_cols.iter().copied().map(ident::column).collect();
                let first_score_is_i64 = theory.types[src_rel.columns[score_cols[0]]].name == "i64";
                let (min_score_expr, score_i64_fn) = if first_score_is_i64 {
                    let default_min = match min_score {
                        Some(m) => quote! { Some(#m) },
                        None => quote! { None },
                    };
                    (
                        quote! { self.#ctrl_field.effective_min_score(#default_min) },
                        quote! { |&(s0, ..)| s0 },
                    )
                } else {
                    (quote! { None }, quote! { |_| 0 })
                };
                quote! {
                    let __agg_rows: Vec<_> = runtime::aggregate_topk(
                        self.#src_var.iter_all().map(|(#(#src_cols,)*)| (
                            (#(#key_extracts,)*),
                            (#(#score_ids,)*),
                            (#(#item_extracts,)*),
                        )),
                        self.#ctrl_field.effective_limit(#k),
                        #min_score_expr,
                        #ascending,
                        #score_i64_fn,
                    )
                    .into_iter()
                    .map(|((#(#key_unpacked,)*), (#(#item_unpacked,)*))| {
                        (#(#key_reconstructed,)* #(#item_reconstructs,)*)
                    })
                    .collect();
                }
            }
        };

        let dst_bit_idx = table_bit_index[&agg.target_rel];
        let dst_w = dst_bit_idx / 64;
        let dst_bit = 1_u64 << (dst_bit_idx % 64);
        let sync_body = quote! {
            #build_rows
            if self.#dst_var.sync_aggregate_rows(__agg_rows, self.latest_timestamp) {
                self.populated_mask[#dst_w] |= #dst_bit;
                self.needs_clear_mask[#dst_w] |= #dst_bit;
                __agg_any_changed = true;
            }
        };
        if matches!(agg.op, crate::lir::AggregateOp::TopK { .. }) {
            use heck::ToSnakeCase as _;
            let ctrl_field = format_ident!("agg_ctrl_{}", dst_rel.name.to_snake_case());
            blocks.extend(quote! {
                let __forced = self.#ctrl_field.take_force_sync();
                if self.#src_var.changed_last_tick() || __forced {
                    #sync_body
                }
            });
        } else {
            blocks.extend(quote! {
                if self.#src_var.changed_last_tick() {
                    #sync_body
                }
            });
        }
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
    pub(crate) ctrl_idents: Vec<syn::Ident>,
    pub(crate) resets: Vec<TokenStream>,
    pub(crate) methods: Vec<TokenStream>,
    pub(crate) cp_field_decls: Vec<TokenStream>,
    pub(crate) cp_captures: Vec<TokenStream>,
    pub(crate) cp_restores: Vec<TokenStream>,
}

pub(crate) fn codegen_aggregate_state(theory: &Theory) -> AggregateStateCodegen {
    use heck::ToSnakeCase as _;
    let mut out = AggregateStateCodegen::default();
    let serde_default_attr = if cfg!(feature = "serde") {
        quote! { #[serde(default)] }
    } else {
        quote! {}
    };
    for agg in &theory.aggregates {
        if let crate::lir::AggregateOp::TopK { score_cols, .. } = &agg.op {
            let dst_rel = theory.relations[agg.target_rel].as_ref().unwrap();
            let src_rel = theory.relations[agg.source_rel].as_ref().unwrap();
            let agg_snake = dst_rel.name.to_snake_case();
            let ctrl_field = format_ident!("agg_ctrl_{agg_snake}");
            let set_limit_fn = format_ident!("set_limit_{agg_snake}");
            let set_min_score_fn = format_ident!("set_min_score_{agg_snake}");
            let first_score_is_i64 = theory.types[src_rel.columns[score_cols[0]]].name == "i64";
            out.fields.push(quote! {
                #serde_default_attr
                #ctrl_field: runtime::TopKControl,
            });
            out.cp_field_decls
                .push(quote! { #ctrl_field: runtime::TopKControl, });
            out.cp_captures
                .push(quote! { #ctrl_field: self.#ctrl_field, });
            out.cp_restores
                .push(quote! { self.#ctrl_field = cp.#ctrl_field; });
            out.resets.push(quote! { self.#ctrl_field.reset(); });
            out.methods.push(quote! {
                #[allow(dead_code, unreachable_pub)]
                pub fn #set_limit_fn(&mut self, k: usize) {
                    self.#ctrl_field.set_limit(k);
                }
            });
            if first_score_is_i64 {
                out.methods.push(quote! {
                    #[allow(dead_code, unreachable_pub)]
                    pub fn #set_min_score_fn(&mut self, min_score: Option<i64>) {
                        self.#ctrl_field.set_min_score(min_score);
                    }
                });
            }
            out.ctrl_idents.push(ctrl_field);
        }
    }
    out
}
