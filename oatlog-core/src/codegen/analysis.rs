use crate::{
    codegen::{ident, query},
    frontend::primitive::PrimReturnKind,
    ids::{ColumnId, TypeId},
    lir::{IndexInfo, RelationKind, Theory, TypeKind},
};
use itertools::Itertools as _;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use std::collections::{BTreeMap, BTreeSet};
pub(crate) fn codegen_analysis_propagate(theory: &Theory) -> TokenStream {
    if theory.analyses.is_empty() {
        return quote! {};
    }
    let best_analysis_sorts: BTreeMap<crate::ids::RelationId, Vec<TypeId>> = {
        let mut m: BTreeMap<crate::ids::RelationId, Vec<TypeId>> = BTreeMap::new();
        for b in &theory.best_enodes {
            if let Some(ar) = b.analysis_rel {
                m.entry(ar).or_default().push(b.sort);
            }
        }
        m
    };
    let multi_analysis = theory.analyses.len() > 1;
    let mut blocks = TokenStream::new();
    let mut all_source_vars = Vec::new();
    let mut seen_sources = BTreeSet::new();

    for (a_idx, analysis) in theory.analyses.iter().enumerate() {
        let analysis_rel = theory.relations[analysis.analysis_rel]
            .as_ref()
            .expect("analysis relation must exist in LIR");
        let analysis_var = ident::rel_var(analysis_rel);
        let sort_type = &theory.types[analysis.sort];
        let sort_uf = ident::type_uf(sort_type);
        let best_dirty_fields: Vec<TokenStream> = best_analysis_sorts
            .get(&analysis.analysis_rel)
            .into_iter()
            .flatten()
            .map(|&s| {
                use heck::ToSnakeCase as _;
                let f = format_ident!("best_{}", theory.types[s].name.to_snake_case());
                quote! { #f.analysis_dirty }
            })
            .collect();

        let mut pending_inits = Vec::new();
        let mut pass1_hooks = Vec::new();
        let mut pass2_hooks = Vec::new();
        let has_modify = analysis.modify_fn.is_some();

        for (h_idx, hook) in analysis.hooks.iter().enumerate() {
            let ctor_rel = theory.relations[hook.ctor_rel]
                .as_ref()
                .expect("analysis hook ctor must exist in LIR");
            let ctor_var = ident::rel_var(ctor_rel);
            if seen_sources.insert(hook.ctor_rel) {
                all_source_vars.push(ctor_var.clone());
            }

            let RelationKind::Table { index_to_info, .. } = &ctor_rel.kind else {
                panic!("analysis hook ctor must be a table");
            };
            let (key_columns, out_col) = index_to_info
                .iter()
                .find_map(|info| match info {
                    IndexInfo::Fd {
                        key_columns,
                        value_columns,
                        ..
                    } if value_columns.len() == 1 => {
                        Some((key_columns, *value_columns.keys().next().unwrap()))
                    }
                    _ => None,
                })
                .expect("analysis hook ctor must have a single-output FD");

            let make_rel = theory.relations[hook.make_rel]
                .as_ref()
                .expect("analysis make primitive must exist in LIR");
            let RelationKind::Primitive {
                takes_uf,
                ctx_kind,
                return_kind,
                ..
            } = make_rel.kind
            else {
                panic!("analysis make_rel must be a primitive");
            };
            let make_fn = format_ident!("{}", make_rel.name);
            let uf_arg = takes_uf.then(|| quote!(&mut self.uf));

            let all_cols = ctor_rel
                .columns
                .enumerate()
                .map(ident::column)
                .collect_vec();
            let out_ident = ident::column(out_col);

            let sort_is_slotted = theory.types[analysis.sort].is_slotted();
            let sort_raw_ty = ident::type_raw_ty(&theory.types[analysis.sort]);
            let canon_cols: Vec<TokenStream> = ctor_rel
                .columns
                .iter_enumerate()
                .filter_map(|(c, ty_id)| {
                    let ty = &theory.types[ty_id];
                    let col_ident = ident::column(c);
                    match ty.kind {
                        TypeKind::Symbolic => {
                            let col_uf = ident::type_uf(ty);
                            Some(quote! { let #col_ident = self.uf.#col_uf.find(#col_ident); })
                        }
                        TypeKind::Slotted => {
                            let col_uf = ident::type_uf(ty);
                            Some(quote! { let #col_ident = self.uf.#col_uf.find_applied(&mut self.uf.slots, #col_ident); })
                        }
                        TypeKind::Primitive { .. } => None,
                    }
                })
                .collect();

            let mut pass1_fetch_metas = Vec::new();
            let mut pass2_fetch_metas = Vec::new();
            let mut make_inputs = Vec::new();
            let mut sort_key_exprs = Vec::new();

            for &c in key_columns {
                let col_ident = ident::column(c);
                if ctor_rel.columns[c] == analysis.sort {
                    let meta_ident = format_ident!("__meta_{}", c.0);
                    let raw_expr = if sort_is_slotted {
                        quote! { #col_ident.id }
                    } else {
                        quote! { #col_ident }
                    };
                    sort_key_exprs.push(raw_expr.clone());
                    pass1_fetch_metas.push(quote! {
                        let Some(#meta_ident) = self.#analysis_var.get_analysis(#raw_expr) else {
                            __deferred.push((#(#all_cols,)*));
                            continue;
                        };
                    });
                    pass2_fetch_metas.push(quote! {
                        let Some(#meta_ident) = self.#analysis_var.get_analysis(#raw_expr) else {
                            continue;
                        };
                    });
                    if hook.pass_child_ids {
                        make_inputs.push(quote!(#col_ident));
                    }
                    make_inputs.push(quote!(#meta_ident));
                } else {
                    make_inputs.push(quote!(#col_ident));
                }
            }
            let out_raw_expr = if sort_is_slotted {
                quote! { #out_ident.id }
            } else {
                quote! { #out_ident }
            };
            let push_modified_stmt = has_modify.then(|| {
                quote! { __modified.push(#out_raw_expr); }
            });

            let call = query::prim_call_expr(&make_fn, uf_arg, ctx_kind, &make_inputs);

            let wrap_call = |apply_body: TokenStream| match return_kind {
                PrimReturnKind::DirectVal => quote! {
                    let __val = #call;
                    #apply_body
                },
                PrimReturnKind::OptionVal => quote! {
                    if let Some(__val) = #call {
                        #apply_body
                    }
                },
                PrimReturnKind::TupleVal => quote! {
                    let (__val,) = #call;
                    #apply_body
                },
                PrimReturnKind::Iter => quote! {
                    if let Some((__val,)) = #call.next() {
                        #apply_body
                    }
                },
                PrimReturnKind::BoolPred => {
                    panic!("predicate primitive cannot be used as analysis make function")
                }
            };

            let pass1_apply = wrap_call(quote! {
                let (__changed, __tightened) = self.#analysis_var.set_analysis(
                    #out_raw_expr,
                    __val,
                    &mut self.uf,
                    ctx,
                    self.latest_timestamp,
                );
                if __changed {
                    __pass1_progress = true;
                    #(self.#best_dirty_fields.push(#out_raw_expr);)*
                    #push_modified_stmt
                }
                if __tightened {
                    self.#analysis_var.tightened_keys.push(#out_raw_expr);
                }
            });

            let pending_var = format_ident!("__analysis_pending_{a_idx}_{h_idx}");
            if multi_analysis {
                pending_inits.push(quote! {
                    let mut #pending_var = self.#ctor_var.analysis_new.clone();
                });
            } else {
                pending_inits.push(quote! {
                    let mut #pending_var = std::mem::take(&mut self.#ctor_var.analysis_new);
                });
            }

            pass1_hooks.push(quote! {
                if !#pending_var.is_empty() {
                    let mut __deferred = Vec::new();
                    for (#(#all_cols,)*) in #pending_var.drain(..) {
                        #(#canon_cols)*
                        #(#pass1_fetch_metas)*
                        #pass1_apply
                    }
                    if !__deferred.is_empty() {
                        __any_deferred = true;
                    }
                    #pending_var = __deferred;
                }
            });

            if !sort_key_exprs.is_empty() {
                let pass2_apply = wrap_call(quote! {
                    let (__changed, __tightened) = self.#analysis_var.set_analysis(
                        #out_raw_expr,
                        __val,
                        &mut self.uf,
                        ctx,
                        self.latest_timestamp,
                    );
                    if __changed {
                        #(self.#best_dirty_fields.push(#out_raw_expr);)*
                        #push_modified_stmt
                    }
                    if __tightened {
                        self.#analysis_var.tightened_keys.push(#out_raw_expr);
                    }
                });
                let ctor_has_parent_index = ctor_rel
                    .columns
                    .iter()
                    .any(|ty| theory.types[ty].is_slotted())
                    && !(ctor_rel.columns.len() == 2
                        && key_columns.len() == 1
                        && key_columns.contains(&ColumnId(0))
                        && theory.types[ctor_rel.columns[ColumnId(0)]].is_slotted()
                        && !theory.types[ctor_rel.columns[ColumnId(1)]].is_slotted());
                let iter_expr = if ctor_has_parent_index {
                    quote! { self.#ctor_var.iter_live_rows_touching(&__tightened) }
                } else {
                    quote! { self.#ctor_var.iter_live_rows() }
                };
                pass2_hooks.push(quote! {
                    for (#(#all_cols,)*) in #iter_expr {
                        let __touches = false #(|| __tightened_contains(&__tightened, #sort_key_exprs))*;
                        if !__touches {
                            continue;
                        }
                        #(#pass2_fetch_metas)*
                        #pass2_apply
                    }
                });
            }
            let _ = &sort_raw_ty;
        }

        let sort_is_slotted = theory.types[analysis.sort].is_slotted();
        let sort_raw_ty = ident::type_raw_ty(&theory.types[analysis.sort]);
        let canon_tightened_k = if sort_is_slotted {
            quote! { self.uf.#sort_uf.find_root_imm(__k) }
        } else {
            quote! { self.uf.#sort_uf.find(__k) }
        };
        let canon_tightened_ref = if sort_is_slotted {
            quote! { *__k = self.uf.#sort_uf.find_root_imm(*__k); }
        } else {
            quote! { *__k = self.uf.#sort_uf.find(*__k); }
        };
        let pass2_block = if pass2_hooks.is_empty() {
            if !best_dirty_fields.is_empty() || has_modify {
                let mod_push = has_modify.then(|| quote! { __modified.push(__ck); });
                quote! {
                    for __k in self.#analysis_var.tightened_keys.drain(..) {
                        let __ck = #canon_tightened_k;
                        #(self.#best_dirty_fields.push(__ck);)*
                        #mod_push
                    }
                }
            } else {
                quote! { self.#analysis_var.tightened_keys.clear(); }
            }
        } else {
            let record_best_stmt = quote! {
                #(self.#best_dirty_fields.extend_from_slice(&__tightened);)*
            };
            let record_mod_stmt = has_modify.then(|| {
                quote! { __modified.extend_from_slice(&__tightened); }
            });
            quote! {
                let __tightened_contains = |keys: &[#sort_raw_ty], target: #sort_raw_ty| -> bool {
                    if keys.len() <= 8 {
                        keys.contains(&target)
                    } else {
                        keys.binary_search(&target).is_ok()
                    }
                };
                for _ in 0..16 {
                    if self.#analysis_var.tightened_keys.is_empty() {
                        break;
                    }
                    let mut __tightened = std::mem::take(&mut self.#analysis_var.tightened_keys);
                    for __k in &mut __tightened {
                        #canon_tightened_ref
                    }
                    __tightened.sort_unstable();
                    __tightened.dedup();
                    #record_best_stmt
                    #record_mod_stmt
                    #(#pass2_hooks)*
                }
                self.#analysis_var.tightened_keys.clear();
            }
        };

        let modify_init = has_modify.then(|| {
            quote! { let mut __modified: Vec<#sort_raw_ty> = Vec::new(); }
        });
        let modify_block = analysis.modify_fn.map(|modify_fn_str| {
            let modify_fn_tok: TokenStream = modify_fn_str
                .parse()
                .expect("valid analysis :modify fn path");
            let eclass_expr = if sort_is_slotted {
                quote! { runtime::Applied::new(__k, self.uf.#sort_uf.live_slots(__k)) }
            } else {
                quote! { __k }
            };
            let call_stmt = if theory.context_ty.is_some() {
                quote! { #modify_fn_tok(self, __eclass, __data, ctx); }
            } else {
                quote! { #modify_fn_tok(self, __eclass, __data); }
            };
            quote! {
                if !__modified.is_empty() {
                    for __k in &mut __modified {
                        #canon_tightened_ref
                    }
                    __modified.sort_unstable();
                    __modified.dedup();
                    for __k in __modified {
                        let __k = #canon_tightened_k;
                        if let Some(__data) = self.#analysis_var.get_analysis(__k) {
                            let __eclass = #eclass_expr;
                            #call_stmt
                        }
                    }
                }
            }
        });

        blocks.extend(quote! {
            {
                #modify_init
                #(#pending_inits)*
                loop {
                    let mut __pass1_progress = false;
                    let mut __any_deferred = false;
                    #(#pass1_hooks)*
                    if !__any_deferred || !__pass1_progress {
                        break;
                    }
                }
                #pass2_block
                #modify_block
            }
        });
    }

    if multi_analysis {
        blocks.extend(quote! {
            #(self.#all_source_vars.analysis_new.clear();)*
        });
    }

    blocks
}
