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
pub(crate) fn codegen_analysis_propagate(
    theory: &Theory,
    confluent_analysis_rels: &BTreeSet<crate::ids::RelationId>,
) -> TokenStream {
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
        let record_tightened = confluent_analysis_rels.contains(&analysis.analysis_rel);
        let tightened_out_var = format_ident!("__confluent_tightened_{}", analysis.analysis_rel.0);
        let best_dirty_fields: Vec<syn::Ident> = best_analysis_sorts
            .get(&analysis.analysis_rel)
            .into_iter()
            .flatten()
            .map(|&s| {
                use heck::ToSnakeCase as _;
                format_ident!(
                    "best_analysis_dirty_{}",
                    theory.types[s].name.to_snake_case()
                )
            })
            .collect();

        let mut pending_inits = Vec::new();
        let mut pass1_hooks = Vec::new();
        let mut pass2_hooks = Vec::new();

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
            let record_best = if !best_dirty_fields.is_empty() {
                quote! {
                    #(self.#best_dirty_fields.push(#canon_tightened_k);)*
                }
            } else {
                quote! {}
            };
            if record_tightened || !best_dirty_fields.is_empty() {
                let rec_conf = if record_tightened {
                    quote! { #tightened_out_var.push(#canon_tightened_k); }
                } else {
                    quote! {}
                };
                quote! {
                    for __k in self.#analysis_var.tightened_keys.drain(..) {
                        #rec_conf
                        #record_best
                    }
                }
            } else {
                quote! { self.#analysis_var.tightened_keys.clear(); }
            }
        } else {
            let record_stmt = if record_tightened {
                quote! { #tightened_out_var.extend_from_slice(&__tightened); }
            } else {
                quote! {}
            };
            let record_best_stmt = quote! {
                #(self.#best_dirty_fields.extend_from_slice(&__tightened);)*
            };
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
                    #record_stmt
                    #record_best_stmt
                    #(#pass2_hooks)*
                }
                self.#analysis_var.tightened_keys.clear();
            }
        };

        blocks.extend(quote! {
            {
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

pub(crate) fn codegen_confluent_propagate(theory: &Theory) -> (TokenStream, TokenStream) {
    if theory.confluents.is_empty() {
        return (quote! {}, quote! {});
    }

    let mut snapshot_stmts = TokenStream::new();
    let mut seen_pending_ctors = BTreeSet::new();
    let mut seen_tightened_analyses = BTreeSet::new();

    for conf in &theory.confluents {
        if seen_tightened_analyses.insert(conf.analysis_rel) {
            let sort_raw_ty = ident::type_raw_ty(&theory.types[conf.sort]);
            let t_var = format_ident!("__confluent_tightened_{}", conf.analysis_rel.0);
            snapshot_stmts.extend(quote! {
                let mut #t_var: Vec<#sort_raw_ty> = Vec::new();
            });
        }
        for hook in &conf.hooks {
            if seen_pending_ctors.insert(hook.ctor_rel) {
                let ctor_rel = theory.relations[hook.ctor_rel]
                    .as_ref()
                    .expect("confluent hook ctor must exist in LIR");
                let ctor_var = ident::rel_var(ctor_rel);
                let p_var = format_ident!("__confluent_pending_{}", hook.ctor_rel.0);
                snapshot_stmts.extend(quote! {
                    let mut #p_var = self.#ctor_var.analysis_new.clone();
                });
            }
        }
    }

    let mut body = TokenStream::new();
    for conf in &theory.confluents {
        let analysis_rel = theory.relations[conf.analysis_rel]
            .as_ref()
            .expect("confluent analysis relation must exist in LIR");
        let analysis_var = ident::rel_var(analysis_rel);
        let sort_type = &theory.types[conf.sort];
        let sort_is_slotted = sort_type.is_slotted();
        let sort_ty = ident::type_raw_ty(sort_type);
        let sort_uf = ident::type_uf(sort_type);
        let sort_union_rule = ident::type_union_rule(sort_type);
        let tightened_var = format_ident!("__confluent_tightened_{}", conf.analysis_rel.0);

        // Group hooks by ctor_rel, preserving declaration order.
        let mut grouped: Vec<(crate::ids::RelationId, Vec<&crate::lir::ConfluentHook>)> =
            Vec::new();
        for hook in &conf.hooks {
            if let Some((_, list)) = grouped.iter_mut().find(|(r, _)| *r == hook.ctor_rel) {
                list.push(hook);
            } else {
                grouped.push((hook.ctor_rel, vec![hook]));
            }
        }

        let mut pass1_blocks = TokenStream::new();
        let mut pass2_blocks = TokenStream::new();

        for (ctor_rel_id, hooks) in grouped {
            let ctor_rel = theory.relations[ctor_rel_id]
                .as_ref()
                .expect("confluent hook ctor must exist in LIR");
            let ctor_var = ident::rel_var(ctor_rel);
            let subsume_fn = ident::delta_subsume_row(ctor_rel);
            let pending_var = format_ident!("__confluent_pending_{}", ctor_rel_id.0);

            let RelationKind::Table { index_to_info, .. } = &ctor_rel.kind else {
                panic!("confluent hook ctor must be a table");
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
                .expect("confluent hook ctor must have a single-output FD");

            let all_cols = ctor_rel
                .columns
                .enumerate()
                .map(ident::column)
                .collect_vec();
            let key_idents = key_columns.iter().copied().map(ident::column).collect_vec();
            let out_ident = ident::column(out_col);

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

            let mut fetch_metas = Vec::new();
            let mut touch_idents = Vec::new();
            for &c in key_columns {
                if ctor_rel.columns[c] == conf.sort {
                    let col_ident = ident::column(c);
                    let meta_ident = format_ident!("__cmeta_{}", c.0);
                    let raw_expr = if sort_is_slotted {
                        quote! { #col_ident.id }
                    } else {
                        quote! { #col_ident }
                    };
                    touch_idents.push(raw_expr.clone());
                    fetch_metas.push(quote! {
                        let Some(#meta_ident) = self.#analysis_var.get_analysis(#raw_expr) else {
                            continue;
                        };
                    });
                }
            }
            let any_out_meta = hooks.iter().any(|h| h.pass_out_meta);
            if any_out_meta {
                let raw_out = if sort_is_slotted {
                    quote! { #out_ident.id }
                } else {
                    quote! { #out_ident }
                };
                touch_idents.push(raw_out.clone());
                fetch_metas.push(quote! {
                    let Some(__cmeta_out) = self.#analysis_var.get_analysis(#raw_out) else {
                        continue;
                    };
                });
            }

            let mut hook_attempts = TokenStream::new();
            for hook in hooks {
                let fn_rel = theory.relations[hook.fn_rel]
                    .as_ref()
                    .expect("confluent hook primitive must exist in LIR");
                let RelationKind::Primitive {
                    takes_uf,
                    ctx_kind,
                    return_kind,
                    ..
                } = fn_rel.kind
                else {
                    panic!("confluent hook fn_rel must be a primitive");
                };
                let fn_ident = format_ident!("{}", fn_rel.name);
                let uf_arg = takes_uf.then(|| quote!(&mut self.uf));

                let mut inputs = Vec::new();
                for &c in key_columns {
                    let col_ident = ident::column(c);
                    if ctor_rel.columns[c] == conf.sort {
                        let meta_ident = format_ident!("__cmeta_{}", c.0);
                        if hook.pass_child_ids {
                            inputs.push(quote!(#col_ident));
                        }
                        inputs.push(quote!(#meta_ident));
                    } else {
                        inputs.push(quote!(#col_ident));
                    }
                }
                if hook.pass_out_meta {
                    inputs.push(quote!(__cmeta_out));
                }

                let call = query::prim_call_expr(&fn_ident, uf_arg, ctx_kind, &inputs);
                let apply_action = match hook.target {
                    crate::lir::ConfluentTarget::Id => {
                        if sort_is_slotted {
                            quote! {
                                let __rhs = self.uf.#sort_uf.find_applied(&mut self.uf.slots, __res);
                                let __lhs = self.uf.#sort_uf.find_applied(&mut self.uf.slots, #out_ident);
                                if __lhs != __rhs {
                                    self.uf.#sort_union_rule(__lhs, __rhs, "confluent");
                                }
                                self.delta.#subsume_fn((#(#key_idents,)*));
                                __confluent_hook_fired = true;
                                continue;
                            }
                        } else {
                            quote! {
                                let __rhs = self.uf.#sort_uf.find(__res);
                                let __lhs = self.uf.#sort_uf.find(#out_ident);
                                if __lhs != __rhs {
                                    self.uf.#sort_union_rule(__lhs, __rhs, "confluent");
                                }
                                self.delta.#subsume_fn((#(#key_idents,)*));
                                __confluent_hook_fired = true;
                                continue;
                            }
                        }
                    }
                    crate::lir::ConfluentTarget::Ctor(target_rel_id) => {
                        let target_rel = theory.relations[target_rel_id]
                            .as_ref()
                            .expect("confluent target ctor must exist in LIR");
                        let target_var = ident::rel_var(target_rel);
                        let target_insert = ident::delta_insert_row(target_rel);
                        let arg_ty = &theory.types[target_rel.columns[ColumnId(0)]];
                        let canon_arg = match arg_ty.kind {
                            TypeKind::Symbolic => {
                                let arg_uf = ident::type_uf(arg_ty);
                                quote! { self.uf.#arg_uf.find(__res) }
                            }
                            TypeKind::Slotted => {
                                let arg_uf = ident::type_uf(arg_ty);
                                quote! { self.uf.#arg_uf.find_applied(&mut self.uf.slots, __res) }
                            }
                            TypeKind::Primitive { .. } => quote! { __res },
                        };
                        if sort_is_slotted {
                            quote! {
                                let __arg = #canon_arg;
                                let __rhs = if let Some((__existing,)) = self.#target_var.get_raw((__arg,), &mut self.uf) {
                                    self.uf.#sort_uf.find_applied(&mut self.uf.slots, __existing)
                                } else {
                                    let __fresh = runtime::Applied::closed(self.uf.#sort_uf.add_closed());
                                    self.delta.#target_insert((__arg, __fresh));
                                    __fresh
                                };
                                let __lhs = self.uf.#sort_uf.find_applied(&mut self.uf.slots, #out_ident);
                                if __lhs != __rhs {
                                    self.uf.#sort_union_rule(__lhs, __rhs, "confluent");
                                }
                                self.delta.#subsume_fn((#(#key_idents,)*));
                                __confluent_hook_fired = true;
                                continue;
                            }
                        } else {
                            quote! {
                                let __arg = #canon_arg;
                                let __rhs = if let Some((__existing,)) = self.#target_var.get_raw((__arg,)) {
                                    self.uf.#sort_uf.find(__existing)
                                } else {
                                    let __fresh = self.uf.#sort_uf.add_eclass();
                                    self.delta.#target_insert((__arg, __fresh));
                                    __fresh
                                };
                                let __lhs = self.uf.#sort_uf.find(#out_ident);
                                if __lhs != __rhs {
                                    self.uf.#sort_union_rule(__lhs, __rhs, "confluent");
                                }
                                self.delta.#subsume_fn((#(#key_idents,)*));
                                __confluent_hook_fired = true;
                                continue;
                            }
                        }
                    }
                };

                let wrapped = match return_kind {
                    PrimReturnKind::DirectVal => quote! {
                        {
                            let __res = #call;
                            #apply_action
                        }
                    },
                    PrimReturnKind::OptionVal => quote! {
                        if let Some(__res) = #call {
                            #apply_action
                        }
                    },
                    PrimReturnKind::TupleVal => quote! {
                        {
                            let (__res,) = #call;
                            #apply_action
                        }
                    },
                    PrimReturnKind::Iter => quote! {
                        if let Some((__res,)) = #call.next() {
                            #apply_action
                        }
                    },
                    PrimReturnKind::BoolPred => {
                        panic!("predicate primitive cannot be used as confluent hook")
                    }
                };
                hook_attempts.extend(wrapped);
            }

            pass1_blocks.extend(quote! {
                for (#(#all_cols,)*) in #pending_var.drain(..) {
                    #(#canon_cols)*
                    #(#fetch_metas)*
                    #hook_attempts
                }
            });

            if !touch_idents.is_empty() {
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
                    quote! { self.#ctor_var.iter_live_rows_touching(&#tightened_var) }
                } else {
                    quote! { self.#ctor_var.iter_live_rows() }
                };
                pass2_blocks.extend(quote! {
                    {
                        let mut __touched = Vec::new();
                        for (#(#all_cols,)*) in #iter_expr {
                            let __touches = false #(|| __ct_contains(&#tightened_var, #touch_idents))*;
                            if __touches {
                                __touched.push((#(#all_cols,)*));
                            }
                        }
                        if __touched.len() > 1 {
                            __touched.sort_unstable();
                            __touched.dedup();
                        }
                        for (#(#all_cols,)*) in __touched {
                            #(#canon_cols)*
                            #(#fetch_metas)*
                            #hook_attempts
                        }
                    }
                });
            }
        }

        body.extend(quote! {
            #pass1_blocks
            if !#tightened_var.is_empty() {
                #tightened_var.sort_unstable();
                #tightened_var.dedup();
                let __ct_contains = |keys: &[#sort_ty], target: #sort_ty| -> bool {
                    if keys.len() <= 8 {
                        keys.contains(&target)
                    } else {
                        keys.binary_search(&target).is_ok()
                    }
                };
                #pass2_blocks
            }
        });
    }

    (snapshot_stmts, body)
}

