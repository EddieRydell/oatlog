use crate::{
    codegen::{
        ident,
        relation::{TableConfig, codegen_merge_stmt, find_col_expr, std_table::{StdUpdateCtx, StdUpdateOut}},
    },
    ids::{ColumnId, IndexId},
    lir::{MergeTy, TypeKind},
};
use itertools::Itertools as _;
use proc_macro2::TokenStream;
use quote::quote;
use std::collections::{BTreeMap, BTreeSet};

#[allow(clippy::too_many_arguments)]
pub(crate) fn codegen_update(
    cfg: &TableConfig<'_>,
    uctx: &StdUpdateCtx<'_>,
    primary_index: IndexId,
    key_columns: &BTreeSet<ColumnId>,
    value_columns: &BTreeMap<ColumnId, MergeTy>,
    has_symbolic: bool,
) -> StdUpdateOut {
    let rel = cfg.rel;
    let theory = cfg.theory;
    let index_to_info = cfg.index_to_info;
    let can_subsume = cfg.can_subsume;
    let can_delete = cfg.can_delete;
    let is_analysis_source = cfg.is_analysis_source;
    let is_best_source = cfg.is_best_source;
    let commutative = cfg.commutative;
    let table_name = rel.name;
    let columns = &uctx.columns;
    let reset_num_uprooted = &uctx.reset_num_uprooted;
    let sort_new_impl = &uctx.sort_new_impl;
    let debug_invariants = &uctx.debug_invariants;
    let no_fresh_uprooted = &uctx.no_fresh_uprooted;
    let update_num_uprooted = &uctx.update_num_uprooted;
    let secondary_field_idents = uctx.secondary_field_idents;
    let secondary_catchup_fns = uctx.secondary_catchup_fns;
    let secondary_apply_diff_fns = uctx.secondary_apply_diff_fns;
    let bump_sym = |c: ColumnId, expr: TokenStream| uctx.bump_sym(cfg, c, expr);
            let emit_cp = theory.features.checkpoints;
            let emit_explain = theory.features.explanations;
            let field_ident = ident::index_field(&index_to_info[primary_index]);
            let key_ident = key_columns.iter().copied().map(ident::column).collect_vec();
            let value_ident = value_columns
                .keys()
                .copied()
                .map(ident::column)
                .collect_vec();
            let find_keys = key_columns
                .iter()
                .copied()
                .map(|c| find_col_expr(rel, theory, c))
                .collect_vec();
            let find_values = value_columns
                .keys()
                .copied()
                .map(|c| find_col_expr(rel, theory, c))
                .collect_vec();

            let sym_key_tagged: Vec<TokenStream> = key_columns
                .iter()
                .filter_map(|&c| {
                    let ty = &theory.types[rel.columns[c]];
                    if ty.kind == TypeKind::Symbolic {
                        let col = ident::column(c);
                        let sort_name = ty.name;
                        Some(quote! { runtime::explain::TaggedId::new(#sort_name, #col.inner()) })
                    } else {
                        None
                    }
                })
                .collect();
            let union_val_col = value_columns
                .iter()
                .find_map(|(&c, m)| matches!(m, MergeTy::Union).then_some(c));

            let merge_stmts: TokenStream = value_columns
                .iter()
                .map(|(&col, merge)| codegen_merge_stmt(rel, theory, col, merge, &sym_key_tagged))
                .collect();
            let val_y = value_columns
                .keys()
                .copied()
                .map(ident::column_alt)
                .collect_vec();
            let entry_pat = if can_subsume {
                quote! { (#(#val_y,)* timestamp, _subsumed,) }
            } else {
                quote! { (#(#val_y,)* timestamp,) }
            };
            let vacant_val = if can_subsume {
                quote! { (#(#value_ident,)* latest_timestamp, false,) }
            } else {
                quote! { (#(#value_ident,)* latest_timestamp,) }
            };
            let register_vacant_explain = if emit_explain && let Some(out_col) = union_val_col {
                let out_ident = ident::column(out_col);
                quote! {
                    if let Some(__ex) = &mut uf.explain {
                        __ex.register_row(
                            #table_name,
                            runtime::explain::hash_key(&__canon_key),
                            vec![#(#sym_key_tagged,)*],
                            #out_ident.inner(),
                        );
                    }
                }
            } else {
                quote! {}
            };

            let push_source_occupied = if is_analysis_source {
                quote! { self.analysis_new.push((#(#columns,)*)); }
            } else {
                quote! {}
            };
            let push_source_vacant = if is_analysis_source {
                quote! { self.analysis_new.push((#(#columns,)*)); }
            } else {
                quote! {}
            };

            let canon_comm_keys = if commutative {
                quote! {
                    let (x0, x1) = if x0 > x1 { (x1, x0) } else { (x0, x1) };
                }
            } else {
                quote! {}
            };

            let bump_vacant_all: TokenStream = rel
                .columns
                .enumerate()
                .map(|c| {
                    let id = ident::column(c);
                    bump_sym(c, quote!(#id))
                })
                .collect();
            let bump_occupied_vals: TokenStream = value_columns
                .keys()
                .copied()
                .map(|c| {
                    let y = ident::column_alt(c);
                    bump_sym(c, quote!((*#y)))
                })
                .collect();

            let mut hm_same_sort_key_cols: Vec<ColumnId> = Vec::new();
            let mut hm_best_out_col: Option<ColumnId> = None;
            if is_best_source && value_columns.len() == 1 {
                let out_col = *value_columns.keys().next().unwrap();
                let out_ty_id = rel.columns[out_col];
                if theory.types[out_ty_id].kind == TypeKind::Symbolic {
                    for &c in key_columns {
                        if rel.columns[c] == out_ty_id {
                            hm_same_sort_key_cols.push(c);
                        }
                    }
                    hm_best_out_col = Some(out_col);
                }
            }
            let hm_push_child_parents_vacant: TokenStream = if let Some(out_col) = hm_best_out_col {
                let mut raw_exprs: Vec<TokenStream> = hm_same_sort_key_cols
                    .iter()
                    .map(|&c| {
                        let cid = ident::column(c);
                        quote! { #cid.0 }
                    })
                    .collect();
                let out_id = ident::column(out_col);
                raw_exprs.push(quote! { #out_id.0 });
                raw_exprs
                    .iter()
                    .enumerate()
                    .map(|(i, cur)| {
                        let prevs = &raw_exprs[..i];
                        if prevs.is_empty() {
                            quote! { self.child_parents.push(#cur, __canon_key); }
                        } else {
                            quote! {
                                if true #(&& #cur != #prevs)* {
                                    self.child_parents.push(#cur, __canon_key);
                                }
                            }
                        }
                    })
                    .collect()
            } else {
                quote! {}
            };
            let hm_push_child_parents_occ: TokenStream = if let Some(out_col) = hm_best_out_col {
                let out_y = ident::column_alt(out_col);
                quote! { self.child_parents.push((*#out_y).0, __canon_key); }
            } else {
                quote! {}
            };
            let hm_push_child_parents_inplace: TokenStream = if let Some(out_col) = hm_best_out_col
            {
                let out_y = ident::column_alt(out_col);
                quote! { self.child_parents.push((*#out_y).0, (#(#key_ident,)*)); }
            } else {
                quote! {}
            };
            let hm_push_best_dirty_sub: TokenStream = if let Some(out_col) = hm_best_out_col
                && can_subsume
            {
                let out_y = ident::column_alt(out_col);
                quote! { self.best_dirty_roots.push(*#out_y); }
            } else {
                quote! {}
            };
            let hm_push_best_dirty_del: TokenStream = if let Some(out_col) = hm_best_out_col
                && can_delete
            {
                let out_id = ident::column(out_col);
                quote! { self.best_dirty_roots.push(#out_id); }
            } else {
                quote! {}
            };

            let serde_skip = crate::codegen::serde_skip();
            let sym_key_ufs: Vec<_> = key_columns
                .iter()
                .map(|&c| rel.columns[c])
                .unique()
                .filter_map(|ty| {
                    let type_ = &theory.types[ty];
                    (type_.kind == TypeKind::Symbolic).then(|| ident::type_uf(type_))
                })
                .collect();
            let has_sym_keys = !sym_key_ufs.is_empty();
            let val_ignore = value_columns.keys().map(|_| quote!(_)).collect_vec();

            let cp_init = if emit_cp {
                quote! { let __cp_active = !self.cp_frames.is_empty(); }
            } else {
                quote! {}
            };
            let cp_cap_entry = if emit_cp {
                quote! { let __cp_old = *entry.get(); }
            } else {
                quote! {}
            };
            let cp_rec_occ = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_map.record(__canon_key, Some(__cp_old));
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_vac = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_map.record(__canon_key, None);
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_occ_active = if emit_cp {
                quote! {
                    if __cp_active {
                        self.cp_undo_map.record(__canon_key, Some(__cp_old));
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_vac_active = if emit_cp {
                quote! {
                    if __cp_active {
                        self.cp_undo_map.record(__canon_key, None);
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_revive = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_map.record(__canon_key, Some((#(*#val_y,)* *timestamp, *subsumed,)));
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_replaced = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_replaced.push((__updated, __row));
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_all_removed = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_all.push(__row);
                    }
                }
            } else {
                quote! {}
            };
            let cp_mark_rebuilt = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_all_rebuilt = true;
                    }
                }
            } else {
                quote! {}
            };

            let (raw_key_init, occ_pat_begin, occ_push_source, occ_check_revive, revive_block) =
                if can_subsume && has_sym_keys {
                    let key_has_fresh_uproots = quote! {
                        (false #(|| uf.#sym_key_ufs.num_uprooted() > 0)*)
                    };
                    (
                        quote! {
                            let __raw_key = {
                                #canon_comm_keys
                                (#(#key_ident,)*)
                            };
                            let mut __check_revive = false;
                        },
                        quote! { (#(#val_y,)* timestamp, subsumed,) },
                        quote! { if !*subsumed { #push_source_occupied } },
                        quote! {
                            if *subsumed && __raw_key != __canon_key && #key_has_fresh_uproots {
                                __check_revive = true;
                            }
                        },
                        quote! {
                            if __check_revive {
                                let __raw_subsumed = self
                                    .#field_ident
                                    .get(&__raw_key)
                                    .is_some_and(|&(#(#val_ignore,)* _ts, s,)| s);
                                if !__raw_subsumed {
                                    if let Some((#(#val_y,)* timestamp, subsumed,)) =
                                        self.#field_ident.get_mut(&__canon_key)
                                    {
                                        #cp_rec_revive
                                        let __old_ts = *timestamp;
                                        if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                            self.dirty_since_ts = __old_ts;
                                        }
                                        *subsumed = false;
                                        *timestamp = latest_timestamp;
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                        let (#(#value_ident,)*) = (#(*#val_y,)*);
                                        self.new.push((#(#columns,)*));
                                        #push_source_occupied
                                    }
                                }
                            }
                        },
                    )
                } else {
                    (quote! {}, entry_pat.clone(), push_source_occupied.clone(), quote! {}, quote! {})
                };

            let update_begin = quote! {
                for &(#(mut #columns,)*) in insertions {
                    #raw_key_init
                    let (#(#key_ident,)*) = (#(#find_keys,)*);
                    #canon_comm_keys
                    let __canon_key = (#(#key_ident,)*);
                    match self.#field_ident.entry(__canon_key) {
                        runtime::HashMapEntry::Occupied(mut entry) => {
                            #cp_cap_entry
                            let #occ_pat_begin = entry.get_mut();
                            let changed = false;
                            #merge_stmts
                            if changed {
                                #cp_rec_occ
                                #bump_occupied_vals
                                #hm_push_child_parents_occ
                                let __old_ts = *timestamp;
                                if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                    self.dirty_since_ts = __old_ts;
                                }
                                *timestamp = latest_timestamp;
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                let (#(#value_ident,)*) = (#(*#val_y,)*);
                                self.new.push((#(#columns,)*));
                                #occ_push_source
                            }
                            #occ_check_revive
                        }
                        runtime::HashMapEntry::Vacant(entry) => {
                            let (#(#value_ident,)*) = (#(#find_values,)*);
                            #register_vacant_explain
                            #cp_rec_vac
                            entry.insert(#vacant_val);
                            #bump_vacant_all
                            #hm_push_child_parents_vacant
                            self.new.push((#(#columns,)*));
                            #push_source_vacant
                            self.dirty = true;
                        }
                    }
                    #revive_block
                }
            };

            let update = if has_symbolic {
                let is_root = rel
                    .columns
                    .iter_enumerate()
                    .filter_map(|(c, ty)| {
                        let type_ = &theory.types[ty];
                        (type_.kind == TypeKind::Symbolic).then(|| {
                            let uf = ident::type_uf(type_);
                            let col = ident::column(c);
                            quote! { uf.#uf.is_root_mut(&mut #col) }
                        })
                    })
                    .reduce(|a, b| quote! { #a & #b })
                    .unwrap_or(quote! { true });

                let (capture_orig_hash, stage_uprooted_explain, clear_staged_explain) =
                    if emit_explain && let Some(out_col) = union_val_col {
                        let out_ident = ident::column(out_col);
                        (
                            quote! {
                                let __orig_key_hash = if uf.explain.is_some() {
                                    Some(runtime::explain::hash_key(&(#(#key_ident,)*)))
                                } else {
                                    None
                                };
                            },
                            quote! {
                                if let Some(__h) = __orig_key_hash {
                                    if let Some(__ex) = &mut uf.explain {
                                        __ex.stage_uprooted(#table_name, __h, #out_ident.inner());
                                    }
                                }
                            },
                            quote! {
                                if let Some(__ex) = &mut uf.explain {
                                    __ex.clear_staged(#table_name);
                                }
                            },
                        )
                    } else {
                        (quote! {}, quote! {}, quote! {})
                    };

                if can_subsume {
                    let keys_are_root = key_columns
                        .iter()
                        .copied()
                        .filter_map(|c| {
                            let type_ = &theory.types[rel.columns[c]];
                            (type_.kind == TypeKind::Symbolic).then(|| {
                                let uf = ident::type_uf(type_);
                                let col = ident::column(c);
                                quote! { uf.#uf.is_root_mut(&mut #col) }
                            })
                        })
                        .reduce(|a, b| quote! { #a & #b })
                        .unwrap_or(quote! { true });
                    let vals_are_root_ref = value_columns
                        .keys()
                        .copied()
                        .filter_map(|c| {
                            let type_ = &theory.types[rel.columns[c]];
                            (type_.kind == TypeKind::Symbolic).then(|| {
                                let uf = ident::type_uf(type_);
                                let col = ident::column_alt(c);
                                quote! { uf.#uf.is_root_mut(#col) }
                            })
                        })
                        .reduce(|a, b| quote! { #a & #b })
                        .unwrap_or(quote! { true });

                    let cp_cap_sub_old = if emit_cp {
                        quote! { let __cp_old = (#(*#val_y,)* *__row_ts, *subsumed,); }
                    } else {
                        quote! {}
                    };
                    let cp_cap_orig_key = if emit_cp {
                        quote! { let __cp_orig_key = (#(#key_ident,)*); }
                    } else {
                        quote! {}
                    };
                    let cp_rec_sub_key = if emit_cp {
                        quote! {
                            if __cp_active {
                                self.cp_undo_map.record((#(#key_ident,)*), Some(__cp_old));
                            }
                        }
                    } else {
                        quote! {}
                    };
                    let cp_rec_sub_orig_key = if emit_cp {
                        quote! {
                            if __cp_active {
                                self.cp_undo_map.record(__cp_orig_key, Some(__cp_old));
                            }
                        }
                    } else {
                        quote! {}
                    };

                    if !has_sym_keys {
                        quote! {
                            if #no_fresh_uprooted {
                                return false;
                            }
                            #(#update_num_uprooted)*
                            let mut __any_val_uprooted = false;
                            let mut __min_dirty_ts = self.dirty_since_ts;
                            #cp_init
                            self.#field_ident.retain(|&(#(#key_ident,)*), (#(#val_y,)* __row_ts, subsumed,)| {
                                #cp_cap_sub_old
                                if !(#vals_are_root_ref) {
                                    #cp_rec_sub_key
                                    __any_val_uprooted = true;
                                    if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = *__row_ts;
                                    }
                                    #bump_occupied_vals
                                    #hm_push_child_parents_inplace
                                    if !*subsumed {
                                        let (#(#value_ident,)*) = (#(*#val_y,)*);
                                        #push_source_occupied
                                    }
                                }
                                true
                            });
                            self.dirty_since_ts = __min_dirty_ts;
                            if __any_val_uprooted {
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                            }
                            false
                        }
                    } else {
                        quote! {
                            if #no_fresh_uprooted {
                                return false;
                            }
                            #(#update_num_uprooted)*
                            let mut __any_val_uprooted = false;
                            let mut __min_dirty_ts = self.dirty_since_ts;
                            #cp_init
                            self.#field_ident.retain(|&(#(mut #key_ident,)*), (#(#val_y,)* __row_ts, subsumed,)| {
                                #cp_cap_orig_key
                                #cp_cap_sub_old
                                #capture_orig_hash
                                if #keys_are_root {
                                    if !(#vals_are_root_ref) {
                                        #cp_rec_sub_orig_key
                                        __any_val_uprooted = true;
                                        if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                            __min_dirty_ts = *__row_ts;
                                        }
                                        #bump_occupied_vals
                                        #hm_push_child_parents_inplace
                                        if !*subsumed {
                                            let (#(#value_ident,)*) = (#(*#val_y,)*);
                                            #push_source_occupied
                                        }
                                    }
                                    true
                                } else {
                                    #cp_rec_sub_orig_key
                                    let _ = #vals_are_root_ref;
                                    let (#(#value_ident,)*) = (#(*#val_y,)*);
                                    if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = *__row_ts;
                                    }
                                    #stage_uprooted_explain
                                    self.uprooted_buf.push(((#(#columns,)*), *subsumed,));
                                    false
                                }
                            });
                            self.dirty_since_ts = __min_dirty_ts;
                            if __any_val_uprooted {
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                            }
                            if !self.uprooted_buf.is_empty() {
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                let mut __buf = std::mem::take(&mut self.uprooted_buf);
                                for ((#(mut #columns,)*), was_subsumed,) in __buf.drain(..) {
                                    let (#(#key_ident,)*) = (#(#find_keys,)*);
                                    #canon_comm_keys
                                    let __canon_key = (#(#key_ident,)*);
                                    match self.#field_ident.entry(__canon_key) {
                                        runtime::HashMapEntry::Occupied(mut entry) => {
                                            #cp_cap_entry
                                            let (#(#val_y,)* timestamp, subsumed,) = entry.get_mut();
                                            let changed = false;
                                            #merge_stmts
                                            let __revived = *subsumed && !was_subsumed;
                                            if __revived {
                                                *subsumed = false;
                                            }
                                            if changed || __revived {
                                                #cp_rec_occ_active
                                                #bump_occupied_vals
                                                #hm_push_child_parents_occ
                                                let __old_ts = *timestamp;
                                                if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                                    self.dirty_since_ts = __old_ts;
                                                }
                                                *timestamp = latest_timestamp;
                                                self.dirty = true;
                                                self.all_needs_rebuild = true;
                                                if !*subsumed {
                                                    let (#(#value_ident,)*) = (#(*#val_y,)*);
                                                    self.new.push((#(#columns,)*));
                                                    #push_source_occupied
                                                }
                                            }
                                        }
                                        runtime::HashMapEntry::Vacant(entry) => {
                                            let (#(#value_ident,)*) = (#(#find_values,)*);
                                            #register_vacant_explain
                                            #cp_rec_vac_active
                                            entry.insert((#(#value_ident,)* latest_timestamp, was_subsumed,));
                                            #bump_vacant_all
                                            #hm_push_child_parents_vacant
                                            if !was_subsumed {
                                                self.new.push((#(#columns,)*));
                                                #push_source_vacant
                                            }
                                            self.dirty = true;
                                        }
                                    }
                                }
                                self.uprooted_buf = __buf;
                                #clear_staged_explain
                                true
                            } else {
                                false
                            }
                        }
                    }
                } else {
                    let cp_cap_ret = if emit_cp {
                        quote! {
                            let __cp_orig_key = (#(#key_ident,)*);
                            let __cp_old = (#(#value_ident,)* __old_ts,);
                        }
                    } else {
                        quote! {}
                    };
                    let cp_rec_ret = if emit_cp {
                        quote! {
                            if __cp_active {
                                self.cp_undo_map.record(__cp_orig_key, Some(__cp_old));
                            }
                        }
                    } else {
                        quote! {}
                    };
                    let cp_cap_scan = if emit_cp {
                        quote! { let __cp_old = (#(#value_ident,)* __old_ts,); }
                    } else {
                        quote! {}
                    };
                    let cp_rec_scan = if emit_cp {
                        quote! {
                            if __cp_active {
                                self.cp_undo_map.record(__key, Some(__cp_old));
                            }
                        }
                    } else {
                        quote! {}
                    };
                    let retain_impl = quote! {
                        #cp_init
                        self.#field_ident.retain(|&(#(mut #key_ident,)*), &mut (#(mut #value_ident,)* __old_ts,)| {
                            #cp_cap_ret
                            #capture_orig_hash
                            if #is_root {
                                true
                            } else {
                                #cp_rec_ret
                                #stage_uprooted_explain
                                if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                    self.dirty_since_ts = __old_ts;
                                }
                                insertions.push((#(#columns,)*));
                                false
                            }
                        });
                    };
                    let scan_impl = if let Some(out_col) = hm_best_out_col {
                        let out_ty_id = rel.columns[out_col];
                        let out_uf = ident::type_uf(&theory.types[out_ty_id]);
                        let other_ufs: Vec<_> = rel
                            .columns
                            .iter()
                            .unique()
                            .filter(|&&ty| ty != out_ty_id && theory.types[ty].kind == TypeKind::Symbolic)
                            .map(|&ty| ident::type_uf(&theory.types[ty]))
                            .collect();
                        quote! {
                            if (true #(&& uf.#other_ufs.num_uprooted() == 0)*)
                                && uf.#out_uf.tick_uprooted().len().saturating_mul(8) < self.#field_ident.len()
                            {
                                #cp_init
                                let __tick_len = uf.#out_uf.tick_uprooted().len();
                                for __ti in 0..__tick_len {
                                    let __raw_u = uf.#out_uf.tick_uprooted()[__ti];
                                    for __key in self.child_parents.iter(__raw_u) {
                                        if let Some(&(#(mut #value_ident,)* __old_ts,)) = self.#field_ident.get(&__key) {
                                            #cp_cap_scan
                                            let (#(mut #key_ident,)*) = __key;
                                            #capture_orig_hash
                                            if !(#is_root) {
                                                self.#field_ident.remove(&__key);
                                                #cp_rec_scan
                                                #stage_uprooted_explain
                                                if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                                    self.dirty_since_ts = __old_ts;
                                                }
                                                insertions.push((#(#columns,)*));
                                            }
                                        }
                                    }
                                }
                            } else {
                                #retain_impl
                            }
                        }
                    } else {
                        retain_impl
                    };

                    quote! {
                        if #no_fresh_uprooted {
                            return false;
                        }
                        let offset = insertions.len();
                        #(#update_num_uprooted)*
                        #scan_impl
                        if insertions.len() > offset {
                            self.dirty = true;
                            self.all_needs_rebuild = true;
                            self.update_begin(&insertions[offset..], uf, ctx, latest_timestamp);
                            #clear_staged_explain
                            true
                        } else {
                            false
                        }
                    }
                }
            } else {
                quote! { false }
            };

            let rebuild_body = if can_subsume {
                quote! {
                    for (&(#(#key_ident,)*), &(#(#value_ident,)* timestamp, subsumed,)) in self.#field_ident.iter() {
                        if !subsumed {
                            if timestamp == latest_timestamp {
                                self.new.push((#(#columns,)*));
                            }
                            self.all.push((#(#columns,)* timestamp,));
                        }
                    }
                }
            } else {
                quote! {
                    for (&(#(#key_ident,)*), &(#(#value_ident,)* timestamp,)) in self.#field_ident.iter() {
                        if timestamp == latest_timestamp {
                            self.new.push((#(#columns,)*));
                        }
                        self.all.push((#(#columns,)* timestamp,));
                    }
                }
            };

            let hm_all_check = if can_subsume {
                quote! {
                    match self.#field_ident.get(&(#(#key_ident,)*)) {
                        Some(&(#(#val_y,)* cur_ts, false,)) if cur_ts == ts => {
                            if (#(#val_y,)*) == (#(#value_ident,)*) {
                                self.all[__write] = __row;
                                __write += 1;
                            } else {
                                let (#(#value_ident,)*) = (#(#val_y,)*);
                                let __updated = (#(#columns,)* ts,);
                                self.all[__write] = __updated;
                                __write += 1;
                                if __any_live_sec {
                                    __removed.push(__row);
                                    __readded.push(__updated);
                                }
                                #cp_rec_replaced
                            }
                        }
                        _ => {
                            if __any_live_sec {
                                __removed.push(__row);
                            }
                            #cp_rec_all_removed
                        }
                    }
                }
            } else {
                quote! {
                    match self.#field_ident.get(&(#(#key_ident,)*)) {
                        Some(&(#(#val_y,)* cur_ts,)) if cur_ts == ts => {
                            if (#(#val_y,)*) == (#(#value_ident,)*) {
                                self.all[__write] = __row;
                                __write += 1;
                            } else {
                                let (#(#value_ident,)*) = (#(#val_y,)*);
                                let __updated = (#(#columns,)* ts,);
                                self.all[__write] = __updated;
                                __write += 1;
                                if __any_live_sec {
                                    __removed.push(__row);
                                    __readded.push(__updated);
                                }
                                #cp_rec_replaced
                            }
                        }
                        _ => {
                            if __any_live_sec {
                                __removed.push(__row);
                            }
                            #cp_rec_all_removed
                        }
                    }
                }
            };
            let hm_new_retain = if can_subsume {
                quote! {
                    match self.#field_ident.get(&(#(#key_ident,)*)) {
                        Some(&(#(#val_y,)* cur_ts, false,)) if cur_ts == latest_timestamp => {
                            #(*#value_ident = #val_y;)*
                            true
                        }
                        _ => false,
                    }
                }
            } else {
                quote! {
                    match self.#field_ident.get(&(#(#key_ident,)*)) {
                        Some(&(#(#val_y,)* cur_ts,)) if cur_ts == latest_timestamp => {
                            #(*#value_ident = #val_y;)*
                            true
                        }
                        _ => false,
                    }
                }
            };

            let dedup_new_by_key = if key_ident.is_empty() {
                quote! {
                    if self.new.len() > 1 {
                        self.new.truncate(1);
                    }
                }
            } else {
                quote! {
                    self.new.sort_unstable_by_key(|&(#(#columns,)*)| {
                        let _ = (#(#columns,)*);
                        (#(#key_ident,)*)
                    });
                    self.new.dedup_by_key(|&mut (#(#columns,)*)| {
                        let _ = (#(#columns,)*);
                        (#(#key_ident,)*)
                    });
                }
            };

            let update_finalize = quote! {
                if !self.dirty {
                    insertions.clear();
                    #reset_num_uprooted
                    return;
                }
                self.dirty = false;
                if self.all_needs_rebuild {
                    self.all_needs_rebuild = false;
                    let __dirty_since = self.dirty_since_ts;
                    self.dirty_since_ts = TimeStamp(0);
                    if !self.all.is_empty() && __dirty_since.0 > 0 {
                        let __old_all_len = self.all.len();
                        let mut __any_live_sec = false;
                        #(__any_live_sec |= self.#secondary_catchup_fns(__old_all_len);)*
                        let __keep_prefix = self.all.partition_point(|&(#(#columns,)* ts,)| {
                            let _ = (#(#columns,)*);
                            ts < __dirty_since
                        });
                        let mut __removed = Vec::new();
                        let mut __readded = Vec::new();
                        let mut __write = __keep_prefix;
                        for __read in __keep_prefix..__old_all_len {
                            let __row = self.all[__read];
                            let (#(#columns,)* ts,) = __row;
                            #hm_all_check
                        }
                        self.all.truncate(__write);
                        #dedup_new_by_key
                        self.new.retain_mut(|(#(#columns,)*)| {
                            let (#(#key_ident,)*) = (#(*#key_ident,)*);
                            #hm_new_retain
                        });
                        #sort_new_impl
                        self.all.extend(self.new.iter().copied().map(|(#(#columns,)*)| (#(#columns,)* latest_timestamp,)));
                        let __new_all_len = self.all.len();
                        self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#columns,)* ts,)| ts);
                        #(self.#secondary_apply_diff_fns(&__removed, &__readded, latest_timestamp, __old_all_len, __new_all_len);)*
                    } else {
                        #cp_mark_rebuilt
                        self.new.clear();
                        self.all.clear();
                        #rebuild_body
                        #sort_new_impl
                        runtime::sort_by_ts(&mut self.all);
                        self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#columns,)* ts,)| ts);
                        #(self.#secondary_field_idents.invalidate();)*
                    }
                } else {
                    self.dirty_since_ts = TimeStamp(0);
                    #sort_new_impl
                    self.all.extend(self.new.iter().copied().map(|(#(#columns,)*)| (#(#columns,)* latest_timestamp,)));
                    if !self.new.is_empty() {
                        self.last_modified = latest_timestamp;
                    }
                }
                insertions.clear();
                #debug_invariants
                #reset_num_uprooted
            };

            let key_ty = key_columns
                .iter()
                .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]))
                .collect_vec();

            let cp_rec_sub = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_map.record((#(#key_ident,)*), Some((#(*#val_y,)* __old_ts, false,)));
                    }
                }
            } else {
                quote! {}
            };
            let (s_field, s_method) = if can_subsume {
                (
                    quote! {
                        #serde_skip
                        deferred_subsumes: Vec<(#(#key_ty,)*)>,
                        #serde_skip
                        uprooted_buf: Vec<(<Self as Relation>::Row, bool,)>,
                    },
                    quote! {
                        #[allow(unused_variables)]
                        #[inline(never)]
                        pub(crate) fn apply_subsumes_raw(&mut self, subsumes: &mut Vec<(#(#key_ty,)*)>) {
                            for (#(#key_ident,)*) in subsumes.drain(..) {
                                #canon_comm_keys
                                if let Some((#(#val_y,)* __old_ts, subsumed,)) =
                                    self.#field_ident.get_mut(&(#(#key_ident,)*))
                                {
                                    if !*subsumed {
                                        let __old_ts = *__old_ts;
                                        #cp_rec_sub
                                        if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                            self.dirty_since_ts = __old_ts;
                                        }
                                        *subsumed = true;
                                        #hm_push_best_dirty_sub
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                    }
                                } else {
                                    self.deferred_subsumes.push((#(#key_ident,)*));
                                }
                            }
                        }
                        #[allow(unused_variables)]
                        #[inline(never)]
                        pub(crate) fn apply_subsumes_deferred(&mut self, uf: &mut Unification) {
                            for (#(#key_ident,)*) in self.deferred_subsumes.drain(..) {
                                let (#(#key_ident,)*) = (#(#find_keys,)*);
                                #canon_comm_keys
                                if let Some((#(#val_y,)* __old_ts, subsumed,)) =
                                    self.#field_ident.get_mut(&(#(#key_ident,)*))
                                {
                                    if !*subsumed {
                                        let __old_ts = *__old_ts;
                                        #cp_rec_sub
                                        if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                            self.dirty_since_ts = __old_ts;
                                        }
                                        *subsumed = true;
                                        #hm_push_best_dirty_sub
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                    }
                                }
                            }
                        }
                    },
                )
            } else {
                (quote!(), quote!())
            };

            let cp_rec_del = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_map.record((#(#key_ident,)*), Some(__old_entry));
                    }
                }
            } else {
                quote! {}
            };
            let (d_field, d_method) = if can_delete {
                (
                    quote! {},
                    quote! {
                        #[allow(unused_variables)]
                        #[inline(never)]
                        pub(crate) fn apply_deletes(
                            &mut self,
                            deletes: &mut Vec<(#(#key_ty,)*)>,
                            uf: &mut Unification,
                        ) -> bool {
                            let mut removed = false;
                            for (#(#key_ident,)*) in deletes.drain(..) {
                                let (#(#key_ident,)*) = (#(#find_keys,)*);
                                #canon_comm_keys
                                if let Some(__old_entry) = self.#field_ident.remove(&(#(#key_ident,)*)) {
                                    let (#(#value_ident,)* __old_ts, ..) = __old_entry;
                                    #cp_rec_del
                                    if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                        self.dirty_since_ts = __old_ts;
                                    }
                                    #hm_push_best_dirty_del
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    removed = true;
                                }
                            }
                            removed
                        }
                    },
                )
            } else {
                (quote!(), quote!())
            };

            let mut extras = if is_analysis_source {
                if can_subsume {
                    quote! {
                        #[allow(dead_code)]
                        pub(crate) fn iter_live_rows(&self) -> impl Iterator<Item = <Self as Relation>::Row> + '_ {
                            self.#field_ident.iter().filter_map(|(&(#(#key_ident,)*), &(#(#value_ident,)* _timestamp, subsumed,))| {
                                (!subsumed).then_some((#(#columns,)*))
                            })
                        }
                    }
                } else {
                    quote! {
                        #[allow(dead_code)]
                        pub(crate) fn iter_live_rows(&self) -> impl Iterator<Item = <Self as Relation>::Row> + '_ {
                            self.#field_ident.iter().map(|(&(#(#key_ident,)*), &(#(#value_ident,)* _timestamp,))| {
                                (#(#columns,)*)
                            })
                        }
                    }
                }
            } else {
                quote!()
            };

            if let Some(out_col) = hm_best_out_col {
                let out_type = &theory.types[rel.columns[out_col]];
                let out_ty = ident::type_ty(out_type);
                let out_uf = ident::type_uf(out_type);
                let sort_enode_ty = ident::sort_enode_ty(out_type);
                let rel_enode_ty = ident::rel_enode_ty(rel);
                let key_touches_child = if hm_same_sort_key_cols.is_empty() {
                    quote! { false }
                } else {
                    let checks: Vec<TokenStream> = hm_same_sort_key_cols
                        .iter()
                        .map(|&c| {
                            let id = ident::column(c);
                            quote! { #id.0 == child_raw }
                        })
                        .collect();
                    quote! { (false #(|| #checks)*) }
                };
                let live_pat = if can_subsume {
                    quote! { (value, _ts, false,) }
                } else {
                    quote! { (value, _ts,) }
                };
                let is_key_live_body = if can_subsume {
                    quote! { self.#field_ident.get(key).is_some_and(|&(_, _ts, subsumed,)| !subsumed) }
                } else {
                    quote! { self.#field_ident.contains_key(key) }
                };
                extras.extend(quote! {
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn is_key_live(&self, key: &(#(#key_ty,)*)) -> bool {
                        #is_key_live_body
                    }
                    #[allow(dead_code)]
                    pub(crate) fn for_each_live_enode_of_root(
                        &self,
                        root: #out_ty,
                        uf: &Unification,
                        mut f: impl FnMut(#out_ty, #sort_enode_ty),
                    ) {
                        for __key in self.child_parents.iter(root.0) {
                            if let Some(&#live_pat) = self.#field_ident.get(&__key) {
                                if uf.#out_uf.find_imm(value) == root {
                                    let (#(#key_ident,)*) = __key;
                                    f(value, #sort_enode_ty::#rel_enode_ty(#(#key_ident,)*));
                                }
                            }
                        }
                    }
                    #[allow(dead_code, unused_variables)]
                    pub(crate) fn for_each_parent_root_of(
                        &self,
                        child_raw: u32,
                        uf: &Unification,
                        mut f: impl FnMut(#out_ty),
                    ) {
                        for __key in self.child_parents.iter(child_raw) {
                            let (#(#key_ident,)*) = __key;
                            if #key_touches_child {
                                if let Some(&#live_pat) = self.#field_ident.get(&__key) {
                                    f(uf.#out_uf.find_imm(value));
                                }
                            }
                        }
                    }
                });
            }

    StdUpdateOut {
        update_begin,
        update,
        update_finalize,
        subsume_field: s_field,
        subsume_method: s_method,
        delete_field: d_field,
        delete_method: d_method,
        relation_extras: extras,
    }
}
