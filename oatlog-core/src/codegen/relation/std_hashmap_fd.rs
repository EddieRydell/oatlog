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
    let secondary_deferred_flags = uctx.secondary_deferred_flags;
    let bump_sym = |c: ColumnId, expr: TokenStream| uctx.bump_sym(cfg, c, expr);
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
            let register_vacant_explain = if let Some(out_col) = union_val_col {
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

            let update_begin = if can_subsume && has_sym_keys {
                let key_has_fresh_uproots = quote! {
                    (false #(|| uf.#sym_key_ufs.num_uprooted() > 0)*)
                };
                quote! {
                    for &(#(mut #columns,)*) in insertions {
                        let __raw_key = {
                            #canon_comm_keys
                            (#(#key_ident,)*)
                        };
                        let (#(#key_ident,)*) = (#(#find_keys,)*);
                        #canon_comm_keys
                        let __canon_key = (#(#key_ident,)*);
                        let mut __check_revive = false;
                        match self.#field_ident.entry(__canon_key) {
                            runtime::HashMapEntry::Occupied(mut entry) => {
                                let (#(#val_y,)* timestamp, subsumed,) = entry.get_mut();
                                let changed = false;
                                #merge_stmts
                                if changed {
                                    #bump_occupied_vals
                                    #hm_push_child_parents_occ
                                    *timestamp = latest_timestamp;
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    if !*subsumed {
                                        #push_source_occupied
                                    }
                                }
                                if *subsumed && __raw_key != __canon_key && #key_has_fresh_uproots {
                                    __check_revive = true;
                                }
                            }
                            runtime::HashMapEntry::Vacant(entry) => {
                                let (#(#value_ident,)*) = (#(#find_values,)*);
                                #register_vacant_explain
                                entry.insert((#(#value_ident,)* latest_timestamp, false,));
                                #bump_vacant_all
                                #hm_push_child_parents_vacant
                                if !self.all_needs_rebuild {
                                    self.new.push((#(#columns,)*));
                                }
                                #push_source_vacant
                                self.dirty = true;
                            }
                        }
                        if __check_revive {
                            let __raw_subsumed = self
                                .#field_ident
                                .get(&__raw_key)
                                .is_some_and(|&(#(#val_ignore,)* _ts, s,)| s);
                            if !__raw_subsumed {
                                if let Some((#(#val_y,)* timestamp, subsumed,)) =
                                    self.#field_ident.get_mut(&__canon_key)
                                {
                                    *subsumed = false;
                                    *timestamp = latest_timestamp;
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    let (#(#value_ident,)*) = (#(*#val_y,)*);
                                    #push_source_occupied
                                }
                            }
                        }
                    }
                }
            } else {
                quote! {
                    for &(#(mut #columns,)*) in insertions {
                        let (#(#key_ident,)*) = (#(#find_keys,)*);
                        #canon_comm_keys
                        let __canon_key = (#(#key_ident,)*);
                        match self.#field_ident.entry(__canon_key) {
                            runtime::HashMapEntry::Occupied(mut entry) => {
                                let #entry_pat = entry.get_mut();
                                let changed = false;
                                #merge_stmts
                                if changed {
                                    #bump_occupied_vals
                                    #hm_push_child_parents_occ
                                    *timestamp = latest_timestamp;
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    #push_source_occupied
                                }
                            }
                            runtime::HashMapEntry::Vacant(entry) => {
                                let (#(#value_ident,)*) = (#(#find_values,)*);
                                #register_vacant_explain
                                entry.insert(#vacant_val);
                                #bump_vacant_all
                                #hm_push_child_parents_vacant
                                if !self.all_needs_rebuild {
                                    self.new.push((#(#columns,)*));
                                }
                                #push_source_vacant
                                self.dirty = true;
                            }
                        }
                    }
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
                    if let Some(out_col) = union_val_col {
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

                    if !has_sym_keys {
                        quote! {
                            if #no_fresh_uprooted {
                                return false;
                            }
                            #(#update_num_uprooted)*
                            let mut __any_val_uprooted = false;
                            self.#field_ident.retain(|&(#(#key_ident,)*), (#(#val_y,)* _timestamp, subsumed,)| {
                                if !(#vals_are_root_ref) {
                                    __any_val_uprooted = true;
                                    #bump_occupied_vals
                                    #hm_push_child_parents_inplace
                                    if !*subsumed {
                                        let (#(#value_ident,)*) = (#(*#val_y,)*);
                                        #push_source_occupied
                                    }
                                }
                                true
                            });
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
                            self.#field_ident.retain(|&(#(mut #key_ident,)*), (#(#val_y,)* _timestamp, subsumed,)| {
                                #capture_orig_hash
                                if #keys_are_root {
                                    if !(#vals_are_root_ref) {
                                        __any_val_uprooted = true;
                                        #bump_occupied_vals
                                        #hm_push_child_parents_inplace
                                        if !*subsumed {
                                            let (#(#value_ident,)*) = (#(*#val_y,)*);
                                            #push_source_occupied
                                        }
                                    }
                                    true
                                } else {
                                    let _ = #vals_are_root_ref;
                                    let (#(#value_ident,)*) = (#(*#val_y,)*);
                                    #stage_uprooted_explain
                                    self.uprooted_buf.push(((#(#columns,)*), *subsumed,));
                                    false
                                }
                            });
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
                                            let (#(#val_y,)* timestamp, subsumed,) = entry.get_mut();
                                            let changed = false;
                                            #merge_stmts
                                            let __revived = *subsumed && !was_subsumed;
                                            if __revived {
                                                *subsumed = false;
                                            }
                                            if changed || __revived {
                                                #bump_occupied_vals
                                                #hm_push_child_parents_occ
                                                *timestamp = latest_timestamp;
                                                self.dirty = true;
                                                self.all_needs_rebuild = true;
                                                if !*subsumed {
                                                    let (#(#value_ident,)*) = (#(*#val_y,)*);
                                                    #push_source_occupied
                                                }
                                            }
                                        }
                                        runtime::HashMapEntry::Vacant(entry) => {
                                            let (#(#value_ident,)*) = (#(#find_values,)*);
                                            #register_vacant_explain
                                            entry.insert((#(#value_ident,)* latest_timestamp, was_subsumed,));
                                            #bump_vacant_all
                                            #hm_push_child_parents_vacant
                                            if !was_subsumed {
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
                    let retain_impl = quote! {
                        self.#field_ident.retain(|&(#(mut #key_ident,)*), &mut (#(mut #value_ident,)* _timestamp,)| {
                            #capture_orig_hash
                            if #is_root {
                                true
                            } else {
                                #stage_uprooted_explain
                                insertions.push((#(#columns,)*));
                                false
                            }
                        });
                    };

                    quote! {
                        if #no_fresh_uprooted {
                            return false;
                        }
                        let offset = insertions.len();
                        #(#update_num_uprooted)*
                        #retain_impl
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

            let update_finalize = quote! {
                if !self.dirty {
                    insertions.clear();
                    #reset_num_uprooted
                    return;
                }
                self.dirty = false;
                if self.all_needs_rebuild {
                    self.all_needs_rebuild = false;
                    self.new.clear();
                    self.all.clear();
                    #rebuild_body
                    #sort_new_impl
                    self.all.sort_unstable_by_key(|&(#(#columns,)* ts,)| ts.0);
                    self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#columns,)* ts,)| ts);
                    #(self.#secondary_deferred_flags = usize::MAX;)*
                } else {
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
                        fn apply_subsumes_raw(&mut self, subsumes: &mut Vec<(#(#key_ty,)*)>) {
                            if !subsumes.is_empty() {
                                self.cp_touch();
                            }
                            for (#(#key_ident,)*) in subsumes.drain(..) {
                                #canon_comm_keys
                                if let Some((#(#val_y,)* _timestamp, subsumed,)) =
                                    self.#field_ident.get_mut(&(#(#key_ident,)*))
                                {
                                    if !*subsumed {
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
                        fn apply_subsumes_deferred(&mut self, uf: &mut Unification) {
                            for (#(#key_ident,)*) in self.deferred_subsumes.drain(..) {
                                let (#(#key_ident,)*) = (#(#find_keys,)*);
                                #canon_comm_keys
                                if let Some((#(#val_y,)* _timestamp, subsumed,)) =
                                    self.#field_ident.get_mut(&(#(#key_ident,)*))
                                {
                                    if !*subsumed {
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

            let (d_field, d_method) = if can_delete {
                (
                    quote! {},
                    quote! {
                        #[allow(unused_variables)]
                        #[inline(never)]
                        fn apply_deletes(
                            &mut self,
                            deletes: &mut Vec<(#(#key_ty,)*)>,
                            uf: &mut Unification,
                        ) -> bool {
                            if !deletes.is_empty() {
                                self.cp_touch();
                            }
                            let mut removed = false;
                            for (#(#key_ident,)*) in deletes.drain(..) {
                                let (#(#key_ident,)*) = (#(#find_keys,)*);
                                #canon_comm_keys
                                if let Some((#(#value_ident,)* ..)) = self.#field_ident.remove(&(#(#key_ident,)*)) {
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
                if can_subsume {
                    extras.extend(quote! {
                        #[allow(dead_code)]
                        #[inline]
                        pub(crate) fn is_key_live(&self, key: &(#(#key_ty,)*)) -> bool {
                            self.#field_ident
                                .get(key)
                                .is_some_and(|&(_, _ts, subsumed,)| !subsumed)
                        }
                        #[allow(dead_code)]
                        pub(crate) fn for_each_live_enode_of_root(
                            &self,
                            root: #out_ty,
                            uf: &Unification,
                            mut f: impl FnMut(#out_ty, #sort_enode_ty),
                        ) {
                            for __key in self.child_parents.iter(root.0) {
                                if let Some(&(value, _ts, false,)) = self.#field_ident.get(&__key) {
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
                                    if let Some(&(value, _ts, false,)) = self.#field_ident.get(&__key) {
                                        f(uf.#out_uf.find_imm(value));
                                    }
                                }
                            }
                        }
                    });
                } else {
                    extras.extend(quote! {
                        #[allow(dead_code)]
                        #[inline]
                        pub(crate) fn is_key_live(&self, key: &(#(#key_ty,)*)) -> bool {
                            self.#field_ident.contains_key(key)
                        }
                        #[allow(dead_code)]
                        pub(crate) fn for_each_live_enode_of_root(
                            &self,
                            root: #out_ty,
                            uf: &Unification,
                            mut f: impl FnMut(#out_ty, #sort_enode_ty),
                        ) {
                            for __key in self.child_parents.iter(root.0) {
                                if let Some(&(value, _ts,)) = self.#field_ident.get(&__key) {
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
                                    if let Some(&(value, _ts,)) = self.#field_ident.get(&__key) {
                                        f(uf.#out_uf.find_imm(value));
                                    }
                                }
                            }
                        }
                    });
                }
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
