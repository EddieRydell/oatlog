use crate::{
    codegen::{
        MultiUnzipVec as _, ident, query,
        relation::{
            TableConfig, codegen_relation_trait_impl,
            secondary::codegen_normalize_keys_fn,
            slotted_common::SlottedShared,
        },
    },
    frontend::primitive::PrimReturnKind,
    ids::{ColumnId, IndexId},
    lir::{IndexInfo, MergeTy, RelationKind, TypeKind},
};
use itertools::Itertools as _;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use std::collections::{BTreeMap, BTreeSet};

#[allow(unused_variables)]
pub(crate) fn codegen(
    cfg: &TableConfig<'_>,
    primary_index: IndexId,
    key_columns: &BTreeSet<ColumnId>,
    value_columns: &BTreeMap<ColumnId, MergeTy>,
) -> (TokenStream, TokenStream) {
    let TableConfig { rel, theory, index_to_info, can_subsume, can_delete, extractable, is_analysis_source, is_aggregate_target, is_best_source, commutative, bound_slots, rel_ty, cost, ctx_ty, col_ty, all_cols, .. } = cfg;
    let (can_subsume, can_delete, extractable, is_analysis_source, is_aggregate_target, is_best_source, commutative, cost) = (*can_subsume, *can_delete, *extractable, *is_analysis_source, *is_aggregate_target, *is_best_source, *commutative, *cost);
    let emit_cp = theory.features.checkpoints;
    let sh = SlottedShared::new(cfg);
    let SlottedShared { serde_attr, serde_skip, serde_map, rel_enode_ty, secondary_fields, secondary_field_idents, secondary_deferred_fns, secondary_catchup_fns, secondary_apply_diff_fns, secondary_query_methods, secondary_deferred_methods, uf_num_uprooted_at_latest_retain, max_sym_fields, max_sym_u32, no_fresh_uprooted, update_num_uprooted, reset_num_uprooted, aux, agg_src_reset, agg_src_mark } = &sh;
    let crate::codegen::relation::CommonAuxFields { analysis_target_field, clear_analysis_target, clone_analysis_target, analysis_source_field, clear_analysis_source, clone_analysis_source, aggregate_source_field, clear_aggregate_source, clone_aggregate_source, aggregate_source_method, set_agg_changed } = aux;
    let bump_sym = |c: ColumnId, expr: TokenStream| SlottedShared::bump_sym(cfg, c, expr);            let field_ident = ident::index_field(&index_to_info[primary_index]);
            let key_ident = key_columns.iter().copied().map(ident::column).collect_vec();
            let key_ty = key_columns
                .iter()
                .map(|&c| ident::type_ty(&theory.types[rel.columns[c]]))
                .collect_vec();
            let value_ident = value_columns
                .keys()
                .copied()
                .map(ident::column)
                .collect_vec();
            let val_y = value_columns
                .keys()
                .copied()
                .map(ident::column_alt)
                .collect_vec();
            let val_ty = value_columns
                .keys()
                .map(|&c| ident::type_ty(&theory.types[rel.columns[c]]))
                .collect_vec();
            let val_ignore = value_columns.keys().map(|_| quote!(_)).collect_vec();

            let normalize_fn =
                codegen_normalize_keys_fn(rel, theory, key_columns, bound_slots, commutative);

            let fd_info = &index_to_info[primary_index];
            let iter_all_ident = ident::index(ident::Q::IterAll, fd_info);
            let iter_old_ident = ident::index(ident::Q::IterOld, fd_info);
            let entry_ident = ident::index(ident::Q::Entry, fd_info);
            let check_ident = ident::index_check(key_columns);
            let check_old_ident = ident::index_check_old(key_columns);
            let relation_insert = ident::delta_insert_row(rel);

            // Merge & project logic for each value column (slotted Union, regular Symbolic Union, Panic, Lattice).
            let merge_stmts: TokenStream = value_columns
                .iter()
                .map(|(&col, merge)| {
                    let vx = ident::column(col);
                    let vy = ident::column_alt(col);
                    let ty = &theory.types[rel.columns[col]];
                    match (merge, &ty.kind) {
                        (MergeTy::Union, TypeKind::Slotted) => {
                            let uf = ident::type_uf(ty);
                            quote! {
                                let __old_stored = *#vy;
                                let __existing_outer = runtime::Applied::new(
                                    __old_stored.id,
                                    uf.slots.compose(__old_stored.map, __shape_map),
                                );
                                let __merged_outer = uf.#uf.union_applied(&mut uf.slots, __existing_outer, #vx);
                                let __new_stored = uf.#uf.project_into_shape(&mut uf.slots, __merged_outer, __shape_map);
                                *#vy = __new_stored;
                                #vx = __new_stored;
                                let changed = changed | (__old_stored != __new_stored);
                            }
                        }
                        (MergeTy::Union, TypeKind::Symbolic) => {
                            let uf = ident::type_uf(ty);
                            quote! {
                                let old_val = *#vy;
                                let changed = changed | (old_val != uf.#uf.union_mut(&mut #vx, #vy));
                            }
                        }
                        (MergeTy::Panic, TypeKind::Slotted) => {
                            let uf = ident::type_uf(ty);
                            quote! {
                                let __existing_outer = runtime::Applied::new(
                                    (*#vy).id,
                                    uf.slots.compose((*#vy).map, __shape_map),
                                );
                                if !uf.#uf.are_equal_applied(&mut uf.slots, __existing_outer, #vx) {
                                    panic!("panic merge");
                                }
                            }
                        }
                        (MergeTy::Panic, TypeKind::Symbolic) => {
                            let uf = ident::type_uf(ty);
                            quote! {
                                if *#vy != uf.#uf.find(#vx) {
                                    panic!("panic merge");
                                }
                            }
                        }
                        (MergeTy::Panic, TypeKind::Primitive { .. }) => quote! {
                            if *#vy != #vx {
                                panic!("panic merge");
                            }
                        },
                        (MergeTy::Lattice { call }, _) => {
                            let prim_rel = theory.relations[*call].as_ref().unwrap();
                            let RelationKind::Primitive {
                                takes_uf,
                                ctx_kind,
                                return_kind,
                                ..
                            } = prim_rel.kind
                            else {
                                panic!("lattice function is not primitive?")
                            };
                            let fn_ident = format_ident!("{}", prim_rel.name);
                            let uf_arg = takes_uf.then(|| quote!(uf));
                            let inputs = [quote!(*#vy), quote!(#vx)];
                            let call_expr =
                                query::prim_call_expr(&fn_ident, uf_arg, ctx_kind, &inputs);
                            let bind_new = match return_kind {
                                PrimReturnKind::Iter => {
                                    quote! { let (new_val,) = #call_expr.next().unwrap(); }
                                }
                                PrimReturnKind::OptionVal => {
                                    quote! { let new_val = #call_expr.unwrap(); }
                                }
                                PrimReturnKind::DirectVal => {
                                    quote! { let new_val = #call_expr; }
                                }
                                PrimReturnKind::TupleVal => {
                                    quote! { let (new_val,) = #call_expr; }
                                }
                                PrimReturnKind::BoolPred => {
                                    panic!("predicate primitive cannot be used as lattice merge")
                                }
                            };
                            let project_in = if ty.is_slotted() {
                                let uf = ident::type_uf(ty);
                                quote! { #vx = uf.#uf.project_into_shape(&mut uf.slots, #vx, __shape_map); }
                            } else {
                                quote! {}
                            };
                            quote! {
                                #project_in
                                let old_val = *#vy;
                                #bind_new
                                *#vy = new_val;
                                #vx = new_val;
                                let changed = changed | (old_val != new_val);
                            }
                        }
                        (MergeTy::Union, TypeKind::Primitive { .. }) => {
                            panic!("cannot union primitive column")
                        }
                    }
                })
                .collect();

            let project_vacant_vals: Vec<TokenStream> = value_columns
                .keys()
                .copied()
                .map(|c| {
                    let id = ident::column(c);
                    let ty = &theory.types[rel.columns[c]];
                    match ty.kind {
                        TypeKind::Slotted => {
                            let uf = ident::type_uf(ty);
                            quote! { let #id = uf.#uf.project_into_shape(&mut uf.slots, #id, __shape_map); }
                        }
                        TypeKind::Symbolic => {
                            let uf = ident::type_uf(ty);
                            quote! { let #id = uf.#uf.find(#id); }
                        }
                        TypeKind::Primitive { .. } => quote! {},
                    }
                })
                .collect();

            let lift_val_exprs: Vec<TokenStream> = value_columns
                .keys()
                .copied()
                .map(|c| {
                    let id = ident::column(c);
                    let ty = &theory.types[rel.columns[c]];
                    match ty.kind {
                        TypeKind::Slotted => {
                            let uf = ident::type_uf(ty);
                            quote! {
                                {
                                    let __lifted_map = uf.slots.compose(#id.map, __shape_map);
                                    uf.#uf.find_applied(
                                        &mut uf.slots,
                                        runtime::Applied::new(#id.id, __lifted_map),
                                    )
                                }
                            }
                        }
                        TypeKind::Symbolic => {
                            let uf = ident::type_uf(ty);
                            quote! { uf.#uf.find(#id) }
                        }
                        TypeKind::Primitive { .. } => quote! { #id },
                    }
                })
                .collect();

            let columns = all_cols.clone();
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

            let mut same_sort_key_cols: Vec<(ColumnId, bool)> = Vec::new();
            let mut parent_index_out_col: Option<(ColumnId, bool)> = None;
            let mut parent_index_out_raw_ty: Option<TokenStream> = None;
            if (is_analysis_source || is_best_source) && value_columns.len() == 1 {
                let out_col = *value_columns.keys().next().unwrap();
                let out_ty_id = rel.columns[out_col];
                if theory.types[out_ty_id].is_eclass() {
                    let out_is_slotted = theory.types[out_ty_id].is_slotted();
                    for &c in key_columns {
                        if rel.columns[c] == out_ty_id {
                            same_sort_key_cols.push((c, out_is_slotted));
                        }
                    }
                    parent_index_out_col = Some((out_col, out_is_slotted));
                    parent_index_out_raw_ty = Some(ident::type_raw_ty(&theory.types[out_ty_id]));
                }
            }
            let has_child_parents = parent_index_out_col.is_some();
            let child_parents_field = if has_child_parents {
                quote! { child_parents: runtime::IndexedSortedList<u32, (#(#key_ty,)*)>, }
            } else {
                quote! {}
            };
            let clear_child_parents = if has_child_parents {
                quote! { self.child_parents.clear(); }
            } else {
                quote! {}
            };
            let clone_child_parents = if has_child_parents {
                quote! { child_parents: self.child_parents.clone(), }
            } else {
                quote! {}
            };
            let push_child_parents: TokenStream =
                if let Some((out_col, out_is_slotted)) = parent_index_out_col {
                    let mut raw_exprs: Vec<TokenStream> = same_sort_key_cols
                        .iter()
                        .map(|&(c, is_slotted)| {
                            let cid = ident::column(c);
                            if is_slotted {
                                quote! { #cid.id.0 }
                            } else {
                                quote! { #cid.0 }
                            }
                        })
                        .collect();
                    let out_id = ident::column(out_col);
                    raw_exprs.push(if out_is_slotted {
                        quote! { #out_id.id.0 }
                    } else {
                        quote! { #out_id.0 }
                    });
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
            let push_out_parent_occupied: TokenStream =
                if let Some((out_col, out_is_slotted)) = parent_index_out_col {
                    let out_id = ident::column(out_col);
                    let out_raw = if out_is_slotted {
                        quote! { #out_id.id.0 }
                    } else {
                        quote! { #out_id.0 }
                    };
                    quote! { self.child_parents.push(#out_raw, __canon_key); }
                } else {
                    quote! {}
                };
            let record_val_uproot_parent: TokenStream =
                if let Some((out_col, out_is_slotted)) = parent_index_out_col {
                    let out_id = ident::column(out_col);
                    let out_raw = if out_is_slotted {
                        quote! { #out_id.id.0 }
                    } else {
                        quote! { #out_id.0 }
                    };
                    quote! { __val_uproot_parents.push((#out_raw, (#(#key_ident,)*))); }
                } else {
                    quote! {}
                };
            let flush_val_uproot_parents: TokenStream = if has_child_parents {
                quote! {
                    for (__pid, __pkey) in __val_uproot_parents {
                        self.child_parents.push(__pid, __pkey);
                    }
                }
            } else {
                quote! {}
            };
            let init_val_uproot_parents: TokenStream = if has_child_parents {
                quote! { let mut __val_uproot_parents: Vec<(u32, (#(#key_ty,)*))> = Vec::new(); }
            } else {
                quote! {}
            };
            let compact_child_parents = if has_child_parents {
                let rebuild_cp = if can_subsume {
                    quote! {
                        for (&__canon_key, &(#(#value_ident,)* _ts, _sub,)) in self.#field_ident.iter() {
                            let (#(#key_ident,)*) = __canon_key;
                            #push_child_parents
                        }
                    }
                } else {
                    quote! {
                        for (&__canon_key, &(#(#value_ident,)* _ts,)) in self.#field_ident.iter() {
                            let (#(#key_ident,)*) = __canon_key;
                            #push_child_parents
                        }
                    }
                };
                let cp_guard = if emit_cp {
                    quote! { self.cp_frames.is_empty() && }
                } else {
                    quote! {}
                };
                quote! {
                    if #cp_guard self.child_parents.entries_len() > self.#field_ident.len().saturating_mul(4).max(256)
                    {
                        self.child_parents.clear();
                        #rebuild_cp
                    }
                }
            } else {
                quote! {}
            };

            let hm_entry_ty = if can_subsume {
                quote! { (#(#val_ty,)* TimeStamp, bool,) }
            } else {
                quote! { (#(#val_ty,)* TimeStamp,) }
            };
            let (cp_child_parents_chk, cp_child_parents_commit, cp_child_parents_rb) =
                if has_child_parents && emit_cp {
                    (
                        quote! { self.child_parents.checkpoint(); },
                        quote! { self.child_parents.commit_checkpoint(); },
                        quote! { self.child_parents.rollback(); },
                    )
                } else {
                    (quote! {}, quote! {}, quote! {})
                };
            let subsume_extra_fields = can_subsume.then(|| {
                quote! {
                    #serde_skip
                    deferred_subsumes: Vec<(#(#key_ty,)*)>,
                    #serde_skip
                    uprooted_buf: Vec<(<Self as Relation>::Row, bool,)>,
                }
            });
            let cp_fields = if emit_cp {
                quote! {
                    #serde_skip
                    cp_frames: Vec<runtime::HashMapFdCheckpointFrame<(#(#max_sym_u32,)*)>>,
                    #serde_skip
                    cp_undo_map: runtime::MapUndoLog<(#(#key_ty,)*), #hm_entry_ty>,
                    #serde_skip
                    cp_undo_all: Vec<(#(#col_ty,)* TimeStamp,)>,
                    #serde_skip
                    cp_undo_replaced: Vec<((#(#col_ty,)* TimeStamp,), (#(#col_ty,)* TimeStamp,))>,
                    #serde_skip
                    cp_all_rebuilt: bool,
                }
            } else {
                quote! {}
            };
            let primary_fields = quote! {
                #serde_map
                #field_ident: runtime::HashMap<(#(#key_ty,)*), #hm_entry_ty>,
                #child_parents_field
                #subsume_extra_fields
                #cp_fields
            };
            let clear_subsume_only = can_subsume.then(|| {
                quote! {
                    self.deferred_subsumes.clear();
                    self.uprooted_buf.clear();
                }
            });
            let cp_clear = if emit_cp {
                quote! {
                    self.cp_frames.clear();
                    self.cp_undo_map.clear();
                    self.cp_undo_all.clear();
                    self.cp_undo_replaced.clear();
                    self.cp_all_rebuilt = false;
                }
            } else {
                quote! {}
            };
            let clear_subsume = quote! {
                #clear_subsume_only
                #cp_clear
            };
            let clone_subsume_only = can_subsume.then(|| {
                quote! {
                    deferred_subsumes: self.deferred_subsumes.clone(),
                    uprooted_buf: self.uprooted_buf.clone(),
                }
            });
            let cp_clone = if emit_cp {
                quote! {
                    cp_frames: Vec::new(),
                    cp_undo_map: runtime::MapUndoLog::default(),
                    cp_undo_all: Vec::new(),
                    cp_undo_replaced: Vec::new(),
                    cp_all_rebuilt: false,
                }
            } else {
                quote! {}
            };
            let clone_subsume = quote! {
                #clone_subsume_only
                #cp_clone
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
            let cp_rec_revive = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_map.record(__canon_key, Some(*__entry_ref));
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

            let key_has_fresh_uproots = {
                let ufs: Vec<_> = key_columns
                    .iter()
                    .map(|&c| rel.columns[c])
                    .unique()
                    .filter_map(|ty| {
                        let type_ = &theory.types[ty];
                        type_.is_eclass().then(|| ident::type_uf(type_))
                    })
                    .collect();
                quote! { (false #(|| uf.#ufs.num_uprooted() > 0)*) }
            };

            let (
                revive_init,
                occ_pat_begin,
                occ_push_new,
                occ_check_revive,
                vacant_entry,
                revive_block,
            ) = if can_subsume {
                (
                    quote! { let mut __check_revive = false; },
                    quote! { (#(#val_y,)* timestamp, subsumed,) },
                    quote! {
                        if !*subsumed {
                            self.new.push((#(#columns,)*));
                            #push_source_occupied
                        }
                    },
                    quote! {
                        if *subsumed && __raw_key != __canon_key && #key_has_fresh_uproots {
                            __check_revive = true;
                        }
                    },
                    quote! { (#(#value_ident,)* latest_timestamp, false,) },
                    quote! {
                        if __check_revive {
                            let __raw_subsumed = self
                                .#field_ident
                                .get(&__raw_key)
                                .is_some_and(|&(#(#val_ignore,)* _ts, s,)| s);
                            if !__raw_subsumed {
                                if let Some(__entry_ref) = self.#field_ident.get_mut(&__canon_key) {
                                    #cp_rec_revive
                                    let (#(#val_y,)* timestamp, subsumed,) = __entry_ref;
                                    let __old_ts = *timestamp;
                                    if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                        self.dirty_since_ts = __old_ts;
                                    }
                                    *subsumed = false;
                                    *timestamp = latest_timestamp;
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    let (#(#value_ident,)*) = (#(*#val_y,)*);
                                    #push_out_parent_occupied
                                    self.new.push((#(#columns,)*));
                                    #push_source_occupied
                                }
                            }
                        }
                    },
                )
            } else {
                (
                    quote! {},
                    quote! { (#(#val_y,)* timestamp,) },
                    quote! {
                        self.new.push((#(#columns,)*));
                        #push_source_occupied
                    },
                    quote! {},
                    quote! { (#(#value_ident,)* latest_timestamp,) },
                    quote! {},
                )
            };

            let update_begin_impl = quote! {
                for &(#(mut #columns,)*) in insertions {
                    let __raw_key = (#(#key_ident,)*);
                    let (_num_pub, __shape_map, __canon_key) = Self::normalize_keys(__raw_key, uf);
                    let (#(#key_ident,)*) = __canon_key;
                    #revive_init
                    match self.#field_ident.entry(__canon_key) {
                        runtime::HashMapEntry::Occupied(mut entry) => {
                            #cp_cap_entry
                            let #occ_pat_begin = entry.get_mut();
                            let changed = false;
                            #merge_stmts
                            if changed {
                                #cp_rec_occ
                                #bump_occupied_vals
                                let __old_ts = *timestamp;
                                if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                    self.dirty_since_ts = __old_ts;
                                }
                                *timestamp = latest_timestamp;
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                let (#(#value_ident,)*) = (#(*#val_y,)*);
                                #push_out_parent_occupied
                                #occ_push_new
                            }
                            #occ_check_revive
                        }
                        runtime::HashMapEntry::Vacant(entry) => {
                            #(#project_vacant_vals)*
                            entry.insert(#vacant_entry);
                            #cp_rec_vac
                            #push_child_parents
                            #bump_vacant_all
                            self.new.push((#(#columns,)*));
                            #push_source_vacant
                            self.dirty = true;
                        }
                    }
                    #revive_block
                }
            };

            let keys_are_canon = key_columns
                .iter()
                .copied()
                .filter_map(|c| {
                    let ty = &theory.types[rel.columns[c]];
                    let id = ident::column(c);
                    match ty.kind {
                        TypeKind::Slotted => {
                            let uf = ident::type_uf(ty);
                            Some(quote! { uf.#uf.is_canonical_applied(&uf.slots, #id) })
                        }
                        TypeKind::Symbolic => {
                            let uf = ident::type_uf(ty);
                            Some(quote! { uf.#uf.is_root(#id) })
                        }
                        TypeKind::Primitive { .. } => None,
                    }
                })
                .reduce(|a, b| quote! { #a && #b })
                .unwrap_or(quote! { true });

            let vals_canon_check = value_columns
                .keys()
                .copied()
                .filter_map(|c| {
                    let ty = &theory.types[rel.columns[c]];
                    let id = ident::column_alt(c);
                    match ty.kind {
                        TypeKind::Slotted => {
                            let uf = ident::type_uf(ty);
                            Some(quote! {
                                {
                                    let __cur = *#id;
                                    if uf.#uf.is_canonical_applied(&uf.slots, __cur) {
                                        true
                                    } else {
                                        *#id = uf.#uf.find_applied(&mut uf.slots, __cur);
                                        false
                                    }
                                }
                            })
                        }
                        TypeKind::Symbolic => {
                            let uf = ident::type_uf(ty);
                            Some(quote! { uf.#uf.is_root_mut(#id) })
                        }
                        TypeKind::Primitive { .. } => None,
                    }
                })
                .reduce(|a, b| quote! { #a & #b })
                .unwrap_or(quote! { true });

            let (
                uproot_entry_pat,
                uproot_removed_pat,
                uproot_push_source,
                uproot_record_removed,
                uproot_record_retained,
            ) = if can_subsume {
                (
                    quote! { (#(#val_y,)* __row_ts, subsumed,) },
                    quote! { (#(#value_ident,)* __row_ts, subsumed,) },
                    quote! { if !*subsumed { #push_source_occupied } },
                    quote! { self.uprooted_buf.push(((#(#columns,)*), subsumed,)); },
                    quote! { self.uprooted_buf.push(((#(#columns,)*), *subsumed,)); },
                )
            } else {
                (
                    quote! { (#(#val_y,)* __row_ts,) },
                    quote! { (#(#value_ident,)* __row_ts,) },
                    push_source_occupied.clone(),
                    quote! { insertions.push((#(#columns,)*)); },
                    quote! { insertions.push((#(#columns,)*)); },
                )
            };

            let cp_slow_init = if emit_cp {
                quote! {
                    let __cp_active = !self.cp_frames.is_empty();
                    let __cp_undo_map = &mut self.cp_undo_map;
                }
            } else {
                quote! {}
            };
            let cp_cap_entry_ref = if emit_cp {
                quote! { let __cp_old = *__entry_ref; }
            } else {
                quote! {}
            };
            let cp_slow_rec = if emit_cp {
                quote! {
                    if __cp_active {
                        __cp_undo_map.record((#(#key_ident,)*), Some(__cp_old));
                    }
                }
            } else {
                quote! {}
            };
            let cp_fast_rec_old = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_map.record(__key, Some(__cp_old));
                    }
                }
            } else {
                quote! {}
            };
            let cp_fast_rec_rm = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_map.record(__key, Some(__removed_val));
                    }
                }
            } else {
                quote! {}
            };

            let slow_uproot_scan = quote! {
                #cp_slow_init
                self.#field_ident.retain(|&(#(#key_ident,)*), __entry_ref| {
                    #cp_cap_entry_ref
                    let #uproot_entry_pat = __entry_ref;
                    if #keys_are_canon {
                        if !(#vals_canon_check) {
                            #cp_slow_rec
                            __any_val_uprooted = true;
                            if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                __min_dirty_ts = *__row_ts;
                            }
                            let (#(#value_ident,)*) = (#(*#val_y,)*);
                            #record_val_uproot_parent
                            #uproot_push_source
                        }
                        true
                    } else {
                        #cp_slow_rec
                        if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                            __min_dirty_ts = *__row_ts;
                        }
                        let (#(#value_ident,)*) = (#(*#val_y,)*);
                        #uproot_record_retained
                        false
                    }
                });
            };

            let fast_uproot_scan = if let Some((out_col, true)) = parent_index_out_col {
                let out_ty_id = rel.columns[out_col];
                let out_uf = ident::type_uf(&theory.types[out_ty_id]);
                let other_ufs: Vec<_> = rel
                    .columns
                    .iter()
                    .unique()
                    .filter(|&&ty| ty != out_ty_id && theory.types[ty].is_eclass())
                    .map(|&ty| ident::type_uf(&theory.types[ty]))
                    .collect();
                quote! {
                    if (true #(&& uf.#other_ufs.num_uprooted() == 0)*)
                        && uf.#out_uf.tick_uprooted().len().saturating_mul(8) < self.#field_ident.len()
                    {
                        let __tick_len = uf.#out_uf.tick_uprooted().len();
                        for __ti in 0..__tick_len {
                            let __raw_u = uf.#out_uf.tick_uprooted()[__ti];
                            for __key in self.child_parents.iter(__raw_u) {
                                let (#(#key_ident,)*) = __key;
                                if #keys_are_canon {
                                    if let Some(__entry_ref) = self.#field_ident.get_mut(&__key) {
                                        #cp_cap_entry_ref
                                        let #uproot_entry_pat = __entry_ref;
                                        if !(#vals_canon_check) {
                                            #cp_fast_rec_old
                                            __any_val_uprooted = true;
                                            if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                                __min_dirty_ts = *__row_ts;
                                            }
                                            let (#(#value_ident,)*) = (#(*#val_y,)*);
                                            #record_val_uproot_parent
                                            #uproot_push_source
                                        }
                                    }
                                } else if let Some(__removed_val) = self.#field_ident.remove(&__key) {
                                    #cp_fast_rec_rm
                                    let #uproot_removed_pat = __removed_val;
                                    if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = __row_ts;
                                    }
                                    #uproot_record_removed
                                }
                            }
                        }
                    } else {
                        #slow_uproot_scan
                    }
                }
            } else {
                slow_uproot_scan
            };

            let update_impl = if can_subsume {
                quote! {
                    if #no_fresh_uprooted {
                        return false;
                    }
                    #(#update_num_uprooted)*
                    let mut __any_val_uprooted = false;
                    let mut __min_dirty_ts = self.dirty_since_ts;
                    #init_val_uproot_parents
                    #fast_uproot_scan
                    self.dirty_since_ts = __min_dirty_ts;
                    #flush_val_uproot_parents
                    if __any_val_uprooted {
                        self.dirty = true;
                        self.all_needs_rebuild = true;
                    }
                    if !self.uprooted_buf.is_empty() {
                        self.dirty = true;
                        self.all_needs_rebuild = true;
                        let mut __buf = std::mem::take(&mut self.uprooted_buf);
                        for ((#(mut #columns,)*), was_subsumed,) in __buf.drain(..) {
                            let (_num_pub, __shape_map, __canon_key) = Self::normalize_keys((#(#key_ident,)*), uf);
                            let (#(#key_ident,)*) = __canon_key;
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
                                        #cp_rec_occ
                                        #bump_occupied_vals
                                        let __old_ts = *timestamp;
                                        if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                            self.dirty_since_ts = __old_ts;
                                        }
                                        *timestamp = latest_timestamp;
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                        let (#(#value_ident,)*) = (#(*#val_y,)*);
                                        #push_out_parent_occupied
                                        if !*subsumed {
                                            self.new.push((#(#columns,)*));
                                            #push_source_occupied
                                        }
                                    }
                                }
                                runtime::HashMapEntry::Vacant(entry) => {
                                    #(#project_vacant_vals)*
                                    entry.insert((#(#value_ident,)* latest_timestamp, was_subsumed,));
                                    #cp_rec_vac
                                    #push_child_parents
                                    #bump_vacant_all
                                    if !was_subsumed {
                                        self.new.push((#(#columns,)*));
                                        #push_source_vacant
                                    }
                                    self.dirty = true;
                                }
                            }
                        }
                        self.uprooted_buf = __buf;
                        true
                    } else {
                        false
                    }
                }
            } else {
                quote! {
                    if #no_fresh_uprooted {
                        return false;
                    }
                    let offset = insertions.len();
                    #(#update_num_uprooted)*
                    let mut __any_val_uprooted = false;
                    let mut __min_dirty_ts = self.dirty_since_ts;
                    #init_val_uproot_parents
                    #fast_uproot_scan
                    self.dirty_since_ts = __min_dirty_ts;
                    #flush_val_uproot_parents
                    if __any_val_uprooted {
                        self.dirty = true;
                        self.all_needs_rebuild = true;
                    }
                    if insertions.len() > offset {
                        self.dirty = true;
                        self.all_needs_rebuild = true;
                        self.update_begin(&insertions[offset..], uf, ctx, latest_timestamp);
                        true
                    } else {
                        false
                    }
                }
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

            let (
                best_dirty_field,
                clear_best_dirty,
                clone_best_dirty,
                push_best_dirty_subsume,
                push_best_dirty_delete,
            ) = if is_best_source && (can_subsume || can_delete) && value_columns.len() == 1 {
                let out_col = *value_columns.keys().next().unwrap();
                let out_type = &theory.types[rel.columns[out_col]];
                if out_type.is_eclass() {
                    let out_raw_ty = ident::type_raw_ty(out_type);
                    let out_ident = ident::column(out_col);
                    let out_val_y = ident::column_alt(out_col);
                    let push_sub = if out_type.is_slotted() {
                        quote! { self.best_dirty_roots.push((*#out_val_y).id); }
                    } else {
                        quote! { self.best_dirty_roots.push(*#out_val_y); }
                    };
                    let push_del = if out_type.is_slotted() {
                        quote! { self.best_dirty_roots.push(#out_ident.id); }
                    } else {
                        quote! { self.best_dirty_roots.push(#out_ident); }
                    };
                    (
                        quote! {
                            #serde_skip
                            pub(crate) best_dirty_roots: Vec<#out_raw_ty>,
                        },
                        quote! { self.best_dirty_roots.clear(); },
                        quote! { best_dirty_roots: self.best_dirty_roots.clone(), },
                        push_sub,
                        push_del,
                    )
                } else {
                    (quote! {}, quote! {}, quote! {}, quote! {}, quote! {})
                }
            } else {
                (quote! {}, quote! {}, quote! {}, quote! {}, quote! {})
            };

            let subsume_methods = if can_subsume {
                let subsume_val_pat = if is_best_source && value_columns.len() == 1 {
                    quote! { #(#val_y,)* }
                } else {
                    quote! { #(#val_ignore,)* }
                };
                let cp_rec_sub_raw = if emit_cp {
                    quote! {
                        if !self.cp_frames.is_empty() {
                            self.cp_undo_map.record(key, Some(__cp_old));
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_rec_sub_def = if emit_cp {
                    quote! {
                        if !self.cp_frames.is_empty() {
                            self.cp_undo_map.record(__canon_key, Some(__cp_old));
                        }
                    }
                } else {
                    quote! {}
                };
                quote! {
                    #[allow(unused_variables)]
                    #[inline(never)]
                    pub(crate) fn apply_subsumes_raw(&mut self, subsumes: &mut Vec<(#(#key_ty,)*)>) {
                        for key in subsumes.drain(..) {
                            if let Some(__entry_ref) = self.#field_ident.get_mut(&key) {
                                #cp_cap_entry_ref
                                let (#subsume_val_pat __row_ts, subsumed,) = __entry_ref;
                                if !*subsumed {
                                    #cp_rec_sub_raw
                                    if self.dirty_since_ts.0 == 0 || __row_ts.0 < self.dirty_since_ts.0 {
                                        self.dirty_since_ts = *__row_ts;
                                    }
                                    *subsumed = true;
                                    #push_best_dirty_subsume
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                }
                            } else {
                                self.deferred_subsumes.push(key);
                            }
                        }
                    }
                    #[allow(unused_variables)]
                    #[inline(never)]
                    pub(crate) fn apply_subsumes_deferred(&mut self, uf: &mut Unification) {
                        for key in self.deferred_subsumes.drain(..) {
                            let (_num_pub, _shape_map, __canon_key) = Self::normalize_keys(key, uf);
                            if let Some(__entry_ref) = self.#field_ident.get_mut(&__canon_key) {
                                #cp_cap_entry_ref
                                let (#subsume_val_pat __row_ts, subsumed,) = __entry_ref;
                                if !*subsumed {
                                    #cp_rec_sub_def
                                    if self.dirty_since_ts.0 == 0 || __row_ts.0 < self.dirty_since_ts.0 {
                                        self.dirty_since_ts = *__row_ts;
                                    }
                                    *subsumed = true;
                                    #push_best_dirty_subsume
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                }
                            }
                        }
                    }
                }
            } else {
                quote! {}
            };

            let delete_method = if can_delete {
                let del_val_pat = if is_best_source && value_columns.len() == 1 {
                    quote! { #(#value_ident,)* }
                } else {
                    quote! { #(#val_ignore,)* }
                };
                let old_ts_pat = if can_subsume {
                    quote! { (#del_val_pat __old_ts, _sub,) }
                } else {
                    quote! { (#del_val_pat __old_ts,) }
                };
                let cp_rec_del = if emit_cp {
                    quote! {
                        if !self.cp_frames.is_empty() {
                            self.cp_undo_map.record(__canon_key, Some(__removed_val));
                        }
                    }
                } else {
                    quote! {}
                };
                quote! {
                    #[allow(unused_variables)]
                    #[inline(never)]
                    pub(crate) fn apply_deletes(&mut self, deletes: &mut Vec<(#(#key_ty,)*)>, uf: &mut Unification) -> bool {
                        let mut removed = false;
                        for key in deletes.drain(..) {
                            let (_num_pub, _shape_map, __canon_key) = Self::normalize_keys(key, uf);
                            if let Some(__removed_val) = self.#field_ident.remove(&__canon_key) {
                                #cp_rec_del
                                let #old_ts_pat = __removed_val;
                                if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                    self.dirty_since_ts = __old_ts;
                                }
                                #push_best_dirty_delete
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                removed = true;
                            }
                        }
                        removed
                    }
                }
            } else {
                quote! {}
            };

            let iter_touching_method = if let Some(out_raw_ty) = &parent_index_out_raw_ty {
                if can_subsume {
                    quote! {
                        #[allow(dead_code)]
                        pub(crate) fn iter_live_rows_touching<'a>(
                            &'a self,
                            keys: &'a [#out_raw_ty],
                        ) -> impl Iterator<Item = <Self as Relation>::Row> + 'a {
                            keys.iter().flat_map(move |&k| {
                                self.child_parents.iter(k.0).filter_map(move |__key| {
                                    let (#(#key_ident,)*) = __key;
                                    let &(#(#value_ident,)* _ts, sub,) = self.#field_ident.get(&__key)?;
                                    (!sub).then_some((#(#columns,)*))
                                })
                            })
                        }
                    }
                } else {
                    quote! {
                        #[allow(dead_code)]
                        pub(crate) fn iter_live_rows_touching<'a>(
                            &'a self,
                            keys: &'a [#out_raw_ty],
                        ) -> impl Iterator<Item = <Self as Relation>::Row> + 'a {
                            keys.iter().flat_map(move |&k| {
                                self.child_parents.iter(k.0).filter_map(move |__key| {
                                    let (#(#key_ident,)*) = __key;
                                    let &(#(#value_ident,)* _ts,) = self.#field_ident.get(&__key)?;
                                    Some((#(#columns,)*))
                                })
                            })
                        }
                    }
                }
            } else {
                quote! {}
            };

            let best_source_extras = if is_best_source && value_columns.len() == 1 {
                let out_col = *value_columns.keys().next().unwrap();
                let out_type = &theory.types[rel.columns[out_col]];
                if out_type.is_eclass() {
                    let out_ty = ident::type_ty(out_type);
                    let out_raw_ty = ident::type_raw_ty(out_type);
                    let out_uf = ident::type_uf(out_type);
                    let sort_enode_ty = ident::sort_enode_ty(out_type);
                    let find_val_root = if out_type.is_slotted() {
                        quote! { uf.#out_uf.find_root_imm(value.id) }
                    } else {
                        quote! { uf.#out_uf.find_imm(value) }
                    };
                    let key_touches_child = if same_sort_key_cols.is_empty() {
                        quote! { false }
                    } else {
                        let checks: Vec<TokenStream> = same_sort_key_cols
                            .iter()
                            .map(|&(c, is_slotted)| {
                                let id = ident::column(c);
                                if is_slotted {
                                    quote! { #id.id.0 == child_raw }
                                } else {
                                    quote! { #id.0 == child_raw }
                                }
                            })
                            .collect();
                        quote! { (false #(|| #checks)*) }
                    };
                    let parent_root_body_sub = if same_sort_key_cols.is_empty() {
                        quote! {}
                    } else {
                        quote! {
                            if self.#field_ident.is_empty() {
                                return;
                            }
                            for __key in self.child_parents.iter(child_raw) {
                                let (#(#key_ident,)*) = __key;
                                if #key_touches_child {
                                    if let Some(&(value, _ts, false,)) = self.#field_ident.get(&__key) {
                                        f(#find_val_root);
                                    }
                                }
                            }
                        }
                    };
                    let parent_root_body_plain = if same_sort_key_cols.is_empty() {
                        quote! {}
                    } else {
                        quote! {
                            if self.#field_ident.is_empty() {
                                return;
                            }
                            for __key in self.child_parents.iter(child_raw) {
                                let (#(#key_ident,)*) = __key;
                                if #key_touches_child {
                                    if let Some(&(value, _ts,)) = self.#field_ident.get(&__key) {
                                        f(#find_val_root);
                                    }
                                }
                            }
                        }
                    };
                    let (is_key_live_body, live_val_pat, parent_root_body) = if can_subsume {
                        (
                            quote! { self.#field_ident.get(key).is_some_and(|&(_, _ts, subsumed,)| !subsumed) },
                            quote! { (value, _ts, false,) },
                            parent_root_body_sub,
                        )
                    } else {
                        (
                            quote! { self.#field_ident.contains_key(key) },
                            quote! { (value, _ts,) },
                            parent_root_body_plain,
                        )
                    };
                    quote! {
                        #[allow(dead_code)]
                        #[inline]
                        pub(crate) fn is_key_live(&self, key: &(#(#key_ty,)*)) -> bool {
                            #is_key_live_body
                        }
                        #[allow(dead_code)]
                        pub(crate) fn for_each_live_enode_of_root(
                            &self,
                            root: #out_raw_ty,
                            uf: &Unification,
                            mut f: impl FnMut(#out_ty, #sort_enode_ty),
                        ) {
                            if self.#field_ident.is_empty() {
                                return;
                            }
                            let child_raw = root.0;
                            for __key in self.child_parents.iter(child_raw) {
                                let (#(#key_ident,)*) = __key;
                                if #key_touches_child {
                                    continue;
                                }
                                if let Some(&#live_val_pat) = self.#field_ident.get(&__key) {
                                    if #find_val_root == root {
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
                            mut f: impl FnMut(#out_raw_ty),
                        ) {
                            #parent_root_body
                        }
                    }
                } else {
                    quote! {}
                }
            } else {
                quote! {}
            };

            let analysis_source_extras = if is_analysis_source {
                if can_subsume {
                    quote! {
                        #[allow(dead_code)]
                        pub(crate) fn iter_live_rows(&self) -> impl Iterator<Item = <Self as Relation>::Row> + '_ {
                            self.#field_ident.iter().filter_map(|(&(#(#key_ident,)*), &(#(#value_ident,)* _ts, sub,))| {
                                (!sub).then_some((#(#columns,)*))
                            })
                        }
                        #iter_touching_method
                    }
                } else {
                    quote! {
                        #[allow(dead_code)]
                        pub(crate) fn iter_live_rows(&self) -> impl Iterator<Item = <Self as Relation>::Row> + '_ {
                            self.#field_ident.iter().map(|(&(#(#key_ident,)*), &(#(#value_ident,)* _ts,))| {
                                (#(#columns,)*)
                            })
                        }
                        #iter_touching_method
                    }
                }
            } else {
                quote! {}
            };

            let (extract_impl, for_each_enode_method) = if extractable && value_columns.len() == 1 {
                let out_col = *value_columns.keys().next().unwrap();
                let out_type = &theory.types[rel.columns[out_col]];
                if out_type.is_eclass() {
                    let out_ty = ident::type_ty(out_type);
                    let sort_enode_ty = ident::sort_enode_ty(out_type);
                    let (entry_pat, skip_subsumed) = if can_subsume {
                        (quote! { (value, _timestamp, subsumed,) }, quote! { if subsumed { continue; } })
                    } else {
                        (quote! { (value, _timestamp,) }, quote! {})
                    };
                    (
                        quote! {
                            fn serialize(&self, out: &mut Vec<(Self::Enode, Self::Eclass)>) {
                                for (&(#(#key_ident,)*), &#entry_pat) in self.#field_ident.iter() {
                                    #skip_subsumed
                                    out.push((Enode::#rel_enode_ty(#(#key_ident.into(),)*), value.into()));
                                }
                            }
                        },
                        quote! {
                            #[allow(dead_code)]
                            pub fn for_each_enode(&self, mut f: impl FnMut(#out_ty, #sort_enode_ty)) {
                                for (&(#(#key_ident,)*), &#entry_pat) in self.#field_ident.iter() {
                                    #skip_subsumed
                                    f(value, #sort_enode_ty::#rel_enode_ty(#(#key_ident,)*));
                                }
                            }
                            #[allow(dead_code)]
                            pub fn for_each_enode_since(
                                &self,
                                since: TimeStamp,
                                latest_timestamp: TimeStamp,
                                mut f: impl FnMut(#out_ty, #sort_enode_ty),
                            ) {
                                for (#(#columns,)*) in self.iter_since(since, latest_timestamp) {
                                    f(#(#value_ident,)* #sort_enode_ty::#rel_enode_ty(#(#key_ident,)*));
                                }
                            }
                        },
                    )
                } else {
                    (quote!(), quote!())
                }
            } else {
                (quote!(), quote!())
            };

            let raw_hit_pat = if can_subsume {
                quote! { (#(#value_ident,)* _ts, _sub,) }
            } else {
                quote! { (#(#value_ident,)* _ts,) }
            };
            let live_hit_check = if can_subsume {
                quote! {
                    self.#field_ident.get(&__canon_key).copied()
                        .filter(|&(#(#val_ignore,)* _ts, sub,)| !sub)
                        .map(|(#(#value_ident,)* _ts, _sub,)| (#(#lift_val_exprs,)*))
                }
            } else {
                quote! {
                    self.#field_ident.get(&__canon_key).copied()
                        .map(|(#(#value_ident,)* _ts,)| (#(#lift_val_exprs,)*))
                }
            };
            let old_hit_check = if can_subsume {
                quote! {
                    self.#field_ident.get(&__canon_key).copied()
                        .filter(|&(#(#val_ignore,)* ts, sub,)| !sub && ts <= since)
                        .map(|(#(#value_ident,)* _ts, _sub,)| (#(#lift_val_exprs,)*))
                }
            } else {
                quote! {
                    self.#field_ident.get(&__canon_key).copied()
                        .filter(|&(#(#val_ignore,)* ts,)| ts <= since)
                        .map(|(#(#value_ident,)* _ts,)| (#(#lift_val_exprs,)*))
                }
            };

            let has_panic_merge = value_columns.values().any(|m| matches!(m, MergeTy::Panic));
            let entry_make_vals: Option<Vec<(TokenStream, TokenStream)>> = if has_panic_merge {
                None
            } else {
                value_columns
                    .iter()
                    .map(|(&c, m)| {
                        let ty = &theory.types[rel.columns[c]];
                        let uf = ident::type_uf(ty);
                        let id = ident::column(c);
                        let ret_id = format_ident!("__ret_{}", c.0);
                        match (m, &ty.kind) {
                            (MergeTy::Union, TypeKind::Slotted) => Some((
                                quote! {
                                    let __fresh = uf.#uf.add_eclass(&mut uf.slots, __num_pub);
                                    let #id = runtime::Applied::new(__fresh, uf.slots.identity(__num_pub));
                                    let #ret_id = runtime::Applied::new(__fresh, __shape_map);
                                },
                                quote! { #ret_id },
                            )),
                            (MergeTy::Union, TypeKind::Symbolic) => Some((
                                quote! {
                                    let #id = uf.#uf.add_eclass();
                                    let #ret_id = #id;
                                },
                                quote! { #ret_id },
                            )),
                            _ => None,
                        }
                    })
                    .collect()
            };

            let entry_impl = if has_panic_merge {
                quote! {
                    #[allow(dead_code, clippy::panic)]
                    pub(crate) fn #entry_ident(&self, key: (#(#key_ty,)*), _delta: &mut Delta, uf: &mut Unification) -> (#(#val_ty,)*) {
                        let (_num_pub, __shape_map, __canon_key) = Self::normalize_keys(key, uf);
                        if let Some(#raw_hit_pat) = self.#field_ident.get(&__canon_key).copied() {
                            return (#(#lift_val_exprs,)*);
                        }
                        panic!("entry on value not present in database for a panic-merge implicit rule")
                    }
                }
            } else if let Some(pairs) = entry_make_vals {
                let (makes, rets): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
                quote! {
                    #[allow(dead_code)]
                    pub(crate) fn #entry_ident(&self, key: (#(#key_ty,)*), delta: &mut Delta, uf: &mut Unification) -> (#(#val_ty,)*) {
                        let (__num_pub, __shape_map, __canon_key) = Self::normalize_keys(key, uf);
                        if !self.#field_ident.is_empty() {
                            if let Some(#raw_hit_pat) = self.#field_ident.get(&__canon_key).copied() {
                                return (#(#lift_val_exprs,)*);
                            }
                        }
                        let (#(#key_ident,)*) = __canon_key;
                        #(#makes)*
                        delta.#relation_insert((#(#columns,)*));
                        (#(#rets,)*)
                    }
                }
            } else {
                quote! {}
            };

            let IndexInfo::Fd {
                generate_check_value_subsets,
                ..
            } = fd_info
            else {
                unreachable!()
            };

            let check_fns = generate_check_value_subsets.iter().map(|check_value_subset| {
                let full_cols: BTreeSet<ColumnId> =
                    Iterator::chain(key_columns.iter(), check_value_subset)
                        .copied()
                        .collect();
                let (arg, arg_types) = full_cols
                    .iter()
                    .copied()
                    .map(|c| (ident::column(c), ident::type_ty(&theory.types[rel.columns[c]])))
                    .collect_vecs();
                let val_alt = value_columns
                    .keys()
                    .copied()
                    .map(ident::column_alt)
                    .collect_vec();
                let cmp_checks: Vec<TokenStream> = check_value_subset
                    .iter()
                    .copied()
                    .map(|c| {
                        let v_exp = ident::column(c);
                        let v_got = ident::column_alt(c);
                        let ty = &theory.types[rel.columns[c]];
                        match ty.kind {
                            TypeKind::Slotted => {
                                let uf = ident::type_uf(ty);
                                quote! { uf.#uf.are_equal_applied(&mut uf.slots, #v_exp, #v_got) }
                            }
                            TypeKind::Symbolic => {
                                let uf = ident::type_uf(ty);
                                quote! { uf.#uf.find(#v_exp) == uf.#uf.find(#v_got) }
                            }
                            TypeKind::Primitive { .. } => quote! { #v_exp == #v_got },
                        }
                    })
                    .collect();
                let check_extra_ident = ident::index_check(&full_cols);
                let check_extra_old_ident = ident::index_check_old(&full_cols);
                quote! {
                    #[allow(dead_code)]
                    pub(crate) fn #check_extra_ident(&self, (#(#arg,)*): (#(#arg_types,)*), uf: &mut Unification) -> bool {
                        self.#iter_all_ident((#(#key_ident,)*), uf)
                            .next()
                            .is_some_and(|(#(#val_alt,)*)| true #(&& #cmp_checks)*)
                    }
                    #[allow(dead_code)]
                    pub(crate) fn #check_extra_old_ident(&self, (#(#arg,)*): (#(#arg_types,)*), since: TimeStamp, uf: &mut Unification) -> bool {
                        self.#iter_old_ident((#(#key_ident,)*), since, uf)
                            .next()
                            .is_some_and(|(#(#val_alt,)*)| true #(&& #cmp_checks)*)
                    }
                }
            });

            let agg_target_method = if is_aggregate_target {
                let old_pat = if can_subsume {
                    quote! { (#(#val_y,)* old_ts, _sub,) }
                } else {
                    quote! { (#(#val_y,)* old_ts,) }
                };
                let old_entry = if can_subsume {
                    quote! { (#(#value_ident,)* old_ts, false,) }
                } else {
                    quote! { (#(#value_ident,)* old_ts,) }
                };
                let new_entry = if can_subsume {
                    quote! { (#(#value_ident,)* latest_timestamp, false,) }
                } else {
                    quote! { (#(#value_ident,)* latest_timestamp,) }
                };
                let rebuild_pat = if can_subsume {
                    quote! { (#(#value_ident,)* ts, _sub,) }
                } else {
                    quote! { (#(#value_ident,)* ts,) }
                };
                let cp_rec_old_map = if emit_cp {
                    quote! {
                        if !self.cp_frames.is_empty() {
                            for (&k, &v) in &old_map {
                                self.cp_undo_map.record(k, Some(v));
                            }
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_rec_key_none = if emit_cp {
                    quote! {
                        if !self.cp_frames.is_empty() {
                            self.cp_undo_map.record(key, None);
                        }
                    }
                } else {
                    quote! {}
                };
                quote! {
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        let mut old_map = std::mem::take(&mut self.#field_ident);
                        #cp_rec_old_map
                        self.new.clear();
                        let mut __changed = false;
                        for (#(#columns,)*) in rows {
                            #bump_vacant_all
                            let key = (#(#key_ident,)*);
                            if let Some(#old_pat) = old_map.remove(&key)
                                && (#(#val_y,)*) == (#(#value_ident,)*)
                            {
                                self.#field_ident.insert(key, #old_entry);
                            } else {
                                #cp_rec_key_none
                                __changed = true;
                                self.#field_ident.insert(key, #new_entry);
                                self.new.push((#(#columns,)*));
                            }
                        }
                        if !old_map.is_empty() {
                            __changed = true;
                        }
                        if __changed {
                            #cp_mark_rebuilt
                            self.all.clear();
                            for (&(#(#key_ident,)*), &#rebuild_pat) in self.#field_ident.iter() {
                                self.all.push((#(#columns,)* ts,));
                            }
                            self.new.sort_unstable();
                            runtime::sort_by_ts(&mut self.all);
                            self.last_modified = latest_timestamp;
                            #(self.#secondary_field_idents.invalidate();)*
                        }
                        #set_agg_changed
                        __changed
                    }
                }
            } else {
                quote! {}
            };

            let dedup_new_by_key = if key_columns.is_empty() {
                quote! {
                    if self.new.len() > 1 {
                        self.new.truncate(1);
                    }
                }
            } else {
                quote! {
                    self.new.sort_unstable_by_key(|&(#(#all_cols,)*)| (#(#key_ident,)*));
                    self.new.dedup_by_key(|&mut (#(#all_cols,)*)| (#(#key_ident,)*));
                }
            };

            let (hashmap_all_check, hashmap_new_retain_body) = if can_subsume {
                (
                    quote! {
                        match self.#field_ident.get(&(#(#key_ident,)*)) {
                            Some(&(#(#val_y,)* __cur_ts, false,)) if __cur_ts == ts => {
                                if (#(#val_y,)*) == (#(#value_ident,)*) {
                                    Some(None)
                                } else {
                                    let (#(#value_ident,)*) = (#(#val_y,)*);
                                    Some(Some((#(#all_cols,)* ts,)))
                                }
                            }
                            _ => None,
                        }
                    },
                    quote! {
                        if let Some(&(#(#val_y,)* __cur_ts, false,)) = self.#field_ident.get(&(#(*#key_ident,)*))
                            && __cur_ts == latest_timestamp
                        {
                            #(*#value_ident = #val_y;)*
                            true
                        } else {
                            false
                        }
                    },
                )
            } else {
                (
                    quote! {
                        match self.#field_ident.get(&(#(#key_ident,)*)) {
                            Some(&(#(#val_y,)* __cur_ts,)) if __cur_ts == ts => {
                                if (#(#val_y,)*) == (#(#value_ident,)*) {
                                    Some(None)
                                } else {
                                    let (#(#value_ident,)*) = (#(#val_y,)*);
                                    Some(Some((#(#all_cols,)* ts,)))
                                }
                            }
                            _ => None,
                        }
                    },
                    quote! {
                        if let Some(&(#(#val_y,)* __cur_ts,)) = self.#field_ident.get(&(#(*#key_ident,)*))
                            && __cur_ts == latest_timestamp
                        {
                            #(*#value_ident = #val_y;)*
                            true
                        } else {
                            false
                        }
                    },
                )
            };

            let primary_def = quote! {
                #[allow(unreachable_pub, unnameable_types)]
                #[derive(Debug, Default)]
                #serde_attr
                pub struct #rel_ty {
                    new: Vec<<Self as Relation>::Row>,
                    all: Vec<(#(#col_ty,)* TimeStamp,)>,
                    last_modified: TimeStamp,
                    #primary_fields
                    #(#secondary_fields)*
                    #analysis_target_field
                    #analysis_source_field
                    #best_dirty_field
                    #aggregate_source_field
                    #(#uf_num_uprooted_at_latest_retain: usize,)*
                    #(#max_sym_fields: u32,)*
                    dirty: bool,
                    all_needs_rebuild: bool,
                    #serde_skip
                    dirty_since_ts: TimeStamp,
                }
                #[allow(unreachable_pub)]
                impl #rel_ty {
                    #normalize_fn
                    #analysis_source_extras
                    #best_source_extras
                    #aggregate_source_method
                    #for_each_enode_method
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn get_raw(&self, key: (#(#key_ty,)*), uf: &mut Unification) -> Option<(#(#val_ty,)*)> {
                        let (_num_pub, __shape_map, __canon_key) = Self::normalize_keys(key, uf);
                        self.#field_ident.get(&__canon_key).copied()
                            .map(|#raw_hit_pat| (#(#lift_val_exprs,)*))
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn #iter_all_ident(&self, key: (#(#key_ty,)*), uf: &mut Unification) -> impl Iterator<Item = (#(#val_ty,)*)> + use<> {
                        let (_num_pub, __shape_map, __canon_key) = Self::normalize_keys(key, uf);
                        #live_hit_check.into_iter()
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn #iter_old_ident(&self, key: (#(#key_ty,)*), since: TimeStamp, uf: &mut Unification) -> impl Iterator<Item = (#(#val_ty,)*)> + use<> {
                        let (_num_pub, __shape_map, __canon_key) = Self::normalize_keys(key, uf);
                        #old_hit_check.into_iter()
                    }
                    #entry_impl
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn #check_ident(&self, key: (#(#key_ty,)*), uf: &mut Unification) -> bool {
                        self.#iter_all_ident(key, uf).next().is_some()
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn #check_old_ident(&self, key: (#(#key_ty,)*), since: TimeStamp, uf: &mut Unification) -> bool {
                        self.#iter_old_ident(key, since, uf).next().is_some()
                    }
                    #(#check_fns)*
                    #(#secondary_query_methods)*
                }
            };
            let cp_methods = if emit_cp {
                quote! {
                    #[allow(dead_code, unused_variables)]
                    #[inline(never)]
                    pub(crate) fn checkpoint(&mut self, cp_ts: TimeStamp) {
                        #cp_child_parents_chk
                        self.cp_frames.push(runtime::HashMapFdCheckpointFrame {
                            cp_ts,
                            saved_all_len: self.all.len(),
                            saved_last_mod: self.last_modified,
                            undo_map_pos: self.cp_undo_map.len(),
                            undo_all_pos: self.cp_undo_all.len(),
                            undo_rep_pos: self.cp_undo_replaced.len(),
                            prev_all_rebuilt: self.cp_all_rebuilt,
                            max_sym: (#(self.#max_sym_fields,)*),
                        });
                    }
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub(crate) fn commit_checkpoint(&mut self) {
                        #cp_child_parents_commit
                        self.cp_frames.pop();
                        if self.cp_frames.is_empty() {
                            self.cp_undo_map.clear();
                            self.cp_undo_all.clear();
                            self.cp_undo_replaced.clear();
                            self.cp_all_rebuilt = false;
                        }
                    }
                    #[allow(dead_code, unused_variables)]
                    #[cold]
                    #[inline(never)]
                    pub(crate) fn rollback(&mut self, _uf: &Unification) {
                        let Some(runtime::HashMapFdCheckpointFrame {
                            cp_ts,
                            saved_all_len,
                            saved_last_mod,
                            undo_map_pos,
                            undo_all_pos,
                            undo_rep_pos,
                            prev_all_rebuilt,
                            max_sym: (#(#max_sym_fields,)*),
                        }) = self.cp_frames.pop()
                        else {
                            return;
                        };
                        let touched = self.cp_undo_map.len() > undo_map_pos
                            || self.cp_undo_all.len() > undo_all_pos
                            || self.cp_undo_replaced.len() > undo_rep_pos
                            || self.all.len() != saved_all_len
                            || self.cp_all_rebuilt;
                        self.cp_undo_map.rollback_into(&mut self.#field_ident, undo_map_pos);
                        #cp_child_parents_rb
                        if self.cp_all_rebuilt {
                            self.all.clear();
                            let latest_timestamp = TimeStamp(u32::MAX);
                            #rebuild_body
                            runtime::sort_by_ts(&mut self.all);
                            self.cp_undo_all.truncate(undo_all_pos);
                            self.cp_undo_replaced.truncate(undo_rep_pos);
                        } else {
                            runtime::rollback_all_log_ts(
                                &mut self.all,
                                &mut self.cp_undo_all,
                                undo_all_pos,
                                Some((&mut self.cp_undo_replaced, undo_rep_pos)),
                                cp_ts,
                                saved_all_len,
                            );
                        }
                        self.cp_all_rebuilt = prev_all_rebuilt;
                        self.last_modified = saved_last_mod;
                        runtime::restore_new_at_ts_row(
                            &self.all,
                            &mut self.new,
                            cp_ts,
                            saved_last_mod,
                        );
                        #(self.#max_sym_fields = #max_sym_fields;)*
                        #(#reset_num_uprooted)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        self.dirty_since_ts = TimeStamp(0);
                        #clear_subsume_only
                        #clear_analysis_target
                        #clear_analysis_source
                        #clear_best_dirty
                        if touched {
                            #(self.#secondary_field_idents.invalidate();)*
                        }
                    }
                }
            } else {
                quote! {}
            };

            let cp_undo_rep_push = if emit_cp {
                quote! {
                    if let Some(__frame) = self.cp_frames.last()
                        && ts <= __frame.cp_ts
                    {
                        self.cp_undo_replaced.push((__updated_row, __row));
                    }
                }
            } else {
                quote! {}
            };
            let cp_undo_all_push = if emit_cp {
                quote! {
                    if let Some(__frame) = self.cp_frames.last()
                        && ts <= __frame.cp_ts
                    {
                        self.cp_undo_all.push(__row);
                    }
                }
            } else {
                quote! {}
            };

            let update_methods = quote! {
                #[allow(unreachable_code, unused_variables, clippy::panic, clippy::unwrap_used)]
                #[inline(never)]
                fn update_begin(&mut self, insertions: &[Self::Row], uf: &mut Unification, ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) {
                    if #is_aggregate_target { return; }
                    #update_begin_impl
                }
                #[allow(unused_variables, clippy::unwrap_used)]
                #[inline(never)]
                fn update(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) -> bool {
                    if #is_aggregate_target { return false; }
                    #update_impl
                }
                #[allow(unused_variables, clippy::unwrap_used)]
                #[inline(never)]
                fn update_finalize(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) {
                    #agg_src_reset
                    if #is_aggregate_target {
                        insertions.clear();
                        #(#reset_num_uprooted)*
                        return;
                    }
                    if !self.dirty {
                        insertions.clear();
                        #(#reset_num_uprooted)*
                        return;
                    }
                    self.dirty = false;
                    if self.all_needs_rebuild {
                        self.all_needs_rebuild = false;
                        let __dirty_since = self.dirty_since_ts;
                        self.dirty_since_ts = TimeStamp(0);
                        if self.all.len() > 64 {
                            let __old_all_len = self.all.len();
                            let mut __any_live_sec = false;
                            #(__any_live_sec |= self.#secondary_catchup_fns(__old_all_len);)*
                            let __keep_prefix = if __dirty_since.0 == 0 {
                                __old_all_len
                            } else {
                                self.all.partition_point(|&(#(#all_cols,)* ts,)| ts < __dirty_since)
                            };
                            let mut __removed = Vec::new();
                            let mut __readded = Vec::new();
                            let mut __write = __keep_prefix;
                            for __read in __keep_prefix..__old_all_len {
                                let __row = self.all[__read];
                                let (#(#all_cols,)* ts,) = __row;
                                let __cur_match = #hashmap_all_check;
                                match __cur_match {
                                    Some(None) => {
                                        self.all[__write] = __row;
                                        __write += 1;
                                    }
                                    Some(Some(__updated_row)) => {
                                        #cp_undo_rep_push
                                        if __any_live_sec {
                                            __removed.push(__row);
                                            __readded.push(__updated_row);
                                        }
                                        self.all[__write] = __updated_row;
                                        __write += 1;
                                    }
                                    None => {
                                        #cp_undo_all_push
                                        if __any_live_sec {
                                            __removed.push(__row);
                                        }
                                    }
                                }
                            }
                            self.all.truncate(__write);
                            #dedup_new_by_key
                            self.new.retain_mut(|(#(#all_cols,)*)| {
                                #hashmap_new_retain_body
                            });
                            self.new.sort_unstable();
                            self.all.extend(self.new.iter().copied().map(|(#(#all_cols,)*)| (#(#all_cols,)* latest_timestamp,)));
                            let __new_all_len = self.all.len();
                            self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#all_cols,)* ts,)| ts);
                            #(self.#secondary_apply_diff_fns(&__removed, &__readded, latest_timestamp, __old_all_len, __new_all_len);)*
                        } else {
                            #cp_mark_rebuilt
                            self.new.clear();
                            self.all.clear();
                            #rebuild_body
                            self.new.sort_unstable();
                            runtime::sort_by_ts(&mut self.all);
                            self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#all_cols,)* ts,)| ts);
                            #(self.#secondary_field_idents.invalidate();)*
                        }
                        #compact_child_parents
                    } else {
                        self.dirty_since_ts = TimeStamp(0);
                        self.new.sort_unstable();
                        self.all.extend(self.new.iter().copied().map(|(#(#all_cols,)*)| (#(#all_cols,)* latest_timestamp,)));
                        if !self.new.is_empty() {
                            self.last_modified = latest_timestamp;
                        }
                    }
                    insertions.clear();
                    #(#reset_num_uprooted)*
                    #agg_src_mark
                }
                #[inline(never)]
                fn deferred_update(&mut self) {
                    #(self.#secondary_deferred_fns();)*
                }
            };

            let relation_trait_impl = codegen_relation_trait_impl(
                cfg,
                quote! {
                    self.new.clear();
                    self.all.clear();
                    self.last_modified = TimeStamp(0);
                    self.#field_ident.clear();
                    #clear_child_parents
                    #clear_subsume
                    #(self.#secondary_field_idents.clear();)*
                    #clear_analysis_target
                    #clear_analysis_source
                    #clear_best_dirty
                    #clear_aggregate_source
                    #(#reset_num_uprooted)*
                    #(self.#max_sym_fields = 0;)*
                    self.dirty = false;
                    self.all_needs_rebuild = false;
                    self.dirty_since_ts = TimeStamp(0);
                },
                quote! {
                    self.new.clear();
                    #clear_analysis_target
                    #clear_analysis_source
                    self.all_needs_rebuild = false;
                },
                update_methods,
                extract_impl,
            );

            let heavy_impls = quote! {
                #[allow(unreachable_pub)]
                impl #rel_ty {
                    #subsume_methods
                    #delete_method
                    #agg_target_method
                    #cp_methods
                    #(#secondary_deferred_methods)*
                }
                impl Clone for #rel_ty {
                    #[inline(never)]
                    fn clone(&self) -> Self {
                        Self {
                            new: self.new.clone(),
                            all: self.all.clone(),
                            last_modified: self.last_modified,
                            #field_ident: self.#field_ident.clone(),
                            #clone_child_parents
                            #clone_subsume
                            #(#secondary_field_idents: self.#secondary_field_idents.clone(),)*
                            #clone_analysis_target
                            #clone_analysis_source
                            #clone_best_dirty
                            #clone_aggregate_source
                            #(#uf_num_uprooted_at_latest_retain: self.#uf_num_uprooted_at_latest_retain,)*
                            #(#max_sym_fields: self.#max_sym_fields,)*
                            dirty: self.dirty,
                            all_needs_rebuild: self.all_needs_rebuild,
                            dirty_since_ts: self.dirty_since_ts,
                        }
                    }
                }
                #relation_trait_impl
            };
            (primary_def, heavy_impls)
        }
