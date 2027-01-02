//! Standard (non-slotted) table relation codegen.

use crate::{
    codegen::{
        ident,
        relation::{
            PrimaryKind, TableConfig, codegen_common_aux_fields, codegen_relation_trait_impl,
            find_col_expr,
            secondary::{codegen_secondary_deferred_method, per_index},
            std_hashmap_fd, std_rel, std_unary_fd,
        },
        serde_derive, serde_map_attr, serde_skip,
    },
    ids::{ColumnId, IndexId},
    lir::{IndexInfo, RelationData, Theory, TypeKind},
    typed_vec::TVec,
};
use itertools::Itertools as _;
use proc_macro2::{Ident, TokenStream};
use quote::{format_ident, quote};

pub(crate) struct StdUpdateCtx<'a> {
    pub(crate) columns: Vec<Ident>,
    pub(crate) cols_find: Vec<TokenStream>,
    pub(crate) reset_num_uprooted: TokenStream,
    pub(crate) sort_new_impl: TokenStream,
    pub(crate) debug_invariants: TokenStream,
    pub(crate) no_fresh_uprooted: TokenStream,
    pub(crate) update_num_uprooted: Vec<TokenStream>,
    pub(crate) secondary_field_idents: &'a [Ident],
    pub(crate) secondary_catchup_fns: &'a [Ident],
    pub(crate) secondary_apply_diff_fns: &'a [Ident],
}

impl StdUpdateCtx<'_> {
    pub(crate) fn bump_sym(
        &self,
        cfg: &TableConfig<'_>,
        c: ColumnId,
        expr: TokenStream,
    ) -> TokenStream {
        let type_ = &cfg.theory.types[cfg.rel.columns[c]];
        if type_.kind == TypeKind::Symbolic {
            let max_sym = format_ident!("max_sym_{}_plus1", ident::type_uf(type_));
            quote! { self.#max_sym = self.#max_sym.max(#expr.0 + 1); }
        } else {
            quote! {}
        }
    }
}

pub(crate) struct StdUpdateOut {
    pub(crate) update_begin: TokenStream,
    pub(crate) update: TokenStream,
    pub(crate) update_finalize: TokenStream,
    pub(crate) subsume_field: TokenStream,
    pub(crate) subsume_method: TokenStream,
    pub(crate) delete_field: TokenStream,
    pub(crate) delete_method: TokenStream,
    pub(crate) relation_extras: TokenStream,
}

pub(crate) fn codegen_std_table(cfg: &TableConfig<'_>) -> (TokenStream, TokenStream) {
    let rel = cfg.rel;
    let theory = cfg.theory;
    let index_to_info = cfg.index_to_info;
    let can_subsume = cfg.can_subsume;
    let can_delete = cfg.can_delete;
    let extractable = cfg.extractable;
    let is_analysis_target = cfg.is_analysis_target;
    let is_analysis_source = cfg.is_analysis_source;
    let is_aggregate_target = cfg.is_aggregate_target;
    let is_best_source = cfg.is_best_source;
    let commutative = cfg.commutative;
    let rel_ty = &cfg.rel_ty;
    let col_ty = &cfg.col_ty;
    let all_cols = &cfg.all_cols;
    let primary = cfg.classify_primary();
    if is_analysis_target {
        assert!(
            matches!(primary, PrimaryKind::UnaryFd { .. }),
            "analysis target must be a unary symbolic FD table"
        );
    }
    if is_analysis_source {
        assert!(
            matches!(
                primary,
                PrimaryKind::UnaryFd { .. } | PrimaryKind::HashMapFd { .. }
            ),
            "analysis source must be an FD table"
        );
    }

    let secondary_non_fds = cfg.secondary_non_fds();
    let secondary_fields: Vec<TokenStream> = secondary_non_fds
        .iter()
        .map(|(_, key_columns, value_columns, info)| {
            let key_ty = key_columns
                .iter()
                .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]));
            let val_ty = value_columns
                .iter()
                .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]));
            let field = ident::index_field(info);
            quote! {
                #field: runtime::DeferredSecondaryIndex<(#(#key_ty,)*), (#(#val_ty,)* TimeStamp,)>,
            }
        })
        .collect();

    let secondary_field_idents: Vec<_> = secondary_non_fds
        .iter()
        .map(|(_, _, _, info)| ident::index_field(info))
        .collect();
    let secondary_deferred_fns: Vec<_> = secondary_non_fds
        .iter()
        .map(|(_, _, _, info)| ident::deferred_update_index(info))
        .collect();
    let secondary_catchup_fns: Vec<_> = secondary_deferred_fns
        .iter()
        .map(|f| format_ident!("catchup_{f}"))
        .collect();
    let secondary_apply_diff_fns: Vec<_> = secondary_deferred_fns
        .iter()
        .map(|f| format_ident!("apply_diff_{f}"))
        .collect();

    let serde_map = serde_map_attr();
    let primary_fields = match primary {
        PrimaryKind::UnaryFd { .. } => {
            let k_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
            let v_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(1)]]);
            if can_subsume {
                quote! {
                    fd_vec: Vec<Option<(#v_ty, TimeStamp, bool,)>>,
                    live_keys: Vec<#k_ty>,
                    dead_keys: usize,
                }
            } else {
                quote! {
                    fd_vec: Vec<Option<(#v_ty, TimeStamp,)>>,
                    live_keys: Vec<#k_ty>,
                    dead_keys: usize,
                }
            }
        }
        PrimaryKind::HashMapFd {
            primary_index,
            key_columns,
            value_columns,
            ..
        } => {
            let key_ty = key_columns
                .iter()
                .map(|col| ident::type_ty(&theory.types[rel.columns[col]]));
            let val_ty = value_columns
                .iter()
                .map(|(col, _)| ident::type_ty(&theory.types[rel.columns[col]]));
            let field = ident::index_field(&index_to_info[primary_index]);
            if can_subsume {
                quote! {
                    #serde_map
                    #field: runtime::HashMap<(#(#key_ty,)*), (#(#val_ty,)* TimeStamp, bool,)>,
                }
            } else {
                quote! {
                    #serde_map
                    #field: runtime::HashMap<(#(#key_ty,)*), (#(#val_ty,)* TimeStamp,)>,
                }
            }
        }
        PrimaryKind::UnaryRel { .. } => {
            let k_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
            quote! {
                present: Vec<TimeStamp>,
                live_keys: Vec<#k_ty>,
            }
        }
        PrimaryKind::HashMapRel { .. } => {
            quote! {
                #serde_map
                primary_set: runtime::HashMap<(#(#col_ty,)*), TimeStamp>,
            }
        }
    };

    let primary_clone = match primary {
        PrimaryKind::UnaryFd { .. } => quote! {
            fd_vec: self.fd_vec.clone(),
            live_keys: self.live_keys.clone(),
            dead_keys: self.dead_keys,
        },
        PrimaryKind::HashMapFd { primary_index, .. } => {
            let field = ident::index_field(&index_to_info[primary_index]);
            quote! { #field: self.#field.clone(), }
        }
        PrimaryKind::UnaryRel { .. } => quote! {
            present: self.present.clone(),
            live_keys: self.live_keys.clone(),
        },
        PrimaryKind::HashMapRel { .. } => quote! {
            primary_set: self.primary_set.clone(),
        },
    };

    let primary_clear = match primary {
        PrimaryKind::UnaryFd { .. } => quote! {
            self.fd_vec.clear();
            self.live_keys.clear();
            self.dead_keys = 0;
        },
        PrimaryKind::HashMapFd { primary_index, .. } => {
            let field = ident::index_field(&index_to_info[primary_index]);
            quote! { self.#field.clear(); }
        }
        PrimaryKind::UnaryRel { .. } => quote! {
            self.present.clear();
            self.live_keys.clear();
        },
        PrimaryKind::HashMapRel { .. } => quote! {
            self.primary_set.clear();
        },
    };

    let uf_num_uprooted_at_latest_retain = rel
        .columns
        .iter()
        .map(|ty| ident::type_num_uprooted_at_latest_retain(&theory.types[ty]))
        .unique()
        .collect_vec();

    let max_sym_fields = rel
        .columns
        .iter()
        .unique()
        .filter_map(|ty| {
            let type_ = &theory.types[ty];
            (type_.kind == TypeKind::Symbolic)
                .then(|| format_ident!("max_sym_{}_plus1", ident::type_uf(type_)))
        })
        .collect_vec();
    let max_sym_u32: Vec<TokenStream> = max_sym_fields.iter().map(|_| quote! { u32 }).collect();
    let reset_num_uprooted_cp: Vec<TokenStream> = rel
        .columns
        .iter()
        .unique()
        .filter_map(|ty| {
            let type_ = &theory.types[ty];
            (type_.kind == TypeKind::Symbolic).then(|| {
                let latest = ident::type_num_uprooted_at_latest_retain(type_);
                quote! { self.#latest = 0; }
            })
        })
        .collect();

    let query_functions: TokenStream = index_to_info
        .iter_enumerate()
        .map(|(idx_id, index)| {
            per_index(
                rel,
                theory,
                idx_id,
                index,
                primary,
                can_subsume,
                commutative,
            )
        })
        .collect();

    let secondary_deferred_methods: TokenStream = secondary_non_fds
        .iter()
        .map(|(_, key_columns, value_columns, info)| {
            codegen_secondary_deferred_method(
                rel,
                theory,
                key_columns,
                value_columns,
                info,
                commutative,
            )
        })
        .collect();

    let serde_skip = serde_skip();
    let emit_cp = theory.features.checkpoints;
    let (
        best_child_parents_field,
        best_child_parents_clone,
        best_child_parents_clear,
        best_child_parents_cp,
        best_child_parents_commit,
        best_child_parents_rollback,
    ) = if is_best_source {
        let (cp, commit, rollback) = if emit_cp {
            (
                quote! { self.child_parents.checkpoint(); },
                quote! { self.child_parents.commit_checkpoint(); },
                quote! { self.child_parents.rollback(); },
            )
        } else {
            (quote! {}, quote! {}, quote! {})
        };
        match primary {
            PrimaryKind::UnaryFd {
                val_is_symbolic: true,
                ..
            } => {
                let k_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
                (
                    quote! {
                        child_parents: runtime::IndexedSortedList<u32, (#k_ty,)>,
                    },
                    quote! { child_parents: self.child_parents.clone(), },
                    quote! { self.child_parents.clear(); },
                    cp,
                    commit,
                    rollback,
                )
            }
            PrimaryKind::HashMapFd {
                key_columns,
                value_columns,
                ..
            } if value_columns.len() == 1
                && theory.types[rel.columns[*value_columns.keys().next().unwrap()]].kind
                    == TypeKind::Symbolic =>
            {
                let key_ty = key_columns
                    .iter()
                    .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]));
                (
                    quote! {
                        child_parents: runtime::IndexedSortedList<u32, (#(#key_ty,)*)>,
                    },
                    quote! { child_parents: self.child_parents.clone(), },
                    quote! { self.child_parents.clear(); },
                    cp,
                    commit,
                    rollback,
                )
            }
            _ => (
                quote! {},
                quote! {},
                quote! {},
                quote! {},
                quote! {},
                quote! {},
            ),
        }
    } else {
        (
            quote! {},
            quote! {},
            quote! {},
            quote! {},
            quote! {},
            quote! {},
        )
    };
    let (best_dirty_field, best_dirty_clone, best_dirty_clear) = if is_best_source
        && (can_subsume || can_delete)
    {
        match primary {
            PrimaryKind::UnaryFd {
                val_is_symbolic: true,
                ..
            } => {
                let v_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(1)]]);
                (
                    quote! {
                        #serde_skip
                        pub(crate) best_dirty_roots: Vec<#v_ty>,
                    },
                    quote! { best_dirty_roots: self.best_dirty_roots.clone(), },
                    quote! { self.best_dirty_roots.clear(); },
                )
            }
            PrimaryKind::HashMapFd { value_columns, .. }
                if value_columns.len() == 1
                    && theory.types[rel.columns[*value_columns.keys().next().unwrap()]].kind
                        == TypeKind::Symbolic =>
            {
                let out_col = *value_columns.keys().next().unwrap();
                let out_ty = ident::type_ty(&theory.types[rel.columns[out_col]]);
                (
                    quote! {
                        #serde_skip
                        pub(crate) best_dirty_roots: Vec<#out_ty>,
                    },
                    quote! { best_dirty_roots: self.best_dirty_roots.clone(), },
                    quote! { self.best_dirty_roots.clear(); },
                )
            }
            _ => (quote! {}, quote! {}, quote! {}),
        }
    } else {
        (quote! {}, quote! {}, quote! {})
    };

    let (update_impl, subsume_field, subsume_method, delete_field, delete_method, relation_extras) =
        codegen_update_dispatch(
            cfg,
            primary,
            &secondary_field_idents,
            &secondary_deferred_fns,
            &secondary_catchup_fns,
            &secondary_apply_diff_fns,
        );

    let (extract_impl, for_each_enode_method) = codegen_serialize(
        rel,
        theory,
        index_to_info,
        primary,
        can_subsume,
        extractable,
    );

    let (clear_pending_subsumes, clone_pending_subsumes) = if can_subsume {
        (
            quote! {
                self.deferred_subsumes.clear();
                self.uprooted_buf.clear();
            },
            quote! {
                deferred_subsumes: self.deferred_subsumes.clone(),
                uprooted_buf: self.uprooted_buf.clone(),
            },
        )
    } else {
        (quote! {}, quote! {})
    };
    let (clear_pending_deletes, clone_pending_deletes) = if can_delete
        && matches!(
            primary,
            PrimaryKind::UnaryRel { .. } | PrimaryKind::HashMapRel { .. }
        ) {
        (
            quote! { self.pending_deletes.clear(); },
            quote! { pending_deletes: self.pending_deletes.clone(), },
        )
    } else {
        (quote! {}, quote! {})
    };

    let serde_attr = serde_derive();
    let aux = codegen_common_aux_fields(cfg);
    let analysis_target_field = &aux.analysis_target_field;
    let clear_analysis_target = &aux.clear_analysis_target;
    let clone_analysis_target = &aux.clone_analysis_target;
    let analysis_source_field = &aux.analysis_source_field;
    let clear_analysis_source = &aux.clear_analysis_source;
    let clone_analysis_source = &aux.clone_analysis_source;
    let aggregate_source_field = &aux.aggregate_source_field;
    let clear_aggregate_source = &aux.clear_aggregate_source;
    let clone_aggregate_source = &aux.clone_aggregate_source;
    let aggregate_source_method = &aux.aggregate_source_method;

    let aggregate_target_method = if is_aggregate_target {
        let set_agg_changed = &aux.set_agg_changed;
        let cp_init = if emit_cp {
            quote! { let __cp_active = !self.cp_frames.is_empty(); }
        } else {
            quote! {}
        };
        let cp_snapshot_live = if emit_cp {
            quote! {
                if __cp_active {
                    if let Some(__frame) = self.cp_frames.last_mut() {
                        __frame.snapshot_live_keys(&self.live_keys);
                    }
                }
            }
        } else {
            quote! {}
        };
        let cp_mark_rebuilt = if emit_cp {
            quote! {
                if __cp_active {
                    self.cp_all_rebuilt = true;
                }
            }
        } else {
            quote! {}
        };
        match primary {
            PrimaryKind::UnaryFd { .. } => {
                let k_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
                let v_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(1)]]);
                let read_old = if can_subsume {
                    quote! { self.fd_vec[k.0 as usize].take().map(|(v, ts, _)| (v, ts)) }
                } else {
                    quote! { self.fd_vec[k.0 as usize].take() }
                };
                let make_entry = |ts_expr: TokenStream| {
                    if can_subsume {
                        quote! { Some((v, #ts_expr, false,)) }
                    } else {
                        quote! { Some((v, #ts_expr,)) }
                    }
                };
                let old_entry = make_entry(quote!(old_ts));
                let new_entry = make_entry(quote!(latest_timestamp));
                let read_rebuild = if can_subsume {
                    quote! { let (v, ts, _) = self.fd_vec[k.0 as usize].unwrap(); }
                } else {
                    quote! { let (v, ts) = self.fd_vec[k.0 as usize].unwrap(); }
                };
                let cp_cap_old = if emit_cp {
                    quote! { let __old_slot = self.fd_vec[k.0 as usize]; }
                } else {
                    quote! {}
                };
                let cp_rec_old = if emit_cp {
                    quote! {
                        if __cp_active {
                            self.cp_undo_vec.record(k.0, __old_slot);
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_rec_none = if emit_cp {
                    quote! {
                        if __cp_active {
                            self.cp_undo_vec.record(k.0, None);
                        }
                    }
                } else {
                    quote! {}
                };
                quote! {
                    #[allow(dead_code, clippy::unwrap_used)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        #cp_init
                        #cp_snapshot_live
                        let old_live = std::mem::take(&mut self.live_keys);
                        let mut old_map: runtime::HashMap<#k_ty, (#v_ty, TimeStamp)> =
                            runtime::HashMap::with_capacity_and_hasher(old_live.len(), Default::default());
                        for k in old_live {
                            #cp_cap_old
                            if let Some((v, ts)) = #read_old {
                                #cp_rec_old
                                old_map.insert(k, (v, ts));
                            }
                        }
                        self.new.clear();
                        let mut __changed = false;
                        for (k, v) in rows {
                            let idx = k.0 as usize;
                            if idx >= self.fd_vec.len() {
                                self.fd_vec.resize(idx + 1, None);
                            }
                            if let Some((old_v, old_ts)) = old_map.remove(&k)
                                && old_v == v
                            {
                                self.fd_vec[idx] = #old_entry;
                            } else {
                                __changed = true;
                                #cp_rec_none
                                self.fd_vec[idx] = #new_entry;
                                self.new.push((k, v));
                            }
                            self.live_keys.push(k);
                        }
                        if !old_map.is_empty() {
                            __changed = true;
                        }
                        if __changed {
                            #cp_mark_rebuilt
                            self.all.clear();
                            for &k in &self.live_keys {
                                #read_rebuild
                                self.all.push((k, v, ts,));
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
            }
            PrimaryKind::HashMapFd {
                primary_index,
                key_columns,
                value_columns,
                ..
            } => {
                let field_ident = ident::index_field(&index_to_info[primary_index]);
                let key_idents = key_columns.iter().copied().map(ident::column).collect_vec();
                let val_idents = value_columns
                    .keys()
                    .copied()
                    .map(ident::column)
                    .collect_vec();
                let old_val_idents = value_columns
                    .keys()
                    .copied()
                    .map(ident::column_alt)
                    .collect_vec();
                let old_pat = if can_subsume {
                    quote! { (#(#old_val_idents,)* old_ts, _sub,) }
                } else {
                    quote! { (#(#old_val_idents,)* old_ts,) }
                };
                let make_entry = |ts_expr: TokenStream| {
                    if can_subsume {
                        quote! { (#(#val_idents,)* #ts_expr, false,) }
                    } else {
                        quote! { (#(#val_idents,)* #ts_expr,) }
                    }
                };
                let old_entry = make_entry(quote!(old_ts));
                let new_entry = make_entry(quote!(latest_timestamp));
                let rebuild_pat = if can_subsume {
                    quote! { (#(#val_idents,)* ts, _sub,) }
                } else {
                    quote! { (#(#val_idents,)* ts,) }
                };
                let cp_rec_some = if emit_cp {
                    quote! {
                        if __cp_active {
                            self.cp_undo_map.record(key, Some(__old_full));
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_rec_none = if emit_cp {
                    quote! {
                        if __cp_active {
                            self.cp_undo_map.record(key, None);
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_rec_removed = if emit_cp {
                    quote! {
                        if __cp_active {
                            for (k, v) in old_map {
                                self.cp_undo_map.record(k, Some(v));
                            }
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
                        #cp_init
                        let mut old_map = std::mem::take(&mut self.#field_ident);
                        self.new.clear();
                        let mut __changed = false;
                        for (#(#all_cols,)*) in rows {
                            let key = (#(#key_idents,)*);
                            if let Some(__old_full) = old_map.remove(&key) {
                                let #old_pat = __old_full;
                                if (#(#old_val_idents,)*) == (#(#val_idents,)*) {
                                    self.#field_ident.insert(key, #old_entry);
                                } else {
                                    __changed = true;
                                    #cp_rec_some
                                    self.#field_ident.insert(key, #new_entry);
                                    self.new.push((#(#all_cols,)*));
                                }
                            } else {
                                __changed = true;
                                #cp_rec_none
                                self.#field_ident.insert(key, #new_entry);
                                self.new.push((#(#all_cols,)*));
                            }
                        }
                        if !old_map.is_empty() {
                            __changed = true;
                            #cp_rec_removed
                        }
                        if __changed {
                            #cp_mark_rebuilt
                            self.all.clear();
                            for (&(#(#key_idents,)*), &#rebuild_pat) in self.#field_ident.iter() {
                                self.all.push((#(#all_cols,)* ts,));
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
            }
            PrimaryKind::UnaryRel { .. } => {
                let k_uf = ident::type_uf(&theory.types[rel.columns[ColumnId(0)]]);
                let k_max_sym = format_ident!("max_sym_{}_plus1", k_uf);
                let cp_rec_zero = if emit_cp {
                    quote! {
                        if __cp_active {
                            self.cp_undo_vec.record(k.0, TimeStamp(0));
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_rec_slot_k = if emit_cp {
                    quote! {
                        if __cp_active {
                            self.cp_undo_vec.record(k.0, *slot);
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_rec_slot_kr = if emit_cp {
                    quote! {
                        if __cp_active {
                            self.cp_undo_vec.record(kr.0, *slot);
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_rec_uproot = if emit_cp {
                    quote! {
                        let __old_ts = self.present[x0.0 as usize];
                        if __cp_active {
                            self.cp_undo_vec.record(x0.0, __old_ts);
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_undo_opt = if emit_cp {
                    quote! { (!self.cp_frames.is_empty()).then_some(&mut self.cp_undo_vec) }
                } else {
                    quote! { None }
                };
                quote! {
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        #cp_init
                        #cp_snapshot_live
                        let __changed = runtime::sync_unary_rel_rows(
                            &mut self.present,
                            &mut self.live_keys,
                            &mut self.all,
                            &mut self.new,
                            &mut self.last_modified,
                            rows,
                            latest_timestamp,
                            #cp_undo_opt,
                        );
                        if __changed {
                            #cp_mark_rebuilt
                            #(self.#secondary_field_idents.invalidate();)*
                        }
                        #set_agg_changed
                        __changed
                    }
                    #[allow(dead_code, unused_variables)]
                    #[inline(never)]
                    pub(crate) fn apply_best_diff(
                        &mut self,
                        removed: &[<Self as Relation>::Row],
                        added: &[<Self as Relation>::Row],
                        uf: &mut Unification,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        let has_uproots = uf.#k_uf.num_uprooted() > 0 && uf.#k_uf.min_uprooted() < self.#k_max_sym;
                        if removed.is_empty() && added.is_empty() && !has_uproots {
                            return false;
                        }
                        #cp_init
                        self.new.clear();
                        let mut __any_removed = false;
                        for &(x0,) in removed {
                            let k = x0;
                            if let Some(slot) = self.present.get_mut(k.0 as usize) && slot.0 != 0 {
                                #cp_rec_slot_k
                                *slot = TimeStamp(0);
                                __any_removed = true;
                            } else {
                                let kr = uf.#k_uf.find(x0);
                                if let Some(slot) = self.present.get_mut(kr.0 as usize) && slot.0 != 0 {
                                    #cp_rec_slot_kr
                                    *slot = TimeStamp(0);
                                    __any_removed = true;
                                }
                            }
                        }
                        let mut __uprooted = Vec::new();
                        if has_uproots {
                            #cp_snapshot_live
                            self.live_keys.retain(|&x0| {
                                if self.present[x0.0 as usize].0 == 0 {
                                    return false;
                                }
                                let mut x0_cur = x0;
                                if uf.#k_uf.is_root_mut(&mut x0_cur) {
                                    true
                                } else {
                                    #cp_rec_uproot
                                    self.present[x0.0 as usize] = TimeStamp(0);
                                    __uprooted.push((x0_cur,));
                                    __any_removed = true;
                                    false
                                }
                            });
                        } else if __any_removed {
                            #cp_snapshot_live
                            self.live_keys.retain(|&k| self.present[k.0 as usize].0 != 0);
                        }
                        for (x0,) in __uprooted.into_iter().chain(added.iter().copied()) {
                            let k = uf.#k_uf.find(x0);
                            let idx = k.0 as usize;
                            if idx >= self.present.len() {
                                self.present.resize(idx + 1, TimeStamp(0));
                            }
                            if self.present[idx].0 == 0 {
                                #cp_rec_zero
                                self.present[idx] = latest_timestamp;
                                self.live_keys.push(k);
                                self.new.push((k,));
                                self.#k_max_sym = self.#k_max_sym.max(k.0 + 1);
                            }
                        }
                        let __changed = __any_removed || !self.new.is_empty();
                        if !__changed {
                            return false;
                        }
                        self.new.sort_unstable();
                        self.new.dedup();
                        if __any_removed {
                            #cp_mark_rebuilt
                            self.last_modified = runtime::rebuild_unary_rel_all(
                                &self.present,
                                &self.live_keys,
                                &mut self.all,
                            );
                            #(self.#secondary_field_idents.invalidate();)*
                        } else {
                            self.all.extend(self.new.iter().copied().map(|(k,)| (k, latest_timestamp,)));
                            self.last_modified = latest_timestamp;
                        }
                        #set_agg_changed
                        true
                    }
                }
            }
            PrimaryKind::HashMapRel { has_symbolic, .. } => {
                let cols_find_best: Vec<TokenStream> = rel
                    .columns
                    .enumerate()
                    .map(|c| find_col_expr(rel, theory, c))
                    .collect();
                let out_ty_b = rel.columns.iter().last();
                let (sym_ufs_b, sym_max_b): (Vec<_>, Vec<_>) = rel
                    .columns
                    .iter()
                    .unique()
                    .filter_map(|ty| {
                        if Some(ty) == out_ty_b {
                            return None;
                        }
                        let type_ = &theory.types[ty];
                        (type_.kind == TypeKind::Symbolic).then(|| {
                            let uf = ident::type_uf(type_);
                            let max_sym = format_ident!("max_sym_{}_plus1", uf);
                            (uf, max_sym)
                        })
                    })
                    .unzip();
                let bump_best_syms: TokenStream = rel
                    .columns
                    .enumerate()
                    .filter_map(|c| {
                        let type_ = &theory.types[rel.columns[c]];
                        (type_.kind == TypeKind::Symbolic).then(|| {
                            let id = ident::column(c);
                            let max_sym = format_ident!("max_sym_{}_plus1", ident::type_uf(type_));
                            quote! { self.#max_sym = self.#max_sym.max(#id.0 + 1); }
                        })
                    })
                    .collect();
                let has_uproots_best = if has_symbolic {
                    quote! { (false #(|| (uf.#sym_ufs_b.num_uprooted() > 0 && uf.#sym_ufs_b.min_uprooted() < self.#sym_max_b))*) }
                } else {
                    quote! { false }
                };
                let cp_rec_rm_raw = if emit_cp {
                    quote! {
                        if __cp_active {
                            self.cp_undo_map.record((#(#all_cols,)*), Some(__old_ts));
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_rec_rm_canon = if emit_cp {
                    quote! {
                        if __cp_active {
                            self.cp_undo_map.record(canon, Some(__old_ts));
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_rec_add_canon = if emit_cp {
                    quote! {
                        if __cp_active {
                            self.cp_undo_map.record(canon, None);
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_undo_opt = if emit_cp {
                    quote! { (!self.cp_frames.is_empty()).then_some(&mut self.cp_undo_map) }
                } else {
                    quote! { None }
                };
                quote! {
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        #cp_init
                        let __changed = runtime::sync_hashmap_rel_rows(
                            &mut self.primary_set,
                            &mut self.all,
                            &mut self.new,
                            &mut self.last_modified,
                            rows,
                            latest_timestamp,
                            #cp_undo_opt,
                            |(#(#all_cols,)*), ts| (#(#all_cols,)* ts,),
                        );
                        if __changed {
                            #cp_mark_rebuilt
                            #(self.#secondary_field_idents.invalidate();)*
                        }
                        #set_agg_changed
                        __changed
                    }
                    #[allow(dead_code, unused_variables)]
                    #[inline(never)]
                    pub(crate) fn apply_best_diff(
                        &mut self,
                        removed: &[<Self as Relation>::Row],
                        added: &[<Self as Relation>::Row],
                        uf: &mut Unification,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        let has_uproots = #has_uproots_best;
                        if removed.is_empty() && added.is_empty() && !has_uproots {
                            return false;
                        }
                        #cp_init
                        self.new.clear();
                        let mut __any_removed = false;
                        for &(#(#all_cols,)*) in removed {
                            if let Some(__old_ts) = self.primary_set.remove(&(#(#all_cols,)*)) {
                                #cp_rec_rm_raw
                                __any_removed = true;
                            } else {
                                let canon = (#(#cols_find_best,)*);
                                if let Some(__old_ts) = self.primary_set.remove(&canon) {
                                    #cp_rec_rm_canon
                                    __any_removed = true;
                                }
                            }
                        }
                        let mut __uprooted = Vec::new();
                        if has_uproots {
                            self.primary_set.retain(|&(#(#all_cols,)*), &mut __old_ts| {
                                let canon = (#(#cols_find_best,)*);
                                if canon == (#(#all_cols,)*) {
                                    true
                                } else {
                                    #cp_rec_rm_raw
                                    __uprooted.push(canon);
                                    __any_removed = true;
                                    false
                                }
                            });
                        }
                        for (#(#all_cols,)*) in __uprooted.into_iter().chain(added.iter().copied()) {
                            let canon = (#(#cols_find_best,)*);
                            if let runtime::HashMapEntry::Vacant(entry) = self.primary_set.entry(canon) {
                                #cp_rec_add_canon
                                entry.insert(latest_timestamp);
                                self.new.push(canon);
                                let (#(#all_cols,)*) = canon;
                                #bump_best_syms
                            }
                        }
                        let __changed = __any_removed || !self.new.is_empty();
                        if !__changed {
                            return false;
                        }
                        self.new.sort_unstable();
                        self.new.dedup();
                        if __any_removed {
                            #cp_mark_rebuilt
                            self.last_modified = runtime::rebuild_hashmap_rel_all(
                                &self.primary_set,
                                &mut self.all,
                                |(#(#all_cols,)*), ts| (#(#all_cols,)* ts,),
                            );
                            #(self.#secondary_field_idents.invalidate();)*
                        } else {
                            self.all.extend(self.new.iter().copied().map(|(#(#all_cols,)*)| (#(#all_cols,)* latest_timestamp,)));
                            self.last_modified = latest_timestamp;
                        }
                        #set_agg_changed
                        true
                    }
                }
            }
        }
    } else {
        quote! {}
    };

    let (cp_fields, cp_methods, cp_clear, cp_clone) = if emit_cp {
        match primary {
            PrimaryKind::UnaryFd { .. } => {
                let k_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
                let v_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(1)]]);
                let fd_entry_ty = if can_subsume {
                    quote! { (#v_ty, TimeStamp, bool,) }
                } else {
                    quote! { (#v_ty, TimeStamp,) }
                };
                let rebuild_all_on_rollback = if can_subsume {
                    quote! {
                        for &x0 in &self.live_keys {
                            if let Some((x1, ts, subsumed,)) = self.fd_vec[x0.0 as usize] {
                                if !subsumed {
                                    self.all.push((x0, x1, ts,));
                                }
                            }
                        }
                    }
                } else {
                    quote! {
                        for &x0 in &self.live_keys {
                            if let Some((x1, ts,)) = self.fd_vec[x0.0 as usize] {
                                self.all.push((x0, x1, ts,));
                            }
                        }
                    }
                };
                (
                    quote! {
                        #serde_skip
                        cp_frames: Vec<runtime::StdFdCheckpointFrame<#k_ty, (#(#max_sym_u32,)*)>>,
                        #serde_skip
                        cp_undo_vec: runtime::VecUndoLog<Option<#fd_entry_ty>>,
                        #serde_skip
                        cp_undo_all: Vec<(#(#col_ty,)* TimeStamp,)>,
                        #serde_skip
                        cp_undo_replaced: Vec<((#(#col_ty,)* TimeStamp,), (#(#col_ty,)* TimeStamp,))>,
                        #serde_skip
                        cp_all_rebuilt: bool,
                    },
                    quote! {
                        #[allow(dead_code, unused_variables)]
                        #[inline(never)]
                        pub(crate) fn checkpoint(&mut self, cp_ts: TimeStamp) {
                            self.cp_frames.push(runtime::StdFdCheckpointFrame {
                                cp_ts,
                                saved_fd_len: self.fd_vec.len(),
                                saved_live_len: self.live_keys.len(),
                                saved_dead: self.dead_keys,
                                saved_all_len: self.all.len(),
                                saved_last_mod: self.last_modified,
                                undo_vec_pos: self.cp_undo_vec.len(),
                                undo_all_pos: self.cp_undo_all.len(),
                                undo_rep_pos: self.cp_undo_replaced.len(),
                                prev_all_rebuilt: self.cp_all_rebuilt,
                                max_sym: (#(self.#max_sym_fields,)*),
                                saved_live_keys: None,
                            });
                            #best_child_parents_cp
                        }
                        #[allow(dead_code)]
                        #[inline(never)]
                        pub(crate) fn commit_checkpoint(&mut self) {
                            self.cp_frames.pop();
                            if self.cp_frames.is_empty() {
                                self.cp_undo_vec.clear();
                                self.cp_undo_all.clear();
                                self.cp_undo_replaced.clear();
                                self.cp_all_rebuilt = false;
                            }
                            #best_child_parents_commit
                        }
                        #[allow(dead_code, unused_variables)]
                        #[cold]
                        #[inline(never)]
                        pub(crate) fn rollback(&mut self, _uf: &Unification) {
                            let Some(runtime::StdFdCheckpointFrame {
                                cp_ts,
                                saved_fd_len,
                                saved_live_len,
                                saved_dead,
                                saved_all_len,
                                saved_last_mod,
                                undo_vec_pos,
                                undo_all_pos,
                                undo_rep_pos,
                                prev_all_rebuilt,
                                max_sym: (#(#max_sym_fields,)*),
                                saved_live_keys,
                            }) = self.cp_frames.pop()
                            else {
                                return;
                            };
                            let touched = self.cp_undo_vec.len() > undo_vec_pos
                                || self.cp_undo_all.len() > undo_all_pos
                                || self.cp_undo_replaced.len() > undo_rep_pos
                                || self.all.len() != saved_all_len
                                || self.cp_all_rebuilt;
                            self.cp_undo_vec.rollback_into(&mut self.fd_vec, undo_vec_pos, saved_fd_len);
                            if let Some(saved_live) = saved_live_keys {
                                self.live_keys = saved_live;
                            } else if self.live_keys.len() > saved_live_len {
                                self.live_keys.truncate(saved_live_len);
                            }
                            self.dead_keys = saved_dead;
                            if self.cp_all_rebuilt {
                                self.all.clear();
                                #rebuild_all_on_rollback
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
                            #(#reset_num_uprooted_cp)*
                            self.dirty = false;
                            self.all_needs_rebuild = false;
                            self.dirty_since_ts = TimeStamp(0);
                            #best_child_parents_rollback
                            #clear_pending_subsumes
                            #clear_analysis_target
                            #clear_analysis_source
                            #best_dirty_clear
                            if touched {
                                #(self.#secondary_field_idents.invalidate();)*
                            }
                        }
                    },
                    quote! {
                        self.cp_frames.clear();
                        self.cp_undo_vec.clear();
                        self.cp_undo_all.clear();
                        self.cp_undo_replaced.clear();
                        self.cp_all_rebuilt = false;
                    },
                    quote! {
                        cp_frames: Vec::new(),
                        cp_undo_vec: runtime::VecUndoLog::default(),
                        cp_undo_all: Vec::new(),
                        cp_undo_replaced: Vec::new(),
                        cp_all_rebuilt: false,
                    },
                )
            }
            PrimaryKind::HashMapFd {
                primary_index,
                key_columns,
                value_columns,
                ..
            } => {
                let field_ident = ident::index_field(&index_to_info[primary_index]);
                let key_ty = key_columns
                    .iter()
                    .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]))
                    .collect_vec();
                let val_ty = value_columns
                    .keys()
                    .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]))
                    .collect_vec();
                let key_idents = key_columns.iter().copied().map(ident::column).collect_vec();
                let val_idents = value_columns
                    .keys()
                    .copied()
                    .map(ident::column)
                    .collect_vec();
                let hm_val_ty = if can_subsume {
                    quote! { (#(#val_ty,)* TimeStamp, bool,) }
                } else {
                    quote! { (#(#val_ty,)* TimeStamp,) }
                };
                let rebuild_all_on_rollback = if can_subsume {
                    quote! {
                        for (&(#(#key_idents,)*), &(#(#val_idents,)* ts, subsumed,)) in self.#field_ident.iter() {
                            if !subsumed {
                                self.all.push((#(#all_cols,)* ts,));
                            }
                        }
                    }
                } else {
                    quote! {
                        for (&(#(#key_idents,)*), &(#(#val_idents,)* ts,)) in self.#field_ident.iter() {
                            self.all.push((#(#all_cols,)* ts,));
                        }
                    }
                };
                (
                    quote! {
                        #serde_skip
                        cp_frames: Vec<runtime::HashMapFdCheckpointFrame<(#(#max_sym_u32,)*)>>,
                        #serde_skip
                        cp_undo_map: runtime::MapUndoLog<(#(#key_ty,)*), #hm_val_ty>,
                        #serde_skip
                        cp_undo_all: Vec<(#(#col_ty,)* TimeStamp,)>,
                        #serde_skip
                        cp_undo_replaced: Vec<((#(#col_ty,)* TimeStamp,), (#(#col_ty,)* TimeStamp,))>,
                        #serde_skip
                        cp_all_rebuilt: bool,
                    },
                    quote! {
                        #[allow(dead_code, unused_variables)]
                        #[inline(never)]
                        pub(crate) fn checkpoint(&mut self, cp_ts: TimeStamp) {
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
                            #best_child_parents_cp
                        }
                        #[allow(dead_code)]
                        #[inline(never)]
                        pub(crate) fn commit_checkpoint(&mut self) {
                            self.cp_frames.pop();
                            if self.cp_frames.is_empty() {
                                self.cp_undo_map.clear();
                                self.cp_undo_all.clear();
                                self.cp_undo_replaced.clear();
                                self.cp_all_rebuilt = false;
                            }
                            #best_child_parents_commit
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
                            if self.cp_all_rebuilt {
                                self.all.clear();
                                #rebuild_all_on_rollback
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
                            #(#reset_num_uprooted_cp)*
                            self.dirty = false;
                            self.all_needs_rebuild = false;
                            self.dirty_since_ts = TimeStamp(0);
                            #best_child_parents_rollback
                            #clear_pending_subsumes
                            #clear_analysis_target
                            #clear_analysis_source
                            #best_dirty_clear
                            if touched {
                                #(self.#secondary_field_idents.invalidate();)*
                            }
                        }
                    },
                    quote! {
                        self.cp_frames.clear();
                        self.cp_undo_map.clear();
                        self.cp_undo_all.clear();
                        self.cp_undo_replaced.clear();
                        self.cp_all_rebuilt = false;
                    },
                    quote! {
                        cp_frames: Vec::new(),
                        cp_undo_map: runtime::MapUndoLog::default(),
                        cp_undo_all: Vec::new(),
                        cp_undo_replaced: Vec::new(),
                        cp_all_rebuilt: false,
                    },
                )
            }
            PrimaryKind::UnaryRel { .. } => {
                let k_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
                (
                    quote! {
                        #serde_skip
                        cp_frames: Vec<runtime::UnaryRelCheckpointFrame<#k_ty, (#(#max_sym_u32,)*)>>,
                        #serde_skip
                        cp_undo_vec: runtime::VecUndoLog<TimeStamp>,
                        #serde_skip
                        cp_all_rebuilt: bool,
                    },
                    quote! {
                        #[allow(dead_code, unused_variables)]
                        #[inline(never)]
                        pub(crate) fn checkpoint(&mut self, cp_ts: TimeStamp) {
                            self.cp_frames.push(runtime::UnaryRelCheckpointFrame {
                                cp_ts,
                                saved_present_len: self.present.len(),
                                saved_live_len: self.live_keys.len(),
                                saved_all_len: self.all.len(),
                                saved_last_mod: self.last_modified,
                                undo_vec_pos: self.cp_undo_vec.len(),
                                prev_all_rebuilt: self.cp_all_rebuilt,
                                max_sym: (#(self.#max_sym_fields,)*),
                                saved_live_keys: None,
                            });
                        }
                        #[allow(dead_code)]
                        #[inline(never)]
                        pub(crate) fn commit_checkpoint(&mut self) {
                            self.cp_frames.pop();
                            if self.cp_frames.is_empty() {
                                self.cp_undo_vec.clear();
                                self.cp_all_rebuilt = false;
                            }
                        }
                        #[allow(dead_code, unused_variables)]
                        #[cold]
                        #[inline(never)]
                        pub(crate) fn rollback(&mut self, _uf: &Unification) {
                            let Some(runtime::UnaryRelCheckpointFrame {
                                cp_ts,
                                saved_present_len,
                                saved_live_len,
                                saved_all_len,
                                saved_last_mod,
                                undo_vec_pos,
                                prev_all_rebuilt,
                                max_sym: (#(#max_sym_fields,)*),
                                saved_live_keys,
                            }) = self.cp_frames.pop()
                            else {
                                return;
                            };
                            let touched = self.cp_undo_vec.len() > undo_vec_pos
                                || self.all.len() != saved_all_len
                                || self.cp_all_rebuilt;
                            self.cp_undo_vec.rollback_into(&mut self.present, undo_vec_pos, saved_present_len);
                            if let Some(saved_live) = saved_live_keys {
                                self.live_keys = saved_live;
                            } else if self.live_keys.len() > saved_live_len {
                                self.live_keys.truncate(saved_live_len);
                            }
                            if self.cp_all_rebuilt {
                                self.all.clear();
                                for &x0 in &self.live_keys {
                                    let ts = self.present[x0.0 as usize];
                                    if ts.0 != 0 {
                                        self.all.push((x0, ts,));
                                    }
                                }
                                runtime::sort_by_ts(&mut self.all);
                            } else if self.all.len() > saved_all_len {
                                self.all.truncate(saved_all_len);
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
                            #(#reset_num_uprooted_cp)*
                            self.dirty = false;
                            self.all_needs_rebuild = false;
                            self.dirty_since_ts = TimeStamp(0);
                            #clear_pending_deletes
                            if touched {
                                #(self.#secondary_field_idents.invalidate();)*
                            }
                        }
                    },
                    quote! {
                        self.cp_frames.clear();
                        self.cp_undo_vec.clear();
                        self.cp_all_rebuilt = false;
                    },
                    quote! {
                        cp_frames: Vec::new(),
                        cp_undo_vec: runtime::VecUndoLog::default(),
                        cp_all_rebuilt: false,
                    },
                )
            }
            PrimaryKind::HashMapRel { .. } => (
                quote! {
                    #serde_skip
                    cp_frames: Vec<runtime::HashMapRelCheckpointFrame<(#(#max_sym_u32,)*)>>,
                    #serde_skip
                    cp_undo_map: runtime::MapUndoLog<(#(#col_ty,)*), TimeStamp>,
                    #serde_skip
                    cp_all_rebuilt: bool,
                },
                quote! {
                    #[allow(dead_code, unused_variables)]
                    #[inline(never)]
                    pub(crate) fn checkpoint(&mut self, cp_ts: TimeStamp) {
                        self.cp_frames.push(runtime::HashMapRelCheckpointFrame {
                            cp_ts,
                            saved_all_len: self.all.len(),
                            saved_last_mod: self.last_modified,
                            undo_map_pos: self.cp_undo_map.len(),
                            prev_all_rebuilt: self.cp_all_rebuilt,
                            max_sym: (#(self.#max_sym_fields,)*),
                        });
                    }
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub(crate) fn commit_checkpoint(&mut self) {
                        self.cp_frames.pop();
                        if self.cp_frames.is_empty() {
                            self.cp_undo_map.clear();
                            self.cp_all_rebuilt = false;
                        }
                    }
                    #[allow(dead_code, unused_variables)]
                    #[cold]
                    #[inline(never)]
                    pub(crate) fn rollback(&mut self, _uf: &Unification) {
                        let Some(runtime::HashMapRelCheckpointFrame {
                            cp_ts,
                            saved_all_len,
                            saved_last_mod,
                            undo_map_pos,
                            prev_all_rebuilt,
                            max_sym: (#(#max_sym_fields,)*),
                        }) = self.cp_frames.pop()
                        else {
                            return;
                        };
                        let touched = self.cp_undo_map.len() > undo_map_pos
                            || self.all.len() != saved_all_len
                            || self.cp_all_rebuilt;
                        self.cp_undo_map.rollback_into(&mut self.primary_set, undo_map_pos);
                        if self.cp_all_rebuilt {
                            self.all.clear();
                            for (&(#(#all_cols,)*), &ts) in self.primary_set.iter() {
                                self.all.push((#(#all_cols,)* ts,));
                            }
                            runtime::sort_by_ts(&mut self.all);
                        } else if self.all.len() > saved_all_len {
                            self.all.truncate(saved_all_len);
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
                        #(#reset_num_uprooted_cp)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        self.dirty_since_ts = TimeStamp(0);
                        #clear_pending_deletes
                        if touched {
                            #(self.#secondary_field_idents.invalidate();)*
                        }
                    }
                },
                quote! {
                    self.cp_frames.clear();
                    self.cp_undo_map.clear();
                    self.cp_all_rebuilt = false;
                },
                quote! {
                    cp_frames: Vec::new(),
                    cp_undo_map: runtime::MapUndoLog::default(),
                    cp_all_rebuilt: false,
                },
            ),
        }
    } else {
        (quote! {}, quote! {}, quote! {}, quote! {})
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
            #best_child_parents_field
            #(#secondary_fields)*
            #subsume_field
            #delete_field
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
            #cp_fields
        }
        #[allow(unreachable_pub)]
        impl #rel_ty {
            #relation_extras
            #aggregate_source_method
            #for_each_enode_method
            #query_functions
        }
    };

    let relation_trait_impl = codegen_relation_trait_impl(
        cfg,
        quote! {
            self.new.clear();
            self.all.clear();
            self.last_modified = TimeStamp(0);
            #primary_clear
            #best_child_parents_clear
            #(self.#secondary_field_idents.clear();)*
            #clear_pending_subsumes
            #clear_pending_deletes
            #clear_analysis_target
            #clear_analysis_source
            #best_dirty_clear
            #clear_aggregate_source
            #(self.#uf_num_uprooted_at_latest_retain = 0;)*
            #(self.#max_sym_fields = 0;)*
            self.dirty = false;
            self.all_needs_rebuild = false;
            self.dirty_since_ts = TimeStamp(0);
            #cp_clear
        },
        quote! {
            self.new.clear();
            #clear_analysis_target
            #clear_analysis_source
            self.all_needs_rebuild = false;
        },
        update_impl,
        extract_impl,
    );

    let heavy_impls = quote! {
        impl Clone for #rel_ty {
            #[inline(never)]
            fn clone(&self) -> Self {
                Self {
                    new: self.new.clone(),
                    all: self.all.clone(),
                    last_modified: self.last_modified,
                    #primary_clone
                    #best_child_parents_clone
                    #(#secondary_field_idents: self.#secondary_field_idents.clone(),)*
                    #clone_pending_subsumes
                    #clone_pending_deletes
                    #clone_analysis_target
                    #clone_analysis_source
                    #best_dirty_clone
                    #clone_aggregate_source
                    #(#uf_num_uprooted_at_latest_retain: self.#uf_num_uprooted_at_latest_retain,)*
                    #(#max_sym_fields: self.#max_sym_fields,)*
                    dirty: self.dirty,
                    all_needs_rebuild: self.all_needs_rebuild,
                    dirty_since_ts: self.dirty_since_ts,
                    #cp_clone
                }
            }
        }
        #relation_trait_impl
        #[allow(unreachable_pub)]
        impl #rel_ty {
            #cp_methods
            #subsume_method
            #delete_method
            #aggregate_target_method
            #secondary_deferred_methods
        }
    };

    (primary_def, heavy_impls)
}

fn codegen_serialize(
    rel: &RelationData,
    theory: &Theory,
    index_to_info: &TVec<IndexId, IndexInfo>,
    primary: PrimaryKind<'_>,
    can_subsume: bool,
    extractable: bool,
) -> (TokenStream, TokenStream) {
    if !extractable {
        return (quote!(), quote!());
    }
    let is_symbolic = |x: ColumnId| theory.types[rel.columns[x]].kind == TypeKind::Symbolic;
    let rel_ty = ident::rel_enode_ty(rel);

    let (entry_pat, skip_subsumed) = if can_subsume {
        (
            quote! { (value, _timestamp, subsumed,) },
            quote! { if subsumed { continue; } },
        )
    } else {
        (quote! { (value, _timestamp,) }, quote! {})
    };

    match primary {
        PrimaryKind::UnaryFd {
            val_is_symbolic: true,
            ..
        } => {
            let out_type = &theory.types[rel.columns[ColumnId(1)]];
            let out_ty = ident::type_ty(out_type);
            let sort_enode_ty = ident::sort_enode_ty(out_type);
            (
                quote! {
                    fn serialize(&self, out: &mut Vec<(Self::Enode, Self::Eclass)>) {
                        for &x0 in &self.live_keys {
                            if let Some(#entry_pat) = self.fd_vec[x0.0 as usize] {
                                #skip_subsumed
                                out.push((Enode::#rel_ty(x0.into()), value.into()));
                            }
                        }
                    }
                },
                quote! {
                    #[allow(dead_code)]
                    pub fn for_each_enode(&self, mut f: impl FnMut(#out_ty, #sort_enode_ty)) {
                        for &x0 in &self.live_keys {
                            if let Some(#entry_pat) = self.fd_vec[x0.0 as usize] {
                                #skip_subsumed
                                f(value, #sort_enode_ty::#rel_ty(x0));
                            }
                        }
                    }
                    #[allow(dead_code)]
                    pub fn for_each_enode_since(
                        &self,
                        since: TimeStamp,
                        latest_timestamp: TimeStamp,
                        mut f: impl FnMut(#out_ty, #sort_enode_ty),
                    ) {
                        for (x0, value,) in self.iter_since(since, latest_timestamp) {
                            f(value, #sort_enode_ty::#rel_ty(x0));
                        }
                    }
                },
            )
        }
        PrimaryKind::HashMapFd {
            primary_index,
            key_columns,
            value_columns,
            ..
        } if value_columns.len() == 1 => {
            let out_col = *value_columns.keys().next().unwrap();
            if !is_symbolic(out_col) {
                return (quote!(), quote!());
            }
            let out_type = &theory.types[rel.columns[out_col]];
            let out_ty = ident::type_ty(out_type);
            let sort_enode_ty = ident::sort_enode_ty(out_type);
            let index_ident = ident::index_field(&index_to_info[primary_index]);
            let key_idents = key_columns.iter().copied().map(ident::column).collect_vec();
            (
                quote! {
                    fn serialize(&self, out: &mut Vec<(Self::Enode, Self::Eclass)>) {
                        for (&(#(#key_idents,)*), &#entry_pat) in self.#index_ident.iter() {
                            #skip_subsumed
                            out.push((Enode::#rel_ty(#(#key_idents.into(),)*), value.into()));
                        }
                    }
                },
                quote! {
                    #[allow(dead_code)]
                    pub fn for_each_enode(&self, mut f: impl FnMut(#out_ty, #sort_enode_ty)) {
                        for (&(#(#key_idents,)*), &#entry_pat) in self.#index_ident.iter() {
                            #skip_subsumed
                            f(value, #sort_enode_ty::#rel_ty(#(#key_idents,)*));
                        }
                    }
                    #[allow(dead_code)]
                    pub fn for_each_enode_since(
                        &self,
                        since: TimeStamp,
                        latest_timestamp: TimeStamp,
                        mut f: impl FnMut(#out_ty, #sort_enode_ty),
                    ) {
                        for (#(#key_idents,)* value,) in self.iter_since(since, latest_timestamp) {
                            f(value, #sort_enode_ty::#rel_ty(#(#key_idents,)*));
                        }
                    }
                },
            )
        }
        _ => (quote!(), quote!()),
    }
}

fn codegen_update_dispatch(
    cfg: &TableConfig<'_>,
    primary: PrimaryKind<'_>,
    secondary_field_idents: &[Ident],
    secondary_deferred_fns: &[Ident],
    secondary_catchup_fns: &[Ident],
    secondary_apply_diff_fns: &[Ident],
) -> (
    TokenStream,
    TokenStream,
    TokenStream,
    TokenStream,
    TokenStream,
    TokenStream,
) {
    let rel = cfg.rel;
    let theory = cfg.theory;
    let ctx_ty = &cfg.ctx_ty;
    let columns = rel.columns.enumerate().map(ident::column).collect_vec();
    let cols_find = rel
        .columns
        .enumerate()
        .map(|c| find_col_expr(rel, theory, c))
        .collect_vec();
    let reset_num_uprooted: TokenStream = rel
        .columns
        .iter()
        .unique()
        .filter_map(|ty| {
            let type_ = &theory.types[ty];
            (type_.kind == TypeKind::Symbolic).then(|| {
                let latest = ident::type_num_uprooted_at_latest_retain(type_);
                quote! { self.#latest = 0; }
            })
        })
        .collect();
    let sort_new_impl = if rel.can_radix_sort_new(&theory.types) {
        quote! { runtime::sort_rows(&mut self.new); }
    } else {
        quote! { self.new.sort_unstable(); }
    };
    let debug_invariants = quote! {
        if runtime::DEBUG_INVARIANTS {
            self.new.iter().for_each(|&(#(#columns,)*)| {
                assert_eq!((#(#columns,)*), (#(#cols_find,)*), "new is canonical");
            });
            let mut new_chk = self.new.clone();
            new_chk.sort();
            new_chk.dedup();
            assert_eq!(new_chk.len(), self.new.len(), "new only has unique elements");
            self.all.iter().for_each(|&(#(#columns,)* _timestamp)| {
                assert_eq!((#(#columns,)*), (#(#cols_find,)*), "all is canonical");
            });
            let mut all_chk: Vec<_> = self.all.iter().map(|&(#(#columns,)* _timestamp)| (#(#columns,)*)).collect();
            all_chk.sort();
            all_chk.dedup();
            assert_eq!(all_chk.len(), self.all.len(), "all only has unique elements");
            assert!(self.all.is_sorted_by_key(|&(#(#columns,)* ts,)| ts.0), "all is sorted by timestamp");
        }
    };
    let (no_fresh_uprooted, update_num_uprooted): (Vec<_>, Vec<_>) = rel
        .columns
        .iter()
        .unique()
        .filter_map(|ty| {
            let type_ = &theory.types[ty];
            (type_.kind == TypeKind::Symbolic).then(|| {
                let latest = ident::type_num_uprooted_at_latest_retain(type_);
                let uf = ident::type_uf(type_);
                let max_sym = format_ident!("max_sym_{}_plus1", uf);
                (
                    quote!((self.#latest == uf.#uf.num_uprooted() || uf.#uf.min_uprooted() >= self.#max_sym)),
                    quote!(self.#latest = uf.#uf.num_uprooted();),
                )
            })
        })
        .collect();
    let no_fresh_uprooted = no_fresh_uprooted
        .into_iter()
        .reduce(|a, b| quote! { #a && #b })
        .unwrap_or(quote! { true });

    let uctx = StdUpdateCtx {
        columns,
        cols_find,
        reset_num_uprooted,
        sort_new_impl,
        debug_invariants,
        no_fresh_uprooted: no_fresh_uprooted.clone(),
        update_num_uprooted,
        secondary_field_idents,
        secondary_catchup_fns,
        secondary_apply_diff_fns,
    };

    let out = match primary {
        PrimaryKind::UnaryFd {
            merge,
            val_is_symbolic,
            ..
        } => std_unary_fd::codegen_update(cfg, &uctx, merge, val_is_symbolic),
        PrimaryKind::HashMapFd {
            primary_index,
            key_columns,
            value_columns,
            has_symbolic,
        } => std_hashmap_fd::codegen_update(
            cfg,
            &uctx,
            primary_index,
            key_columns,
            value_columns,
            has_symbolic,
        ),
        PrimaryKind::UnaryRel { .. } => std_rel::codegen_unary_rel_update(cfg, &uctx),
        PrimaryKind::HashMapRel { has_symbolic, .. } => {
            std_rel::codegen_hashmap_rel_update(cfg, &uctx, has_symbolic)
        }
    };

    let update_begin_impl = out.update_begin;
    let update_impl = out.update;
    let update_finalize_impl = out.update_finalize;
    let agg_src_reset = if cfg.is_aggregate_source {
        quote! { self.agg_changed = false; }
    } else {
        quote! {}
    };
    let agg_src_mark = if cfg.is_aggregate_source {
        quote! { self.agg_changed = true; }
    } else {
        quote! {}
    };
    let update_methods = if cfg.is_aggregate_target {
        quote! {
            #[allow(unused_variables)]
            #[inline(never)]
            fn update_begin(&mut self, _insertions: &[Self::Row], _uf: &mut Unification, _ctx: &mut #ctx_ty, _latest_timestamp: TimeStamp) {}
            #[allow(unused_variables)]
            #[inline(never)]
            fn update(&mut self, _insertions: &mut Vec<Self::Row>, _uf: &mut Unification, _ctx: &mut #ctx_ty, _latest_timestamp: TimeStamp) -> bool {
                false
            }
            #[allow(unused_variables)]
            #[inline(never)]
            fn update_finalize(&mut self, insertions: &mut Vec<Self::Row>, _uf: &mut Unification, _ctx: &mut #ctx_ty, _latest_timestamp: TimeStamp) {
                #agg_src_reset
                insertions.clear();
            }
            #[inline(never)]
            fn deferred_update(&mut self) {
                #(self.#secondary_deferred_fns();)*
            }
        }
    } else {
        quote! {
            #[allow(unreachable_code, unused_variables, clippy::panic, clippy::unwrap_used)]
            #[inline(never)]
            fn update_begin(&mut self, insertions: &[Self::Row], uf: &mut Unification, ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) {
                #update_begin_impl
            }
            #[allow(unused_variables, clippy::unwrap_used)]
            #[inline(never)]
            fn update(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) -> bool {
                #update_impl
            }
            #[allow(unused_variables, clippy::unwrap_used)]
            #[inline(never)]
            fn update_finalize(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) {
                #agg_src_reset
                #update_finalize_impl
                #agg_src_mark
            }
            #[inline(never)]
            fn deferred_update(&mut self) {
                #(self.#secondary_deferred_fns();)*
            }
        }
    };

    (
        update_methods,
        out.subsume_field,
        out.subsume_method,
        out.delete_field,
        out.delete_method,
        out.relation_extras,
    )
}
