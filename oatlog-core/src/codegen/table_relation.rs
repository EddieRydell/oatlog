use crate::{
    codegen::{MultiUnzipVec as _, ident, query},
    frontend::primitive::PrimReturnKind,
    ids::{ColumnId, IndexId},
    lir::{IndexInfo, MergeTy, RelationData, RelationKind, Theory, TypeKind},
    typed_vec::TVec,
};
use itertools::Itertools as _;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum PrimaryKind<'a> {
    /// Single-column symbolic key `(S) -> V`: flat `Vec<Option<(V, TimeStamp[, bool])>>` + `live_keys`.
    UnarySymbolicFd {
        primary_index: IndexId,
        merge: &'a MergeTy,
        val_is_symbolic: bool,
    },
    /// General FD table backed by `HashMap<Key, (Val..., TimeStamp[, bool])>`.
    HashMapFd {
        primary_index: IndexId,
        key_columns: &'a BTreeSet<ColumnId>,
        value_columns: &'a BTreeMap<ColumnId, MergeTy>,
        has_symbolic: bool,
    },
    /// Single-column symbolic relation `(S)`: flat `Vec<TimeStamp>` + `live_keys`.
    UnarySymbolicRel { primary_index: IndexId },
    /// General non-FD relation backed by `HashMap<Row, TimeStamp>`.
    HashMapRel {
        primary_index: IndexId,
        has_symbolic: bool,
    },
}

fn classify_primary<'a>(
    rel: &RelationData,
    theory: &Theory,
    index_to_info: &'a TVec<IndexId, IndexInfo>,
) -> PrimaryKind<'a> {
    let is_symbolic = |x: ColumnId| theory.types[rel.columns[x]].kind == TypeKind::Symbolic;

    let mut fd_indexes = vec![];
    let mut non_fd_indexes = vec![];
    for (id, index) in index_to_info.iter_enumerate() {
        match index {
            IndexInfo::Fd {
                key_columns,
                value_columns,
                ..
            } => fd_indexes.push((id, key_columns, value_columns)),
            IndexInfo::NonFd {
                key_columns,
                value_columns,
            } => non_fd_indexes.push((id, key_columns, value_columns)),
        }
    }

    match fd_indexes.as_slice() {
        &[(primary_index, key_columns, value_columns)] => {
            if rel.columns.len() == 2
                && key_columns.len() == 1
                && key_columns.contains(&ColumnId(0))
                && value_columns.len() == 1
                && is_symbolic(ColumnId(0))
                && let Some(merge) = value_columns.get(&ColumnId(1))
            {
                return PrimaryKind::UnarySymbolicFd {
                    primary_index,
                    merge,
                    val_is_symbolic: is_symbolic(ColumnId(1)),
                };
            }
            let has_symbolic = key_columns
                .iter()
                .copied()
                .chain(value_columns.keys().copied())
                .any(is_symbolic);
            PrimaryKind::HashMapFd {
                primary_index,
                key_columns,
                value_columns,
                has_symbolic,
            }
        }
        [] => {
            let Some((primary_index, key_columns, _)) = non_fd_indexes
                .iter()
                .copied()
                .find(|&(_, _, value_columns)| value_columns.is_empty())
            else {
                panic!("if there is no FD index we need some \"all\" index");
            };
            if rel.columns.len() == 1 && is_symbolic(ColumnId(0)) {
                PrimaryKind::UnarySymbolicRel { primary_index }
            } else {
                PrimaryKind::HashMapRel {
                    primary_index,
                    has_symbolic: key_columns.iter().copied().any(is_symbolic),
                }
            }
        }
        [..] => panic!("TODO: implement multiple FD"),
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn codegen_table_relation(
    rel: &RelationData,
    theory: &Theory,
    index_to_info: &TVec<IndexId, IndexInfo>,
    can_subsume: bool,
    can_delete: bool,
    extractable: bool,
    is_analysis_target: bool,
    is_analysis_source: bool,
    is_aggregate_target: bool,
    is_aggregate_source: bool,
    is_best_source: bool,
    commutative: bool,
) -> TokenStream {
    assert!(matches!(rel.kind, RelationKind::Table { .. }));

    let rel_ty = ident::rel_ty(rel);
    let cost = u32::try_from(index_to_info.len() * rel.columns.len()).unwrap();
    let primary = classify_primary(rel, theory, index_to_info);
    if is_analysis_target {
        assert!(
            matches!(primary, PrimaryKind::UnarySymbolicFd { .. }),
            "analysis target must be a unary symbolic FD table"
        );
    }
    if is_analysis_source {
        assert!(
            matches!(
                primary,
                PrimaryKind::UnarySymbolicFd { .. } | PrimaryKind::HashMapFd { .. }
            ),
            "analysis source must be an FD table"
        );
    }
    let ctx_ty: TokenStream = match theory.context_ty {
        Some(path) => path.parse().unwrap(),
        None => quote! { () },
    };

    let col_ty = rel
        .columns
        .iter()
        .map(|ty| ident::type_ty(&theory.types[ty]))
        .collect_vec();
    let all_cols = rel.columns.enumerate().map(ident::column).collect_vec();

    // Secondary NonFd indexes (every NonFd index with non-empty value_columns).
    let secondary_non_fds: Vec<(
        IndexId,
        &BTreeSet<ColumnId>,
        &BTreeSet<ColumnId>,
        &IndexInfo,
    )> = index_to_info
        .iter_enumerate()
        .filter_map(|(id, info)| match info {
            IndexInfo::NonFd {
                key_columns,
                value_columns,
            } if !value_columns.is_empty() => Some((id, key_columns, value_columns, info)),
            _ => None,
        })
        .collect();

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
            let flag = ident::deferred_flag_index(info);
            quote! {
                #field: runtime::IndexedSortedList<(#(#key_ty,)*), (#(#val_ty,)* TimeStamp,)>,
                #flag: usize,
            }
        })
        .collect();

    let secondary_field_idents: Vec<_> = secondary_non_fds
        .iter()
        .map(|(_, _, _, info)| ident::index_field(info))
        .collect();
    let secondary_deferred_flags: Vec<_> = secondary_non_fds
        .iter()
        .map(|(_, _, _, info)| ident::deferred_flag_index(info))
        .collect();
    let secondary_deferred_fns: Vec<_> = secondary_non_fds
        .iter()
        .map(|(_, _, _, info)| ident::deferred_update_index(info))
        .collect();

    let serde_map = crate::codegen::serde_map_attr();
    let primary_fields = match primary {
        PrimaryKind::UnarySymbolicFd { .. } => {
            let k_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
            let v_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(1)]]);
            if can_subsume {
                quote! {
                    fd_vec: Vec<Option<(#v_ty, TimeStamp, bool,)>>,
                    live_keys: Vec<#k_ty>,
                }
            } else {
                quote! {
                    fd_vec: Vec<Option<(#v_ty, TimeStamp,)>>,
                    live_keys: Vec<#k_ty>,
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
        PrimaryKind::UnarySymbolicRel { .. } => {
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
        PrimaryKind::UnarySymbolicFd { .. } => quote! {
            fd_vec: self.fd_vec.clone(),
            live_keys: self.live_keys.clone(),
        },
        PrimaryKind::HashMapFd { primary_index, .. } => {
            let field = ident::index_field(&index_to_info[primary_index]);
            quote! { #field: self.#field.clone(), }
        }
        PrimaryKind::UnarySymbolicRel { .. } => quote! {
            present: self.present.clone(),
            live_keys: self.live_keys.clone(),
        },
        PrimaryKind::HashMapRel { .. } => quote! {
            primary_set: self.primary_set.clone(),
        },
    };

    let primary_clear = match primary {
        PrimaryKind::UnarySymbolicFd { .. } => quote! {
            self.fd_vec.clear();
            self.live_keys.clear();
        },
        PrimaryKind::HashMapFd { primary_index, .. } => {
            let field = ident::index_field(&index_to_info[primary_index]);
            quote! { self.#field.clear(); }
        }
        PrimaryKind::UnarySymbolicRel { .. } => quote! {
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
            codegen_secondary_deferred_method(rel, key_columns, value_columns, info, commutative)
        })
        .collect();

    let serde_skip = crate::codegen::serde_skip();
    let (best_child_parents_field, best_child_parents_clone, best_child_parents_clear) =
        if is_best_source {
            match primary {
                PrimaryKind::UnarySymbolicFd {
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
                    )
                }
                _ => (quote! {}, quote! {}, quote! {}),
            }
        } else {
            (quote! {}, quote! {}, quote! {})
        };
    let (best_dirty_field, best_dirty_clone, best_dirty_clear) = if is_best_source
        && (can_subsume || can_delete)
    {
        match primary {
            PrimaryKind::UnarySymbolicFd {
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
        codegen_update_and_extras(
            rel,
            theory,
            index_to_info,
            primary,
            can_subsume,
            can_delete,
            is_analysis_target,
            is_analysis_source,
            is_aggregate_target,
            is_aggregate_source,
            is_best_source,
            commutative,
            &ctx_ty,
            &secondary_deferred_flags,
            &secondary_deferred_fns,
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
            PrimaryKind::UnarySymbolicRel { .. } | PrimaryKind::HashMapRel { .. }
        ) {
        (
            quote! { self.pending_deletes.clear(); },
            quote! { pending_deletes: self.pending_deletes.clone(), },
        )
    } else {
        (quote! {}, quote! {})
    };

    let serde_attr = crate::codegen::serde_derive();

    let (analysis_target_field, clear_analysis_target, clone_analysis_target) =
        if is_analysis_target {
            let k_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
            (
                quote! {
                    #serde_skip
                    pub(crate) tightened_keys: Vec<#k_ty>,
                },
                quote! { self.tightened_keys.clear(); },
                quote! { tightened_keys: self.tightened_keys.clone(), },
            )
        } else {
            (quote! {}, quote! {}, quote! {})
        };

    let (analysis_source_field, clear_analysis_source, clone_analysis_source) =
        if is_analysis_source {
            (
                quote! {
                    #serde_skip
                    pub(crate) analysis_new: Vec<<Self as Relation>::Row>,
                },
                quote! { self.analysis_new.clear(); },
                quote! { analysis_new: self.analysis_new.clone(), },
            )
        } else {
            (quote! {}, quote! {}, quote! {})
        };

    let (aggregate_source_field, clear_aggregate_source, clone_aggregate_source) =
        if is_aggregate_source {
            (
                quote! {
                    #serde_skip
                    agg_changed: bool,
                },
                quote! { self.agg_changed = false; },
                quote! { agg_changed: self.agg_changed, },
            )
        } else {
            (quote! {}, quote! {}, quote! {})
        };

    let aggregate_source_method = if is_aggregate_source {
        quote! {
            #[allow(dead_code)]
            #[inline]
            pub(crate) fn changed_last_tick(&self) -> bool {
                self.agg_changed
            }
        }
    } else {
        quote! {}
    };

    let aggregate_target_method = if is_aggregate_target {
        let set_agg_changed = if is_aggregate_source {
            quote! { self.agg_changed = __changed; }
        } else {
            quote! {}
        };
        match primary {
            PrimaryKind::UnarySymbolicFd { .. } => {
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
                quote! {
                    #[allow(dead_code, clippy::unwrap_used)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        self.cp_touch();
                        let old_live = std::mem::take(&mut self.live_keys);
                        let mut old_map: runtime::HashMap<#k_ty, (#v_ty, TimeStamp)> =
                            runtime::HashMap::with_capacity_and_hasher(old_live.len(), Default::default());
                        for k in old_live {
                            if let Some((v, ts)) = #read_old {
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
                                self.fd_vec[idx] = #new_entry;
                                self.new.push((k, v));
                            }
                            self.live_keys.push(k);
                        }
                        if !old_map.is_empty() {
                            __changed = true;
                        }
                        if __changed {
                            self.all.clear();
                            for &k in &self.live_keys {
                                #read_rebuild
                                self.all.push((k, v, ts,));
                            }
                            self.new.sort_unstable();
                            self.all.sort_unstable_by_key(|&(_, _, ts,)| ts.0);
                            self.last_modified = latest_timestamp;
                            #(self.#secondary_deferred_flags = usize::MAX;)*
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
                quote! {
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        self.cp_touch();
                        let mut old_map = std::mem::take(&mut self.#field_ident);
                        self.new.clear();
                        let mut __changed = false;
                        for (#(#all_cols,)*) in rows {
                            let key = (#(#key_idents,)*);
                            if let Some(#old_pat) = old_map.remove(&key)
                                && (#(#old_val_idents,)*) == (#(#val_idents,)*)
                            {
                                self.#field_ident.insert(key, #old_entry);
                            } else {
                                __changed = true;
                                self.#field_ident.insert(key, #new_entry);
                                self.new.push((#(#all_cols,)*));
                            }
                        }
                        if !old_map.is_empty() {
                            __changed = true;
                        }
                        if __changed {
                            self.all.clear();
                            for (&(#(#key_idents,)*), &#rebuild_pat) in self.#field_ident.iter() {
                                self.all.push((#(#all_cols,)* ts,));
                            }
                            self.new.sort_unstable();
                            self.all.sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                            self.last_modified = latest_timestamp;
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                        #set_agg_changed
                        __changed
                    }
                }
            }
            PrimaryKind::UnarySymbolicRel { .. } => {
                let k_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
                let k_uf = ident::type_uf(&theory.types[rel.columns[ColumnId(0)]]);
                let k_max_sym = format_ident!("max_sym_{}_plus1", k_uf);
                quote! {
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        self.cp_touch();
                        let old_live = std::mem::take(&mut self.live_keys);
                        let mut old_map: runtime::HashMap<#k_ty, TimeStamp> =
                            runtime::HashMap::with_capacity_and_hasher(old_live.len(), Default::default());
                        for k in old_live {
                            let ts = self.present[k.0 as usize];
                            self.present[k.0 as usize] = TimeStamp(0);
                            if ts.0 != 0 {
                                old_map.insert(k, ts);
                            }
                        }
                        self.new.clear();
                        let mut __changed = false;
                        for (k,) in rows {
                            let idx = k.0 as usize;
                            if idx >= self.present.len() {
                                self.present.resize(idx + 1, TimeStamp(0));
                            }
                            if let Some(old_ts) = old_map.remove(&k) {
                                self.present[idx] = old_ts;
                            } else {
                                __changed = true;
                                self.present[idx] = latest_timestamp;
                                self.new.push((k,));
                            }
                            self.live_keys.push(k);
                        }
                        if !old_map.is_empty() {
                            __changed = true;
                        }
                        if __changed {
                            self.all.clear();
                            for &k in &self.live_keys {
                                let ts = self.present[k.0 as usize];
                                self.all.push((k, ts,));
                            }
                            self.new.sort_unstable();
                            self.all.sort_unstable_by_key(|&(_, ts,)| ts.0);
                            self.last_modified = latest_timestamp;
                            #(self.#secondary_deferred_flags = usize::MAX;)*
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
                        if !removed.is_empty() || !added.is_empty() {
                            self.cp_touch();
                        }
                        let has_uproots = uf.#k_uf.num_uprooted() > 0 && uf.#k_uf.min_uprooted() < self.#k_max_sym;
                        if removed.is_empty() && added.is_empty() && !has_uproots {
                            return false;
                        }
                        self.new.clear();
                        let mut __any_removed = false;
                        for &(x0,) in removed {
                            let k = x0;
                            if let Some(slot) = self.present.get_mut(k.0 as usize) && slot.0 != 0 {
                                *slot = TimeStamp(0);
                                __any_removed = true;
                            } else {
                                let kr = uf.#k_uf.find(x0);
                                if let Some(slot) = self.present.get_mut(kr.0 as usize) && slot.0 != 0 {
                                    *slot = TimeStamp(0);
                                    __any_removed = true;
                                }
                            }
                        }
                        let mut __uprooted = Vec::new();
                        if has_uproots {
                            self.live_keys.retain(|&x0| {
                                if self.present[x0.0 as usize].0 == 0 {
                                    return false;
                                }
                                let mut x0_cur = x0;
                                if uf.#k_uf.is_root_mut(&mut x0_cur) {
                                    true
                                } else {
                                    self.present[x0.0 as usize] = TimeStamp(0);
                                    __uprooted.push((x0_cur,));
                                    __any_removed = true;
                                    false
                                }
                            });
                        } else if __any_removed {
                            self.live_keys.retain(|&k| self.present[k.0 as usize].0 != 0);
                        }
                        for (x0,) in __uprooted.into_iter().chain(added.iter().copied()) {
                            let k = uf.#k_uf.find(x0);
                            let idx = k.0 as usize;
                            if idx >= self.present.len() {
                                self.present.resize(idx + 1, TimeStamp(0));
                            }
                            if self.present[idx].0 == 0 {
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
                            self.all.clear();
                            for &k in &self.live_keys {
                                let ts = self.present[k.0 as usize];
                                self.all.push((k, ts,));
                            }
                            self.all.sort_unstable_by_key(|&(_, ts,)| ts.0);
                            self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, ts,)| ts);
                            #(self.#secondary_deferred_flags = usize::MAX;)*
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
                quote! {
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        self.cp_touch();
                        let mut old_set = std::mem::take(&mut self.primary_set);
                        self.new.clear();
                        let mut __changed = false;
                        for row in rows {
                            if let Some(old_ts) = old_set.remove(&row) {
                                self.primary_set.insert(row, old_ts);
                            } else {
                                __changed = true;
                                self.primary_set.insert(row, latest_timestamp);
                                self.new.push(row);
                            }
                        }
                        if !old_set.is_empty() {
                            __changed = true;
                        }
                        if __changed {
                            self.all.clear();
                            for (&(#(#all_cols,)*), &ts) in self.primary_set.iter() {
                                self.all.push((#(#all_cols,)* ts,));
                            }
                            self.new.sort_unstable();
                            self.all.sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                            self.last_modified = latest_timestamp;
                            #(self.#secondary_deferred_flags = usize::MAX;)*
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
                        self.cp_touch();
                        self.new.clear();
                        let mut __any_removed = false;
                        for &(#(#all_cols,)*) in removed {
                            if self.primary_set.remove(&(#(#all_cols,)*)).is_some() {
                                __any_removed = true;
                            } else {
                                let canon = (#(#cols_find_best,)*);
                                if self.primary_set.remove(&canon).is_some() {
                                    __any_removed = true;
                                }
                            }
                        }
                        let mut __uprooted = Vec::new();
                        if has_uproots {
                            self.primary_set.retain(|&(#(#all_cols,)*), _| {
                                let canon = (#(#cols_find_best,)*);
                                if canon == (#(#all_cols,)*) {
                                    true
                                } else {
                                    __uprooted.push(canon);
                                    __any_removed = true;
                                    false
                                }
                            });
                        }
                        for (#(#all_cols,)*) in __uprooted.into_iter().chain(added.iter().copied()) {
                            let canon = (#(#cols_find_best,)*);
                            if let runtime::HashMapEntry::Vacant(entry) = self.primary_set.entry(canon) {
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
                            self.all.clear();
                            for (&(#(#all_cols,)*), &ts) in self.primary_set.iter() {
                                self.all.push((#(#all_cols,)* ts,));
                            }
                            self.all.sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                            self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#all_cols,)* ts,)| ts);
                            #(self.#secondary_deferred_flags = usize::MAX;)*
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
            cp_snapshots: Vec<Option<Box<Self>>>,
        }
        #[allow(unreachable_pub)]
        impl #rel_ty {
            #[allow(dead_code, unused_variables)]
            #[inline]
            pub(crate) fn checkpoint(&mut self, _cp_ts: TimeStamp) {
                self.cp_snapshots.push(None);
            }
            #[allow(dead_code)]
            #[inline]
            pub(crate) fn commit_checkpoint(&mut self) {
                self.cp_snapshots.pop();
            }
            #[allow(dead_code, unused_variables)]
            #[inline(never)]
            pub(crate) fn rollback(&mut self, _uf: &Unification) {
                if let Some(slot) = self.cp_snapshots.pop() {
                    if let Some(saved) = slot {
                        let stack = std::mem::take(&mut self.cp_snapshots);
                        *self = *saved;
                        self.cp_snapshots = stack;
                    }
                }
            }
            #[allow(dead_code)]
            #[inline]
            fn cp_touch(&mut self) {
                if matches!(self.cp_snapshots.last(), Some(None)) {
                    let mut snap = self.clone();
                    snap.cp_snapshots.clear();
                    if let Some(slot) = self.cp_snapshots.last_mut() {
                        *slot = Some(Box::new(snap));
                    }
                }
            }
            #subsume_method
            #delete_method
            #relation_extras
            #aggregate_source_method
            #aggregate_target_method
            #for_each_enode_method
            #query_functions
        }
    };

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
                    #(#secondary_deferred_flags: self.#secondary_deferred_flags,)*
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
                    cp_snapshots: Vec::new(),
                }
            }
        }
        impl Relation for #rel_ty {
            type Row = (#(#col_ty,)*);
            type Unification = Unification;
            type Context = #ctx_ty;
            type Enode = Enode;
            type Eclass = Eclass;

            const COST: u32 = #cost;

            fn new() -> Self {
                Self::default()
            }
            #[inline(never)]
            fn clear(&mut self) {
                self.new.clear();
                self.all.clear();
                self.last_modified = TimeStamp(0);
                #primary_clear
                #best_child_parents_clear
                #(self.#secondary_field_idents.clear();)*
                #(self.#secondary_deferred_flags = 0;)*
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
                self.cp_snapshots.clear();
            }
            #[inline(never)]
            fn release(&mut self) {
                *self = Self::default();
            }
            fn has_new(&self) -> bool {
                !self.new.is_empty()
            }
            fn last_modified(&self) -> TimeStamp {
                self.last_modified
            }
            fn clear_new(&mut self) {
                self.new.clear();
                #clear_analysis_target
                #clear_analysis_source
                self.all_needs_rebuild = false;
            }
            fn iter_new(&self) -> impl '_ + Iterator<Item = Self::Row> {
                self.new.iter().copied()
            }
            fn iter_all(&self) -> impl '_ + Iterator<Item = Self::Row> {
                self.all
                    .iter()
                    .copied()
                    .map(|(#(#all_cols,)* _timestamp,)| (#(#all_cols,)*))
            }
            fn iter_since(
                &self,
                since: TimeStamp,
                latest_timestamp: TimeStamp,
            ) -> impl '_ + Iterator<Item = Self::Row> {
                let empty = since >= latest_timestamp;
                let fast = !empty && since.0.checked_add(1) == Some(latest_timestamp.0);
                let fast_iter = fast.then(|| self.new.iter().copied()).into_iter().flatten();
                let slow_iter = (!empty && !fast)
                    .then(|| {
                        let start = self
                            .all
                            .partition_point(|&(#(#all_cols,)* ts,)| ts <= since);
                        self.all[start..]
                            .iter()
                            .copied()
                            .map(|(#(#all_cols,)* _ts,)| (#(#all_cols,)*))
                    })
                    .into_iter()
                    .flatten();
                fast_iter.chain(slow_iter)
            }
            fn len(&self) -> usize {
                self.all.len()
            }
            #update_impl
            #extract_impl
        }
        #[allow(unreachable_pub)]
        impl #rel_ty {
            #secondary_deferred_methods
        }
    };

    quote! {
        #primary_def
        #heavy_impls
    }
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

    match primary {
        PrimaryKind::UnarySymbolicFd {
            val_is_symbolic: true,
            ..
        } => {
            let out_type = &theory.types[rel.columns[ColumnId(1)]];
            let out_ty = ident::type_ty(out_type);
            let sort_enode_ty = ident::sort_enode_ty(out_type);
            if can_subsume {
                (
                    quote! {
                        fn serialize(&self, out: &mut Vec<(Self::Enode, Self::Eclass)>) {
                            for &x0 in &self.live_keys {
                                if let Some((value, _timestamp, subsumed,)) = self.fd_vec[x0.0 as usize] {
                                    if !subsumed {
                                        out.push((Enode::#rel_ty(x0.into()), value.into()));
                                    }
                                }
                            }
                        }
                    },
                    quote! {
                        #[allow(dead_code)]
                        pub fn for_each_enode(&self, mut f: impl FnMut(#out_ty, #sort_enode_ty)) {
                            for &x0 in &self.live_keys {
                                if let Some((value, _timestamp, subsumed,)) = self.fd_vec[x0.0 as usize] {
                                    if !subsumed {
                                        f(value, #sort_enode_ty::#rel_ty(x0));
                                    }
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
            } else {
                (
                    quote! {
                        fn serialize(&self, out: &mut Vec<(Self::Enode, Self::Eclass)>) {
                            for &x0 in &self.live_keys {
                                if let Some((value, _timestamp,)) = self.fd_vec[x0.0 as usize] {
                                    out.push((Enode::#rel_ty(x0.into()), value.into()));
                                }
                            }
                        }
                    },
                    quote! {
                        #[allow(dead_code)]
                        pub fn for_each_enode(&self, mut f: impl FnMut(#out_ty, #sort_enode_ty)) {
                            for &x0 in &self.live_keys {
                                if let Some((value, _timestamp,)) = self.fd_vec[x0.0 as usize] {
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
            if can_subsume {
                (
                    quote! {
                        fn serialize(&self, out: &mut Vec<(Self::Enode, Self::Eclass)>) {
                            for (&(#(#key_idents,)*), &(value, _timestamp, subsumed,)) in self.#index_ident.iter() {
                                if !subsumed {
                                    out.push((Enode::#rel_ty(#(#key_idents.into(),)*), value.into()));
                                }
                            }
                        }
                    },
                    quote! {
                        #[allow(dead_code)]
                        pub fn for_each_enode(&self, mut f: impl FnMut(#out_ty, #sort_enode_ty)) {
                            for (&(#(#key_idents,)*), &(value, _timestamp, subsumed,)) in self.#index_ident.iter() {
                                if !subsumed {
                                    f(value, #sort_enode_ty::#rel_ty(#(#key_idents,)*));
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
                            for (#(#key_idents,)* value,) in self.iter_since(since, latest_timestamp) {
                                f(value, #sort_enode_ty::#rel_ty(#(#key_idents,)*));
                            }
                        }
                    },
                )
            } else {
                (
                    quote! {
                        fn serialize(&self, out: &mut Vec<(Self::Enode, Self::Eclass)>) {
                            for (&(#(#key_idents,)*), &(value, _timestamp,)) in self.#index_ident.iter() {
                                out.push((Enode::#rel_ty(#(#key_idents.into(),)*), value.into()));
                            }
                        }
                    },
                    quote! {
                        #[allow(dead_code)]
                        pub fn for_each_enode(&self, mut f: impl FnMut(#out_ty, #sort_enode_ty)) {
                            for (&(#(#key_idents,)*), &(value, _timestamp,)) in self.#index_ident.iter() {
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
        }
        _ => (quote!(), quote!()),
    }
}

fn codegen_secondary_deferred_method(
    rel: &RelationData,
    key_columns: &BTreeSet<ColumnId>,
    value_columns: &BTreeSet<ColumnId>,
    info: &IndexInfo,
    commutative: bool,
) -> TokenStream {
    let key_ident = key_columns.iter().copied().map(ident::column).collect_vec();
    let value_ident = value_columns
        .iter()
        .copied()
        .map(ident::column)
        .collect_vec();
    let columns = rel.columns.enumerate().map(ident::column).collect_vec();

    let field = ident::index_field(info);
    let flag = ident::deferred_flag_index(info);
    let fn_ident = ident::deferred_update_index(info);
    let slow_fn_ident = format_ident!("{fn_ident}_rebuild");

    let sym_single_col = commutative
        && rel.columns.len() == 3
        && key_columns.len() == 1
        && (key_columns.contains(&ColumnId(0)) || key_columns.contains(&ColumnId(1)));
    if sym_single_col {
        return quote! {
            #[allow(dead_code)]
            #[inline]
            pub(crate) fn #fn_ident(&mut self) {
                if self.#flag != self.all.len() {
                    self.#slow_fn_ident();
                }
            }
            #[allow(dead_code)]
            #[inline(never)]
            fn #slow_fn_ident(&mut self) {
                let start = if self.#flag == usize::MAX {
                    self.#field.clear();
                    0
                } else {
                    self.#flag
                };
                self.#flag = self.all.len();
                for &(x0, x1, x2, timestamp,) in &self.all[start..] {
                    self.#field.push((#(#key_ident,)*), (#(#value_ident,)* timestamp,));
                    if x0 != x1 {
                        let (x0, x1) = (x1, x0);
                        self.#field.push((#(#key_ident,)*), (#(#value_ident,)* timestamp,));
                    }
                }
            }
        };
    }

    quote! {
        #[allow(dead_code)]
        #[inline]
        pub(crate) fn #fn_ident(&mut self) {
            if self.#flag != self.all.len() {
                self.#slow_fn_ident();
            }
        }
        #[allow(dead_code)]
        #[inline(never)]
        fn #slow_fn_ident(&mut self) {
            let start = if self.#flag == usize::MAX {
                self.#field.clear();
                0
            } else {
                self.#flag
            };
            self.#flag = self.all.len();
            self.#field.extend_rows(
                &self.all[start..],
                |(#(#columns,)* _timestamp,)| (#(#key_ident,)*),
                |(#(#columns,)* timestamp,)| (#(#value_ident,)* timestamp,),
            );
        }
    }
}

fn find_col_expr(rel: &RelationData, theory: &Theory, col: ColumnId) -> TokenStream {
    let ty = &theory.types[rel.columns[col]];
    let col_ident = ident::column(col);
    match ty.kind {
        TypeKind::Symbolic => {
            let uf_ident = ident::type_uf(ty);
            quote!(uf.#uf_ident.find(#col_ident))
        }
        TypeKind::Primitive { .. } => quote!(#col_ident),
        TypeKind::Slotted => unreachable!("slotted tables use slotted_relation"),
    }
}

fn codegen_merge_stmt(
    rel: &RelationData,
    theory: &Theory,
    column: ColumnId,
    merge: &MergeTy,
    sym_key_tagged: &[TokenStream],
) -> TokenStream {
    let val_y = ident::column_alt(column);
    let val_x = ident::column(column);
    let table_name = rel.name;
    match merge {
        MergeTy::Union => {
            let ty = &theory.types[rel.columns[column]];
            let uf = ident::type_uf(ty);
            let out_sort = ty.name;
            quote! {
                let old_val = *#val_y;
                if uf.explain.is_some() {
                    let __rx = uf.#uf.find(#val_x);
                    let __ry = uf.#uf.find(old_val);
                    if __rx != __ry {
                        if let Some(__ex) = &mut uf.explain {
                            __ex.record_congruence(
                                #table_name,
                                #out_sort,
                                runtime::explain::hash_key(&__canon_key),
                                vec![#(#sym_key_tagged,)*],
                                #val_x.inner(),
                                old_val.inner(),
                            );
                        }
                    }
                }
                let changed = changed | (old_val != uf.#uf.union_mut(&mut #val_x, #val_y));
            }
        }
        MergeTy::Panic => {
            let ty = &theory.types[rel.columns[column]];
            match ty.kind {
                TypeKind::Symbolic => {
                    let uf = ident::type_uf(ty);
                    quote! {
                        if *#val_y != uf.#uf.find(#val_x) {
                            panic!("panic merge");
                        }
                    }
                }
                TypeKind::Primitive { .. } => {
                    quote! {
                        if *#val_y != #val_x {
                            panic!("panic merge");
                        }
                    }
                }
                TypeKind::Slotted => unreachable!("slotted tables use slotted_relation"),
            }
        }
        MergeTy::Lattice { call } => {
            let relation = theory.relations[*call].as_ref().unwrap();
            let RelationKind::Primitive {
                takes_uf,
                ctx_kind,
                return_kind,
                ..
            } = relation.kind
            else {
                panic!("lattice function is not primitive?")
            };
            let fn_ident = format_ident!("{}", relation.name);
            let uf_arg = takes_uf.then(|| quote!(uf));
            let inputs = [quote!(*#val_y), quote!(#val_x)];
            let call_expr = query::prim_call_expr(&fn_ident, uf_arg, ctx_kind, &inputs);
            let bind_new = match return_kind {
                PrimReturnKind::Iter => quote! { let (new_val,) = #call_expr.next().unwrap(); },
                PrimReturnKind::OptionVal => quote! { let new_val = #call_expr.unwrap(); },
                PrimReturnKind::DirectVal => quote! { let new_val = #call_expr; },
                PrimReturnKind::TupleVal => quote! { let (new_val,) = #call_expr; },
                PrimReturnKind::BoolPred => {
                    panic!("predicate primitive cannot be used as lattice merge")
                }
            };
            quote! {
                let old_val = *#val_y;
                #bind_new
                *#val_y = new_val;
                #val_x = new_val;
                let changed = changed | (old_val != new_val);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn codegen_update_and_extras(
    rel: &RelationData,
    theory: &Theory,
    index_to_info: &TVec<IndexId, IndexInfo>,
    primary: PrimaryKind<'_>,
    can_subsume: bool,
    can_delete: bool,
    is_analysis_target: bool,
    is_analysis_source: bool,
    is_aggregate_target: bool,
    is_aggregate_source: bool,
    is_best_source: bool,
    commutative: bool,
    ctx_ty: &TokenStream,
    secondary_deferred_flags: &[syn::Ident],
    secondary_deferred_fns: &[syn::Ident],
) -> (
    TokenStream,
    TokenStream,
    TokenStream,
    TokenStream,
    TokenStream,
    TokenStream,
) {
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

            assert!(
                self.all.is_sorted_by_key(|&(#(#columns,)* ts,)| ts.0),
                "all is sorted by timestamp"
            );
        }
    };

    let bump_sym = |c: ColumnId, expr: TokenStream| -> TokenStream {
        let type_ = &theory.types[rel.columns[c]];
        if type_.kind == TypeKind::Symbolic {
            let max_sym = format_ident!("max_sym_{}_plus1", ident::type_uf(type_));
            quote! { self.#max_sym = self.#max_sym.max(#expr.0 + 1); }
        } else {
            quote! {}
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

    let table_name = rel.name;

    let (
        update_begin_impl,
        update_impl,
        update_finalize_impl,
        subsume_field,
        subsume_method,
        delete_field,
        delete_method,
        relation_extras,
    ) = match primary {
        PrimaryKind::UnarySymbolicFd {
            merge,
            val_is_symbolic,
            ..
        } => {
            let k_type = &theory.types[rel.columns[ColumnId(0)]];
            let k_ty = ident::type_ty(k_type);
            let k_uf = ident::type_uf(k_type);
            let k_sort = k_type.name;
            let find_v = find_col_expr(rel, theory, ColumnId(1));
            let has_union_merge = matches!(merge, MergeTy::Union);
            let sym_key_tagged = [quote! { runtime::explain::TaggedId::new(#k_sort, k.inner()) }];
            let merge_stmt = codegen_merge_stmt(rel, theory, ColumnId(1), merge, &sym_key_tagged);

            let occ_pat = if can_subsume {
                quote! { (y1, timestamp, _subsumed,) }
            } else {
                quote! { (y1, timestamp,) }
            };
            let vac_val = if can_subsume {
                quote! { (v, latest_timestamp, false,) }
            } else {
                quote! { (v, latest_timestamp,) }
            };
            let register_vacant_explain = if has_union_merge {
                quote! {
                    if let Some(__ex) = &mut uf.explain {
                        __ex.register_row(
                            #table_name,
                            runtime::explain::hash_key(&__canon_key),
                            vec![#(#sym_key_tagged,)*],
                            v.inner(),
                        );
                    }
                }
            } else {
                quote! {}
            };

            let push_tightened_on_merge = if is_analysis_target {
                quote! { self.tightened_keys.push(k); }
            } else {
                quote! {}
            };
            let push_source_occupied = if is_analysis_source {
                quote! { self.analysis_new.push((k, x1)); }
            } else {
                quote! {}
            };
            let push_source_vacant = if is_analysis_source {
                quote! { self.analysis_new.push((k, v)); }
            } else {
                quote! {}
            };

            let bump_k = bump_sym(ColumnId(0), quote!(k));
            let bump_v = bump_sym(ColumnId(1), quote!(v));
            let bump_y1 = bump_sym(ColumnId(1), quote!((*y1)));

            let has_best_parents = is_best_source && val_is_symbolic;
            let push_best_parent_vacant = if has_best_parents {
                quote! { self.child_parents.push(v.0, (k,)); }
            } else {
                quote! {}
            };
            let push_best_parent_occ = if has_best_parents {
                quote! { self.child_parents.push((*y1).0, (k,)); }
            } else {
                quote! {}
            };
            let push_best_parent_inplace = if has_best_parents {
                quote! { self.child_parents.push(x1_cur.0, (x0,)); }
            } else {
                quote! {}
            };
            let push_best_dirty_sub = if has_best_parents && can_subsume {
                quote! { self.best_dirty_roots.push(*__sub_val); }
            } else {
                quote! {}
            };
            let push_best_dirty_del = if has_best_parents && can_delete {
                quote! { self.best_dirty_roots.push(__del_val); }
            } else {
                quote! {}
            };

            let serde_skip = crate::codegen::serde_skip();
            let push_source_revived = if is_analysis_source {
                quote! { self.analysis_new.push((k, __revived_val)); }
            } else {
                quote! {}
            };
            let push_source_in_place = if is_analysis_source {
                quote! { self.analysis_new.push((x0, x1_cur)); }
            } else {
                quote! {}
            };

            let update_begin = if can_subsume {
                quote! {
                    for &(x0, mut x1) in insertions {
                        let k = uf.#k_uf.find(x0);
                        let __canon_key = (k,);
                        let k_idx = k.0 as usize;
                        if k_idx >= self.fd_vec.len() {
                            self.fd_vec.resize(k_idx + 1, None);
                        }
                        let mut __check_revive = false;
                        if let Some((y1, timestamp, subsumed,)) = &mut self.fd_vec[k_idx] {
                            let changed = false;
                            #merge_stmt
                            if changed {
                                #bump_y1
                                #push_best_parent_occ
                                *timestamp = latest_timestamp;
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                #push_tightened_on_merge
                                if !*subsumed {
                                    #push_source_occupied
                                }
                            }
                            if *subsumed && x0 != k && uf.#k_uf.num_uprooted() > 0 {
                                __check_revive = true;
                            }
                        } else {
                            let v = #find_v;
                            #register_vacant_explain
                            #bump_k
                            #bump_v
                            self.fd_vec[k_idx] = Some((v, latest_timestamp, false,));
                            self.live_keys.push(k);
                            #push_best_parent_vacant
                            if !self.all_needs_rebuild {
                                self.new.push((k, v));
                            }
                            #push_source_vacant
                            self.dirty = true;
                        }
                        if __check_revive {
                            let __raw_subsumed = self
                                .fd_vec
                                .get(x0.0 as usize)
                                .copied()
                                .flatten()
                                .is_some_and(|(_, _, s,)| s);
                            if !__raw_subsumed {
                                if let Some((y1, timestamp, subsumed,)) = &mut self.fd_vec[k_idx] {
                                    *subsumed = false;
                                    *timestamp = latest_timestamp;
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    let __revived_val = *y1;
                                    #push_source_revived
                                }
                            }
                        }
                    }
                }
            } else {
                quote! {
                    for &(x0, mut x1) in insertions {
                        let k = uf.#k_uf.find(x0);
                        let __canon_key = (k,);
                        let k_idx = k.0 as usize;
                        if k_idx >= self.fd_vec.len() {
                            self.fd_vec.resize(k_idx + 1, None);
                        }
                        if let Some(#occ_pat) = &mut self.fd_vec[k_idx] {
                            let changed = false;
                            #merge_stmt
                            if changed {
                                #bump_y1
                                #push_best_parent_occ
                                *timestamp = latest_timestamp;
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                #push_tightened_on_merge
                                #push_source_occupied
                            }
                        } else {
                            let v = #find_v;
                            #register_vacant_explain
                            #bump_k
                            #bump_v
                            self.fd_vec[k_idx] = Some(#vac_val);
                            self.live_keys.push(k);
                            #push_best_parent_vacant
                            if !self.all_needs_rebuild {
                                self.new.push((k, v));
                            }
                            #push_source_vacant
                            self.dirty = true;
                        }
                    }
                }
            };

            let v_is_root = if val_is_symbolic {
                let v_uf = ident::type_uf(&theory.types[rel.columns[ColumnId(1)]]);
                quote! { uf.#v_uf.is_root_mut(&mut x1_cur) }
            } else {
                quote! { true }
            };
            let bump_x1_cur = bump_sym(ColumnId(1), quote!(x1_cur));

            let (capture_orig_hash, stage_uprooted_explain, clear_staged_explain) =
                if has_union_merge {
                    (
                        quote! {
                            let __orig_key_hash = if uf.explain.is_some() {
                                Some(runtime::explain::hash_key(&(x0,)))
                            } else {
                                None
                            };
                        },
                        quote! {
                            if let Some(__h) = __orig_key_hash {
                                if let Some(__ex) = &mut uf.explain {
                                    __ex.stage_uprooted(#table_name, __h, x1_cur.inner());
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

            let record_uproot_new_root = if is_analysis_target {
                quote! {
                    for &(k_uproot, _) in &insertions[offset..] {
                        let k_root = uf.#k_uf.find(k_uproot);
                        if self.fd_vec.get(k_root.0 as usize).copied().flatten().is_none() {
                            self.tightened_keys.push(k_root);
                        }
                    }
                }
            } else {
                quote! {}
            };

            let update = if can_subsume {
                let in_place_val = if val_is_symbolic {
                    quote! {
                        if let Some((x1_ref, _ts, subsumed,)) = &mut self.fd_vec[x0.0 as usize] {
                            let mut x1_cur = *x1_ref;
                            if !(#v_is_root) {
                                *x1_ref = x1_cur;
                                #bump_x1_cur
                                #push_best_parent_inplace
                                __any_val_uprooted = true;
                                if !*subsumed {
                                    #push_source_in_place
                                }
                            }
                        }
                    }
                } else {
                    quote! {}
                };
                quote! {
                    if #no_fresh_uprooted {
                        return false;
                    }
                    #(#update_num_uprooted)*
                    let mut __any_val_uprooted = false;
                    self.live_keys.retain(|&x0| {
                        let mut x0_cur = x0;
                        if uf.#k_uf.is_root_mut(&mut x0_cur) {
                            #in_place_val
                            true
                        } else {
                            let (mut x1_cur, _ts, subsumed,) = self.fd_vec[x0.0 as usize].take().unwrap();
                            #capture_orig_hash
                            let _ = #v_is_root;
                            #stage_uprooted_explain
                            self.uprooted_buf.push(((x0_cur, x1_cur), subsumed,));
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
                        for ((x0, mut x1), was_subsumed,) in __buf.drain(..) {
                            let k = uf.#k_uf.find(x0);
                            let __canon_key = (k,);
                            let k_idx = k.0 as usize;
                            if k_idx >= self.fd_vec.len() {
                                self.fd_vec.resize(k_idx + 1, None);
                            }
                            if let Some((y1, timestamp, subsumed,)) = &mut self.fd_vec[k_idx] {
                                let changed = false;
                                #merge_stmt
                                let __revived = *subsumed && !was_subsumed;
                                if __revived {
                                    *subsumed = false;
                                }
                                if changed || __revived {
                                    #bump_y1
                                    #push_best_parent_occ
                                    *timestamp = latest_timestamp;
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    #push_tightened_on_merge
                                    if !*subsumed {
                                        let __revived_val = *y1;
                                        #push_source_revived
                                    }
                                }
                            } else {
                                let v = #find_v;
                                #register_vacant_explain
                                #bump_k
                                #bump_v
                                self.fd_vec[k_idx] = Some((v, latest_timestamp, was_subsumed,));
                                self.live_keys.push(k);
                                #push_best_parent_vacant
                                if !was_subsumed {
                                    #push_source_vacant
                                }
                                self.dirty = true;
                            }
                        }
                        self.uprooted_buf = __buf;
                        #clear_staged_explain
                        true
                    } else {
                        false
                    }
                }
            } else {
                let retain_body = quote! {
                    let mut x0_cur = x0;
                    let (mut x1_cur, _ts,) = self.fd_vec[x0.0 as usize].unwrap();
                    #capture_orig_hash
                    if uf.#k_uf.is_root_mut(&mut x0_cur) & #v_is_root {
                        true
                    } else {
                        #stage_uprooted_explain
                        self.fd_vec[x0.0 as usize] = None;
                        insertions.push((x0_cur, x1_cur));
                        false
                    }
                };
                quote! {
                    if #no_fresh_uprooted {
                        return false;
                    }
                    let offset = insertions.len();
                    #(#update_num_uprooted)*
                    self.live_keys.retain(|&x0| { #retain_body });
                    if insertions.len() > offset {
                        self.dirty = true;
                        self.all_needs_rebuild = true;
                        #record_uproot_new_root
                        self.update_begin(&insertions[offset..], uf, ctx, latest_timestamp);
                        #clear_staged_explain
                        true
                    } else {
                        false
                    }
                }
            };

            let rebuild_body = if can_subsume {
                quote! {
                    for &x0 in &self.live_keys {
                        let (x1, timestamp, subsumed,) = self.fd_vec[x0.0 as usize].unwrap();
                        if !subsumed {
                            if timestamp == latest_timestamp {
                                self.new.push((x0, x1));
                            }
                            self.all.push((x0, x1, timestamp,));
                        }
                    }
                }
            } else {
                quote! {
                    for &x0 in &self.live_keys {
                        let (x1, timestamp,) = self.fd_vec[x0.0 as usize].unwrap();
                        if timestamp == latest_timestamp {
                            self.new.push((x0, x1));
                        }
                        self.all.push((x0, x1, timestamp,));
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
                    self.all.sort_unstable_by_key(|&(_, _, ts,)| ts.0);
                    self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, _, ts,)| ts);
                    #(self.#secondary_deferred_flags = usize::MAX;)*
                } else {
                    #sort_new_impl
                    self.all.extend(self.new.iter().copied().map(|(x0, x1)| (x0, x1, latest_timestamp,)));
                    if !self.new.is_empty() {
                        self.last_modified = latest_timestamp;
                    }
                }
                insertions.clear();
                #debug_invariants
                #reset_num_uprooted
            };

            let (s_field, s_method) = if can_subsume {
                (
                    quote! {
                        #serde_skip
                        deferred_subsumes: Vec<(#k_ty,)>,
                        #serde_skip
                        uprooted_buf: Vec<(<Self as Relation>::Row, bool,)>,
                    },
                    quote! {
                        #[allow(unused_variables)]
                        #[inline(never)]
                        fn apply_subsumes_raw(&mut self, subsumes: &mut Vec<(#k_ty,)>) {
                            if !subsumes.is_empty() {
                                self.cp_touch();
                            }
                            for (x0,) in subsumes.drain(..) {
                                if let Some(Some((__sub_val, _timestamp, subsumed,))) =
                                    self.fd_vec.get_mut(x0.0 as usize)
                                {
                                    if !*subsumed {
                                        *subsumed = true;
                                        #push_best_dirty_sub
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                    }
                                } else {
                                    self.deferred_subsumes.push((x0,));
                                }
                            }
                        }
                        #[allow(unused_variables)]
                        #[inline(never)]
                        fn apply_subsumes_deferred(&mut self, uf: &mut Unification) {
                            for (x0,) in self.deferred_subsumes.drain(..) {
                                let k = uf.#k_uf.find(x0);
                                if let Some(Some((__sub_val, _timestamp, subsumed,))) =
                                    self.fd_vec.get_mut(k.0 as usize)
                                {
                                    if !*subsumed {
                                        *subsumed = true;
                                        #push_best_dirty_sub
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
                            deletes: &mut Vec<(#k_ty,)>,
                            uf: &mut Unification,
                        ) -> bool {
                            if !deletes.is_empty() {
                                self.cp_touch();
                            }
                            let mut removed = false;
                            for (x0,) in deletes.drain(..) {
                                let k = uf.#k_uf.find(x0);
                                if let Some(slot) = self.fd_vec.get_mut(k.0 as usize) {
                                    if let Some((__del_val, ..)) = slot.take() {
                                        #push_best_dirty_del
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                        removed = true;
                                    }
                                }
                            }
                            if removed {
                                self.live_keys.retain(|&k| self.fd_vec[k.0 as usize].is_some());
                            }
                            removed
                        }
                    },
                )
            } else {
                (quote!(), quote!())
            };

            let mut extras = TokenStream::new();
            if is_analysis_target {
                let v_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(1)]]);
                extras.extend(quote! {
                    #[allow(dead_code)]
                    #[inline]
                    pub fn get_analysis(&self, k: #k_ty) -> Option<#v_ty> {
                        self.fd_vec
                            .get(k.0 as usize)
                            .copied()
                            .flatten()
                            .map(|(v, ..)| v)
                    }
                    #[allow(dead_code, unused_variables, clippy::panic, clippy::unwrap_used)]
                    #[inline(never)]
                    pub(crate) fn set_analysis(
                        &mut self,
                        k: #k_ty,
                        mut x1: #v_ty,
                        uf: &mut Unification,
                        ctx: &mut #ctx_ty,
                        latest_timestamp: TimeStamp,
                    ) -> (bool, bool) {
                        self.cp_touch();
                        let __canon_key = (k,);
                        let k_idx = k.0 as usize;
                        if k_idx >= self.fd_vec.len() {
                            self.fd_vec.resize(k_idx + 1, None);
                        }
                        if let Some(#occ_pat) = &mut self.fd_vec[k_idx] {
                            let changed = false;
                            #merge_stmt
                            if changed {
                                #bump_y1
                                *timestamp = latest_timestamp;
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                (true, true)
                            } else {
                                (false, false)
                            }
                        } else {
                            let v = #find_v;
                            #register_vacant_explain
                            #bump_k
                            #bump_v
                            self.fd_vec[k_idx] = Some(#vac_val);
                            self.live_keys.push(k);
                            if !self.all_needs_rebuild {
                                self.new.push((k, v));
                            }
                            self.dirty = true;
                            (true, false)
                        }
                    }
                });
            }
            if is_analysis_source {
                if can_subsume {
                    extras.extend(quote! {
                        #[allow(dead_code)]
                        pub(crate) fn iter_live_rows(&self) -> impl Iterator<Item = <Self as Relation>::Row> + '_ {
                            self.live_keys.iter().copied().filter_map(|x0| {
                                let (x1, _ts, subsumed,) = self.fd_vec[x0.0 as usize]?;
                                (!subsumed).then_some((x0, x1))
                            })
                        }
                    });
                } else {
                    extras.extend(quote! {
                        #[allow(dead_code)]
                        pub(crate) fn iter_live_rows(&self) -> impl Iterator<Item = <Self as Relation>::Row> + '_ {
                            self.live_keys.iter().copied().filter_map(|x0| {
                                let (x1, _ts,) = self.fd_vec[x0.0 as usize]?;
                                Some((x0, x1))
                            })
                        }
                    });
                }
            }

            if has_best_parents {
                let v_type = &theory.types[rel.columns[ColumnId(1)]];
                let v_ty = ident::type_ty(v_type);
                let v_uf = ident::type_uf(v_type);
                let sort_enode_ty = ident::sort_enode_ty(v_type);
                let rel_enode_ty = ident::rel_enode_ty(rel);
                let same_sort = rel.columns[ColumnId(0)] == rel.columns[ColumnId(1)];
                let live_check = if can_subsume {
                    quote! {
                        self.fd_vec
                            .get(x0.0 as usize)
                            .copied()
                            .flatten()
                            .is_some_and(|(_, _ts, subsumed,)| !subsumed)
                    }
                } else {
                    quote! {
                        self.fd_vec
                            .get(x0.0 as usize)
                            .copied()
                            .flatten()
                            .is_some()
                    }
                };
                let enode_of_root = if can_subsume {
                    quote! {
                        for (x0,) in self.child_parents.iter(root.0) {
                            if let Some((value, _ts, false,)) = self.fd_vec.get(x0.0 as usize).copied().flatten() {
                                if uf.#v_uf.find_imm(value) == root {
                                    f(value, #sort_enode_ty::#rel_enode_ty(x0));
                                }
                            }
                        }
                    }
                } else {
                    quote! {
                        for (x0,) in self.child_parents.iter(root.0) {
                            if let Some((value, _ts,)) = self.fd_vec.get(x0.0 as usize).copied().flatten() {
                                if uf.#v_uf.find_imm(value) == root {
                                    f(value, #sort_enode_ty::#rel_enode_ty(x0));
                                }
                            }
                        }
                    }
                };
                let parent_of_child = if same_sort {
                    if can_subsume {
                        quote! {
                            if let Some((value, _ts, false,)) = self.fd_vec.get(child_raw as usize).copied().flatten() {
                                f(uf.#v_uf.find_imm(value));
                            }
                        }
                    } else {
                        quote! {
                            if let Some((value, _ts,)) = self.fd_vec.get(child_raw as usize).copied().flatten() {
                                f(uf.#v_uf.find_imm(value));
                            }
                        }
                    }
                } else {
                    quote! {}
                };
                extras.extend(quote! {
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn is_key_live(&self, &(x0,): &(#k_ty,)) -> bool {
                        #live_check
                    }
                    #[allow(dead_code, unused_variables)]
                    pub(crate) fn for_each_live_enode_of_root(
                        &self,
                        root: #v_ty,
                        uf: &Unification,
                        mut f: impl FnMut(#v_ty, #sort_enode_ty),
                    ) {
                        #enode_of_root
                    }
                    #[allow(dead_code, unused_variables)]
                    pub(crate) fn for_each_parent_root_of(
                        &self,
                        child_raw: u32,
                        uf: &Unification,
                        mut f: impl FnMut(#v_ty),
                    ) {
                        #parent_of_child
                    }
                });
            }

            (
                update_begin,
                update,
                update_finalize,
                s_field,
                s_method,
                d_field,
                d_method,
                extras,
            )
        }
        PrimaryKind::HashMapFd {
            primary_index,
            key_columns,
            value_columns,
            has_symbolic,
        } => {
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

            (
                update_begin,
                update,
                update_finalize,
                s_field,
                s_method,
                d_field,
                d_method,
                extras,
            )
        }
        PrimaryKind::UnarySymbolicRel { .. } => {
            let k_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
            let k_uf = ident::type_uf(&theory.types[rel.columns[ColumnId(0)]]);
            let k_max_sym = format_ident!("max_sym_{}_plus1", k_uf);
            let guard = if can_delete {
                quote! {
                    if insertions.is_empty() && !has_uproots && self.pending_deletes.is_empty() {
                        #reset_num_uprooted
                        return;
                    }
                }
            } else {
                quote! {
                    if insertions.is_empty() && !has_uproots {
                        #reset_num_uprooted
                        return;
                    }
                }
            };
            let apply_deletes_block = if can_delete {
                quote! {
                    let mut any_deleted = false;
                    if !self.pending_deletes.is_empty() {
                        for (x0,) in self.pending_deletes.drain(..) {
                            let k = uf.#k_uf.find(x0);
                            if let Some(slot) = self.present.get_mut(k.0 as usize) {
                                if slot.0 != 0 {
                                    *slot = TimeStamp(0);
                                    any_deleted = true;
                                }
                            }
                        }
                        if any_deleted {
                            self.live_keys.retain(|&k| self.present[k.0 as usize].0 != 0);
                            self.new.retain(|&(k,)| self.present[k.0 as usize].0 != 0);
                        }
                    }
                }
            } else {
                quote! { let any_deleted = false; }
            };
            let update_finalize = quote! {
                assert!(self.new.is_empty());
                let has_uproots = uf.#k_uf.num_uprooted() > 0 && uf.#k_uf.min_uprooted() < self.#k_max_sym;
                #guard
                let mut any_uprooted = false;
                if has_uproots {
                    self.live_keys.retain(|&x0| {
                        let mut x0_cur = x0;
                        if uf.#k_uf.is_root_mut(&mut x0_cur) {
                            true
                        } else {
                            self.present[x0.0 as usize] = TimeStamp(0);
                            insertions.push((x0_cur,));
                            any_uprooted = true;
                            false
                        }
                    });
                }
                for (x0,) in insertions.drain(..) {
                    let k = uf.#k_uf.find(x0);
                    let k_idx = k.0 as usize;
                    if k_idx >= self.present.len() {
                        self.present.resize(k_idx + 1, TimeStamp(0));
                    }
                    if self.present[k_idx].0 == 0 {
                        self.present[k_idx] = latest_timestamp;
                        self.live_keys.push(k);
                        self.new.push((k,));
                        self.#k_max_sym = self.#k_max_sym.max(k.0 + 1);
                    }
                }
                #apply_deletes_block
                if !any_uprooted && !any_deleted && self.new.is_empty() {
                    #reset_num_uprooted
                    return;
                }
                #sort_new_impl
                if any_uprooted || any_deleted {
                    self.all.clear();
                    for &x0 in &self.live_keys {
                        let ts = self.present[x0.0 as usize];
                        self.all.push((x0, ts,));
                    }
                    self.all.sort_unstable_by_key(|&(_, ts,)| ts.0);
                    self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, ts,)| ts);
                    #(self.#secondary_deferred_flags = usize::MAX;)*
                } else {
                    self.all.extend(self.new.iter().copied().map(|(x0,)| (x0, latest_timestamp,)));
                    if !self.new.is_empty() {
                        self.last_modified = latest_timestamp;
                    }
                }
                #debug_invariants
                #reset_num_uprooted
            };
            let (d_field, d_method) = if can_delete {
                (
                    quote! { pending_deletes: Vec<(#k_ty,)>, },
                    quote! {
                        #[allow(unused_variables)]
                        #[inline(never)]
                        fn apply_deletes(
                            &mut self,
                            deletes: &mut Vec<(#k_ty,)>,
                            uf: &mut Unification,
                        ) -> bool {
                            if !deletes.is_empty() {
                                self.cp_touch();
                            }
                            let mut any = false;
                            for (x0,) in deletes.drain(..) {
                                self.pending_deletes.push((uf.#k_uf.find(x0),));
                                any = true;
                            }
                            any
                        }
                    },
                )
            } else {
                (quote!(), quote!())
            };
            let extras = quote! {
                #[allow(dead_code)]
                pub fn clear_rows(&mut self) {
                    self.present.clear();
                    self.live_keys.clear();
                    self.new.clear();
                    self.all.clear();
                    self.last_modified = TimeStamp(0);
                    self.#k_max_sym = 0;
                    #(self.#secondary_deferred_flags = usize::MAX;)*
                }
                #[allow(dead_code)]
                pub fn retain_rows(&mut self, mut keep: impl FnMut(<Self as Relation>::Row) -> bool) {
                    self.live_keys.retain(|&x0| {
                        if keep((x0,)) {
                            true
                        } else {
                            self.present[x0.0 as usize] = TimeStamp(0);
                            false
                        }
                    });
                    self.new.clear();
                    self.all.clear();
                    for &x0 in &self.live_keys {
                        let ts = self.present[x0.0 as usize];
                        self.all.push((x0, ts,));
                    }
                    self.all.sort_unstable_by_key(|&(_, ts,)| ts.0);
                    self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, ts,)| ts);
                    #(self.#secondary_deferred_flags = usize::MAX;)*
                }
            };
            (
                quote! {},
                quote! { false },
                update_finalize,
                quote!(),
                quote!(),
                d_field,
                d_method,
                extras,
            )
        }
        PrimaryKind::HashMapRel { has_symbolic, .. } => {
            let (sym_ufs, sym_max_syms): (Vec<_>, Vec<_>) = rel
                .columns
                .iter()
                .unique()
                .filter_map(|ty| {
                    let type_ = &theory.types[ty];
                    (type_.kind == TypeKind::Symbolic).then(|| {
                        let uf = ident::type_uf(type_);
                        let max_sym = format_ident!("max_sym_{}_plus1", uf);
                        (uf, max_sym)
                    })
                })
                .unzip();

            let bump_canon_syms: TokenStream = rel
                .columns
                .enumerate()
                .map(|c| {
                    let id = ident::column(c);
                    bump_sym(c, quote!(#id))
                })
                .collect();

            let uproot_block = if has_symbolic {
                let guard = if can_delete {
                    quote! {
                        if insertions.is_empty() && !has_uproots && self.pending_deletes.is_empty() {
                            #reset_num_uprooted
                            return;
                        }
                    }
                } else {
                    quote! {
                        if insertions.is_empty() && !has_uproots {
                            #reset_num_uprooted
                            return;
                        }
                    }
                };
                quote! {
                    let has_uproots = false #(|| (uf.#sym_ufs.num_uprooted() > 0 && uf.#sym_ufs.min_uprooted() < self.#sym_max_syms))*;
                    #guard
                    let mut any_uprooted = false;
                    if has_uproots {
                        self.primary_set.retain(|&(#(#columns,)*), _| {
                            let canon = (#(#cols_find,)*);
                            if canon == (#(#columns,)*) {
                                true
                            } else {
                                any_uprooted = true;
                                insertions.push(canon);
                                false
                            }
                        });
                    }
                }
            } else if can_delete {
                quote! {
                    if insertions.is_empty() && self.pending_deletes.is_empty() {
                        return;
                    }
                    let any_uprooted = false;
                }
            } else {
                quote! {
                    if insertions.is_empty() {
                        return;
                    }
                    let any_uprooted = false;
                }
            };

            let apply_deletes_block = if can_delete {
                quote! {
                    let mut any_deleted = false;
                    if !self.pending_deletes.is_empty() {
                        for (#(#columns,)*) in self.pending_deletes.drain(..) {
                            let canon = (#(#cols_find,)*);
                            if self.primary_set.remove(&canon).is_some() {
                                any_deleted = true;
                            }
                        }
                        if any_deleted {
                            self.new.retain(|row| self.primary_set.contains_key(row));
                        }
                    }
                }
            } else {
                quote! { let any_deleted = false; }
            };

            let update_finalize = quote! {
                assert!(self.new.is_empty());
                #uproot_block
                for (#(#columns,)*) in insertions.drain(..) {
                    let canon = (#(#cols_find,)*);
                    if let runtime::HashMapEntry::Vacant(entry) = self.primary_set.entry(canon) {
                        entry.insert(latest_timestamp);
                        self.new.push(canon);
                        let (#(#columns,)*) = canon;
                        #bump_canon_syms
                    }
                }
                #apply_deletes_block
                if !any_uprooted && !any_deleted && self.new.is_empty() {
                    #reset_num_uprooted
                    return;
                }
                #sort_new_impl
                if any_uprooted || any_deleted {
                    self.all.clear();
                    for (&(#(#columns,)*), &ts) in self.primary_set.iter() {
                        self.all.push((#(#columns,)* ts,));
                    }
                    self.all.sort_unstable_by_key(|&(#(#columns,)* ts,)| ts.0);
                    self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#columns,)* ts,)| ts);
                    #(self.#secondary_deferred_flags = usize::MAX;)*
                } else {
                    self.all.extend(self.new.iter().copied().map(|(#(#columns,)*)| (#(#columns,)* latest_timestamp,)));
                    if !self.new.is_empty() {
                        self.last_modified = latest_timestamp;
                    }
                }
                #debug_invariants
                #reset_num_uprooted
            };

            let (d_field, d_method) = if can_delete {
                let col_ty = rel
                    .columns
                    .iter()
                    .map(|ty| ident::type_ty(&theory.types[ty]))
                    .collect_vec();
                (
                    quote! { pending_deletes: Vec<(#(#col_ty,)*)>, },
                    quote! {
                        #[allow(unused_variables)]
                        #[inline(never)]
                        fn apply_deletes(
                            &mut self,
                            deletes: &mut Vec<(#(#col_ty,)*)>,
                            uf: &mut Unification,
                        ) -> bool {
                            if !deletes.is_empty() {
                                self.cp_touch();
                            }
                            let mut any = false;
                            for (#(#columns,)*) in deletes.drain(..) {
                                self.pending_deletes.push((#(#cols_find,)*));
                                any = true;
                            }
                            any
                        }
                    },
                )
            } else {
                (quote!(), quote!())
            };

            let extras = quote! {
                #[allow(dead_code)]
                pub fn clear_rows(&mut self) {
                    self.primary_set.clear();
                    self.new.clear();
                    self.all.clear();
                    self.last_modified = TimeStamp(0);
                    #(self.#sym_max_syms = 0;)*
                    #(self.#secondary_deferred_flags = usize::MAX;)*
                }
                #[allow(dead_code)]
                pub fn retain_rows(&mut self, mut keep: impl FnMut(<Self as Relation>::Row) -> bool) {
                    self.primary_set.retain(|&row, _| keep(row));
                    self.new.clear();
                    self.all.clear();
                    for (&(#(#columns,)*), &ts) in self.primary_set.iter() {
                        self.all.push((#(#columns,)* ts,));
                    }
                    self.all.sort_unstable_by_key(|&(#(#columns,)* ts,)| ts.0);
                    self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#columns,)* ts,)| ts);
                    #(self.#secondary_deferred_flags = usize::MAX;)*
                }
            };
            (
                quote! {},
                quote! { false },
                update_finalize,
                quote!(),
                quote!(),
                d_field,
                d_method,
                extras,
            )
        }
    };

    let agg_src_reset = if is_aggregate_source {
        quote! { self.agg_changed = false; }
    } else {
        quote! {}
    };
    let agg_src_mark = if is_aggregate_source {
        quote! { self.agg_changed = true; }
    } else {
        quote! {}
    };

    let update_trait_methods = if is_aggregate_target {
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
                if !insertions.is_empty() {
                    self.cp_touch();
                }
                #update_begin_impl
            }
            #[allow(unused_variables, clippy::unwrap_used)]
            #[inline(never)]
            fn update(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) -> bool {
                if !(#no_fresh_uprooted) {
                    self.cp_touch();
                }
                #update_impl
            }
            #[allow(unused_variables, clippy::unwrap_used)]
            #[inline(never)]
            fn update_finalize(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) {
                if self.dirty || !insertions.is_empty() || !(#no_fresh_uprooted) {
                    self.cp_touch();
                }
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
        update_trait_methods,
        subsume_field,
        subsume_method,
        delete_field,
        delete_method,
        relation_extras,
    )
}

fn per_index(
    rel: &RelationData,
    theory: &Theory,
    idx_id: IndexId,
    index: &IndexInfo,
    primary: PrimaryKind<'_>,
    can_subsume: bool,
    commutative: bool,
) -> TokenStream {
    match index {
        IndexInfo::Fd {
            key_columns,
            value_columns,
            generate_check_value_subsets,
        } => {
            let is_unary_vec = matches!(primary, PrimaryKind::UnarySymbolicFd { .. });
            let (key, key_ty) = key_columns
                .iter()
                .map(|&c| {
                    (
                        ident::column(c),
                        ident::type_ty(&theory.types[rel.columns[c]]),
                    )
                })
                .collect_vecs();
            let all = (0..(key_columns.len() + value_columns.len()))
                .map(ColumnId)
                .map(ident::column);
            let (val, val_ty, entry_make_value): (
                Vec<syn::Ident>,
                Vec<TokenStream>,
                Vec<Option<TokenStream>>,
            ) = value_columns
                .iter()
                .map(|(&c, m)| {
                    let ty = &theory.types[rel.columns[c]];
                    let uf = ident::type_uf(ty);
                    (
                        ident::column(c),
                        ident::type_ty(ty),
                        match m {
                            MergeTy::Union => Some(quote! { uf.#uf.add_eclass() }),
                            MergeTy::Panic => Some(quote! {
                                panic!("entry on value not present in database for a panic-merge implicit rule")
                            }),
                            MergeTy::Lattice { .. } => None,
                        },
                    )
                })
                .collect_vecs();

            let index_field = ident::index_field(index);
            let iter_all_ident = ident::index(ident::Q::IterAll, index);
            let iter_old_ident = ident::index(ident::Q::IterOld, index);
            let entry_ident = ident::index(ident::Q::Entry, index);
            let check_ident = ident::index_check(key_columns);
            let check_old_ident = ident::index_check_old(key_columns);
            let relation_insert = ident::delta_insert_row(rel);

            let check_fns = generate_check_value_subsets.iter().map(|check_value_subset| {
                assert!(!check_value_subset.is_empty());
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
                    .iter()
                    .map(|(&c, _)| ident::column_alt(c))
                    .collect_vec();
                let (value_subset, value_subset_alt) = check_value_subset
                    .iter()
                    .map(|&c| (ident::column(c), ident::column_alt(c)))
                    .collect_vecs();
                let check_extra_ident = ident::index_check(&full_cols);
                let check_extra_old_ident = ident::index_check_old(&full_cols);
                quote! {
                    #[allow(dead_code)]
                    fn #check_extra_ident(&self, (#(#arg,)*): (#(#arg_types,)*)) -> bool {
                        self.#iter_all_ident((#(#key,)*))
                            .next()
                            .is_some_and(|(#(#val_alt,)*)| true #(&& #value_subset == #value_subset_alt)*)
                    }
                    #[allow(dead_code)]
                    fn #check_extra_old_ident(&self, (#(#arg,)*): (#(#arg_types,)*), since: TimeStamp) -> bool {
                        self.#iter_old_ident((#(#key,)*), since)
                            .next()
                            .is_some_and(|(#(#val_alt,)*)| true #(&& #value_subset == #value_subset_alt)*)
                    }
                }
            });

            let raw_lookup = if is_unary_vec {
                let k0 = &key[0];
                quote! { self.fd_vec.get(#k0.0 as usize).copied().flatten() }
            } else if commutative {
                quote! {
                    {
                        let (x0, x1) = if x0 > x1 { (x1, x0) } else { (x0, x1) };
                        self.#index_field.get(&(x0, x1)).copied()
                    }
                }
            } else {
                quote! { self.#index_field.get(&(#(#key,)*)).copied() }
            };
            let entry_canon_comm = if commutative {
                quote! { let (x0, x1) = if x0 > x1 { (x1, x0) } else { (x0, x1) }; }
            } else {
                quote! {}
            };

            let has_panic_merge = value_columns.values().any(|m| matches!(m, MergeTy::Panic));
            let entry_lookup = if can_subsume {
                quote! {
                    if let Some((#(#val,)* _timestamp, _subsumed,)) = #raw_lookup {
                        return (#(#val,)*);
                    }
                }
            } else {
                quote! {
                    if let Some((#(#val,)* _timestamp,)) = #raw_lookup {
                        return (#(#val,)*);
                    }
                }
            };
            let get_raw_body = if can_subsume {
                quote! { #raw_lookup.map(|(#(#val,)* _timestamp, _subsumed,)| (#(#val,)*)) }
            } else {
                quote! { #raw_lookup.map(|(#(#val,)* _timestamp,)| (#(#val,)*)) }
            };

            let entry_impl = if has_panic_merge {
                quote! {
                    #[allow(dead_code, clippy::panic)]
                    fn #entry_ident(&self, (#(#key,)*): (#(#key_ty,)*), _delta: &mut Delta, _uf: &mut Unification) -> (#(#val_ty,)*) {
                        #entry_lookup
                        panic!("entry on value not present in database for a panic-merge implicit rule")
                    }
                }
            } else if let Some(entry_make_value) =
                entry_make_value.into_iter().collect::<Option<Vec<_>>>()
            {
                quote! {
                    #[allow(dead_code)]
                    fn #entry_ident(&self, (#(#key,)*): (#(#key_ty,)*), delta: &mut Delta, uf: &mut Unification) -> (#(#val_ty,)*) {
                        #entry_canon_comm
                        #entry_lookup
                        #(let #val = #entry_make_value;)*
                        delta.#relation_insert((#(#all,)*));
                        (#(#val,)*)
                    }
                }
            } else {
                quote!()
            };

            let (iter_all_body, iter_old_body) = if can_subsume {
                (
                    quote! {
                        #raw_lookup.into_iter()
                            .filter_map(|(#(#val,)* _timestamp, subsumed,)| (!subsumed).then_some((#(#val,)*)))
                    },
                    quote! {
                        #raw_lookup.into_iter()
                            .filter_map(move |(#(#val,)* timestamp, subsumed,)| (!subsumed && timestamp <= since).then_some((#(#val,)*)))
                    },
                )
            } else {
                (
                    quote! {
                        #raw_lookup.into_iter()
                            .map(|(#(#val,)* _timestamp,)| (#(#val,)*))
                    },
                    quote! {
                        #raw_lookup.into_iter()
                            .filter_map(move |(#(#val,)* timestamp,)| (timestamp <= since).then_some((#(#val,)*)))
                    },
                )
            };

            let get_method = if val_ty.len() == 1 {
                let v0_ty = &val_ty[0];
                let v0 = &val[0];
                quote! {
                    #[allow(dead_code)]
                    #[inline]
                    pub fn get(&self, key: (#(#key_ty,)*)) -> Option<#v0_ty> {
                        self.#iter_all_ident(key).next().map(|(#v0,)| #v0)
                    }
                }
            } else {
                quote! {
                    #[allow(dead_code)]
                    #[inline]
                    pub fn get(&self, key: (#(#key_ty,)*)) -> Option<(#(#val_ty,)*)> {
                        self.#iter_all_ident(key).next()
                    }
                }
            };

            quote! {
                #get_method
                #[allow(dead_code)]
                #[inline]
                pub(crate) fn get_raw(&self, (#(#key,)*): (#(#key_ty,)*)) -> Option<(#(#val_ty,)*)> {
                    #get_raw_body
                }
                #[allow(dead_code)]
                #[inline]
                fn #iter_all_ident(&self, (#(#key,)*): (#(#key_ty,)*)) -> impl Iterator<Item = (#(#val_ty,)*)> + use<'_> {
                    #iter_all_body
                }
                #[allow(dead_code)]
                #[inline]
                fn #iter_old_ident(&self, (#(#key,)*): (#(#key_ty,)*), since: TimeStamp) -> impl Iterator<Item = (#(#val_ty,)*)> + use<'_> {
                    #iter_old_body
                }
                #entry_impl
                #[allow(dead_code)]
                #[inline]
                fn #check_ident(&self, (#(#key,)*): (#(#key_ty,)*)) -> bool {
                    self.#iter_all_ident((#(#key,)*)).next().is_some()
                }
                #[allow(dead_code)]
                #[inline]
                fn #check_old_ident(&self, (#(#key,)*): (#(#key_ty,)*), since: TimeStamp) -> bool {
                    self.#iter_old_ident((#(#key,)*), since).next().is_some()
                }
                #(#check_fns)*
            }
        }
        IndexInfo::NonFd {
            key_columns,
            value_columns,
        } => {
            let (key, key_ty) = key_columns
                .iter()
                .map(|&c| {
                    (
                        ident::column(c),
                        ident::type_ty(&theory.types[rel.columns[c]]),
                    )
                })
                .collect_vecs();
            let (val, val_ty) = value_columns
                .iter()
                .map(|&c| {
                    (
                        ident::column(c),
                        ident::type_ty(&theory.types[rel.columns[c]]),
                    )
                })
                .collect_vecs();

            let iter_all_ident = ident::index(ident::Q::IterAll, index);
            let iter_old_ident = ident::index(ident::Q::IterOld, index);
            let check_ident = ident::index_check(key_columns);
            let check_old_ident = ident::index_check_old(key_columns);

            // Primary full-row membership index on non-FD relations uses the primary storage directly
            // (no secondary IndexedSortedList is allocated when value_columns.is_empty()).
            if value_columns.is_empty() {
                match primary {
                    PrimaryKind::UnarySymbolicRel { primary_index } if primary_index == idx_id => {
                        let k0 = &key[0];
                        return quote! {
                            #[allow(dead_code)]
                            #[inline]
                            pub fn contains(&self, (#k0,): (#(#key_ty,)*)) -> bool {
                                self.present.get(#k0.0 as usize).is_some_and(|ts| ts.0 != 0)
                            }
                            #[allow(dead_code)]
                            #[inline]
                            fn #check_ident(&self, (#k0,): (#(#key_ty,)*)) -> bool {
                                self.present.get(#k0.0 as usize).is_some_and(|ts| ts.0 != 0)
                            }
                            #[allow(dead_code)]
                            #[inline]
                            fn #check_old_ident(&self, (#k0,): (#(#key_ty,)*), since: TimeStamp) -> bool {
                                self.present.get(#k0.0 as usize).is_some_and(|&ts| ts.0 != 0 && ts <= since)
                            }
                            #[allow(dead_code)]
                            #[inline]
                            fn #iter_all_ident(&self, (#k0,): (#(#key_ty,)*)) -> impl Iterator<Item = ()> + use<'_> {
                                self.#check_ident((#k0,)).then_some(()).into_iter()
                            }
                            #[allow(dead_code)]
                            #[inline]
                            fn #iter_old_ident(&self, (#k0,): (#(#key_ty,)*), since: TimeStamp) -> impl Iterator<Item = ()> + use<'_> {
                                self.#check_old_ident((#k0,), since).then_some(()).into_iter()
                            }
                        };
                    }
                    PrimaryKind::HashMapRel { primary_index, .. } if primary_index == idx_id => {
                        return quote! {
                            #[allow(dead_code)]
                            #[inline]
                            pub fn contains(&self, key: (#(#key_ty,)*)) -> bool {
                                self.primary_set.contains_key(&key)
                            }
                            #[allow(dead_code)]
                            #[inline]
                            fn #check_ident(&self, key: (#(#key_ty,)*)) -> bool {
                                self.primary_set.contains_key(&key)
                            }
                            #[allow(dead_code)]
                            #[inline]
                            fn #check_old_ident(&self, key: (#(#key_ty,)*), since: TimeStamp) -> bool {
                                self.primary_set.get(&key).is_some_and(|&ts| ts <= since)
                            }
                            #[allow(dead_code)]
                            #[inline]
                            fn #iter_all_ident(&self, key: (#(#key_ty,)*)) -> impl Iterator<Item = ()> + use<'_> {
                                self.#check_ident(key).then_some(()).into_iter()
                            }
                            #[allow(dead_code)]
                            #[inline]
                            fn #iter_old_ident(&self, key: (#(#key_ty,)*), since: TimeStamp) -> impl Iterator<Item = ()> + use<'_> {
                                self.#check_old_ident(key, since).then_some(()).into_iter()
                            }
                        };
                    }
                    _ => {}
                }
            }

            let index_field = ident::index_field(index);
            quote! {
                #[allow(dead_code)]
                #[inline]
                fn #iter_all_ident(&self, (#(#key,)*): (#(#key_ty,)*)) -> impl Iterator<Item = (#(#val_ty,)*)> + use<'_> {
                    self.#index_field.iter((#(#key,)*))
                        .map(|(#(#val,)* _timestamp,)| (#(#val,)*))
                }
                #[allow(dead_code)]
                #[inline]
                fn #iter_old_ident(&self, (#(#key,)*): (#(#key_ty,)*), since: TimeStamp) -> impl Iterator<Item = (#(#val_ty,)*)> + use<'_> {
                    self.#index_field.iter((#(#key,)*))
                        .filter_map(move |(#(#val,)* timestamp,)| (timestamp <= since).then_some((#(#val,)*)))
                }
                #[allow(dead_code)]
                #[inline]
                fn #check_ident(&self, (#(#key,)*): (#(#key_ty,)*)) -> bool {
                    self.#index_field.contains_key(&(#(#key,)*))
                }
                #[allow(dead_code)]
                #[inline]
                fn #check_old_ident(&self, (#(#key,)*): (#(#key_ty,)*), since: TimeStamp) -> bool {
                    self.#iter_old_ident((#(#key,)*), since).next().is_some()
                }
            }
        }
    }
}
