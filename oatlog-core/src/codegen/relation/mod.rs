//! Unified table relation codegen for both standard and opt-in `:slotted` tables.
//!
//! Shared configuration ([`TableConfig`]), primary-index classification ([`PrimaryKind`]),
//! merge statements, `Relation` trait boilerplate, and auxiliary analysis/aggregate fields
//! live here, while storage-layout implementations are split across focused submodules.

use crate::{
    codegen::{ident, query, serde_skip},
    frontend::primitive::PrimReturnKind,
    ids::{ColumnId, IndexId},
    lir::{IndexInfo, MergeTy, RelationData, RelationKind, Theory, TypeKind},
    typed_vec::TVec,
};
use itertools::Itertools as _;
use proc_macro2::{Ident, TokenStream};
use quote::{format_ident, quote};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) mod secondary;
mod slotted_common;
mod slotted_hashmap_fd;
mod slotted_hashmap_rel;
mod slotted_unary_fd;
mod slotted_unary_rel;
mod std_hashmap_fd;
mod std_rel;
mod std_table;
mod std_unary_fd;

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub(crate) enum PrimaryKind<'a> {
    /// Single-column symbolic/slotted key `(S) -> V`: flat `Vec<Option<...>>` + `live_keys`.
    UnaryFd {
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
    /// Single-column symbolic/slotted relation `(S)`: flat `Vec<TimeStamp>` + `live_keys`.
    UnaryRel { primary_index: IndexId },
    /// General non-FD relation backed by `HashMap<Row, TimeStamp>`.
    HashMapRel {
        primary_index: IndexId,
        has_symbolic: bool,
    },
}

/// All metadata and flags needed to emit a table relation struct and its impls.
pub(crate) struct TableConfig<'a> {
    pub(crate) rel: &'a RelationData,
    pub(crate) theory: &'a Theory,
    pub(crate) index_to_info: &'a TVec<IndexId, IndexInfo>,
    pub(crate) can_subsume: bool,
    pub(crate) can_delete: bool,
    pub(crate) extractable: bool,
    pub(crate) is_analysis_target: bool,
    pub(crate) is_analysis_source: bool,
    pub(crate) is_aggregate_target: bool,
    pub(crate) is_aggregate_source: bool,
    pub(crate) is_best_source: bool,
    pub(crate) commutative: bool,
    pub(crate) bound_slots: &'a BTreeSet<ColumnId>,
    pub(crate) is_slotted: bool,
    pub(crate) rel_ty: Ident,
    pub(crate) cost: u32,
    pub(crate) ctx_ty: TokenStream,
    pub(crate) col_ty: Vec<TokenStream>,
    pub(crate) all_cols: Vec<Ident>,
}

impl<'a> TableConfig<'a> {
    pub(crate) fn from_rel(rel: &'a RelationData, theory: &'a Theory) -> Self {
        let RelationKind::Table {
            index_to_info,
            can_subsume,
            can_delete,
            extract_cost,
            is_analysis_target,
            is_analysis_source,
            is_aggregate_target,
            is_aggregate_source,
            is_best_source,
            commutative,
            bound_slots,
        } = &rel.kind
        else {
            panic!("TableConfig::from_rel requires RelationKind::Table");
        };
        let is_slotted = rel.columns.iter().any(|ty| theory.types[ty].is_slotted());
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
        Self {
            rel,
            theory,
            index_to_info,
            can_subsume: *can_subsume,
            can_delete: *can_delete,
            extractable: extract_cost.is_some(),
            is_analysis_target: *is_analysis_target,
            is_analysis_source: *is_analysis_source,
            is_aggregate_target: *is_aggregate_target,
            is_aggregate_source: *is_aggregate_source,
            is_best_source: *is_best_source,
            commutative: *commutative,
            bound_slots,
            is_slotted,
            rel_ty: ident::rel_ty(rel),
            cost: u32::try_from(index_to_info.len() * rel.columns.len()).unwrap(),
            ctx_ty,
            col_ty,
            all_cols,
        }
    }

    pub(crate) fn classify_primary(&self) -> PrimaryKind<'a> {
        let is_symbolic =
            |c: ColumnId| self.theory.types[self.rel.columns[c]].kind == TypeKind::Symbolic;
        let is_slotted_col = |c: ColumnId| self.theory.types[self.rel.columns[c]].is_slotted();
        let is_unary_key = |c: ColumnId| {
            if self.is_slotted {
                is_slotted_col(c)
            } else {
                is_symbolic(c)
            }
        };

        let mut fd_indexes = vec![];
        let mut non_fd_indexes = vec![];
        for (id, index) in self.index_to_info.iter_enumerate() {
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
                if self.rel.columns.len() == 2
                    && key_columns.len() == 1
                    && key_columns.contains(&ColumnId(0))
                    && value_columns.len() == 1
                    && is_unary_key(ColumnId(0))
                    && (!self.is_slotted || !is_slotted_col(ColumnId(1)))
                    && let Some(merge) = value_columns.get(&ColumnId(1))
                {
                    return PrimaryKind::UnaryFd {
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
                if self.rel.columns.len() == 1 && is_unary_key(ColumnId(0)) {
                    PrimaryKind::UnaryRel { primary_index }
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

    pub(crate) fn secondary_non_fds(
        &self,
    ) -> Vec<(
        IndexId,
        &'a BTreeSet<ColumnId>,
        &'a BTreeSet<ColumnId>,
        &'a IndexInfo,
    )> {
        self.index_to_info
            .iter_enumerate()
            .filter_map(|(id, info)| match info {
                IndexInfo::NonFd {
                    key_columns,
                    value_columns,
                } if !value_columns.is_empty() => Some((id, key_columns, value_columns, info)),
                _ => None,
            })
            .collect()
    }
}

/// Entry point called by `codegen::codegen_relation` for `RelationKind::Table`.
pub(crate) fn codegen_table(rel: &RelationData, theory: &Theory) -> (TokenStream, TokenStream) {
    let cfg = TableConfig::from_rel(rel, theory);
    if cfg.is_slotted {
        codegen_slotted_table(&cfg)
    } else {
        std_table::codegen_std_table(&cfg)
    }
}

/// Shared auxiliary fields for analysis target/source and aggregate source tracking.
pub(crate) struct CommonAuxFields {
    pub(crate) analysis_target_field: TokenStream,
    pub(crate) clear_analysis_target: TokenStream,
    pub(crate) clone_analysis_target: TokenStream,
    pub(crate) analysis_source_field: TokenStream,
    pub(crate) clear_analysis_source: TokenStream,
    pub(crate) clone_analysis_source: TokenStream,
    pub(crate) aggregate_source_field: TokenStream,
    pub(crate) clear_aggregate_source: TokenStream,
    pub(crate) clone_aggregate_source: TokenStream,
    pub(crate) aggregate_source_method: TokenStream,
    pub(crate) set_agg_changed: TokenStream,
}

pub(crate) fn codegen_common_aux_fields(cfg: &TableConfig<'_>) -> CommonAuxFields {
    let skip = serde_skip();
    let (analysis_target_field, clear_analysis_target, clone_analysis_target) =
        if cfg.is_analysis_target {
            let k_ty = if cfg.is_slotted {
                ident::type_raw_ty(&cfg.theory.types[cfg.rel.columns[ColumnId(0)]])
            } else {
                ident::type_ty(&cfg.theory.types[cfg.rel.columns[ColumnId(0)]])
            };
            (
                quote! {
                    #skip
                    pub(crate) tightened_keys: Vec<#k_ty>,
                },
                quote! { self.tightened_keys.clear(); },
                quote! { tightened_keys: self.tightened_keys.clone(), },
            )
        } else {
            (quote! {}, quote! {}, quote! {})
        };

    let (analysis_source_field, clear_analysis_source, clone_analysis_source) =
        if cfg.is_analysis_source {
            (
                quote! {
                    #skip
                    pub(crate) analysis_new: Vec<<Self as Relation>::Row>,
                },
                quote! { self.analysis_new.clear(); },
                quote! { analysis_new: self.analysis_new.clone(), },
            )
        } else {
            (quote! {}, quote! {}, quote! {})
        };

    let (
        aggregate_source_field,
        clear_aggregate_source,
        clone_aggregate_source,
        aggregate_source_method,
        set_agg_changed,
    ) = if cfg.is_aggregate_source {
        (
            quote! {
                #skip
                agg_changed: bool,
            },
            quote! { self.agg_changed = false; },
            quote! { agg_changed: self.agg_changed, },
            quote! {
                #[allow(dead_code)]
                #[inline]
                pub(crate) fn changed_last_tick(&self) -> bool {
                    self.agg_changed
                }
            },
            quote! { self.agg_changed = __changed; },
        )
    } else {
        (quote! {}, quote! {}, quote! {}, quote! {}, quote! {})
    };

    CommonAuxFields {
        analysis_target_field,
        clear_analysis_target,
        clone_analysis_target,
        analysis_source_field,
        clear_analysis_source,
        clone_analysis_source,
        aggregate_source_field,
        clear_aggregate_source,
        clone_aggregate_source,
        aggregate_source_method,
        set_agg_changed,
    }
}

pub(crate) fn find_col_expr(rel: &RelationData, theory: &Theory, col: ColumnId) -> TokenStream {
    let type_ = &theory.types[rel.columns[col]];
    let col_ident = ident::column(col);
    match type_.kind {
        TypeKind::Symbolic => {
            let uf = ident::type_uf(type_);
            quote! { uf.#uf.find(#col_ident) }
        }
        TypeKind::Slotted => {
            let uf = ident::type_uf(type_);
            quote! { uf.#uf.find_applied(&mut uf.slots, #col_ident) }
        }
        TypeKind::Primitive { .. } => quote! { #col_ident },
    }
}

pub(crate) fn codegen_merge_stmt(
    rel: &RelationData,
    theory: &Theory,
    val_col: ColumnId,
    merge: &MergeTy,
    sym_key_tagged: &[TokenStream],
) -> TokenStream {
    codegen_merge_stmt_inner(rel, theory, val_col, merge, Some(sym_key_tagged))
}

pub(crate) fn codegen_merge_stmt_inner(
    rel: &RelationData,
    theory: &Theory,
    val_col: ColumnId,
    merge: &MergeTy,
    explain_key_tagged: Option<&[TokenStream]>,
) -> TokenStream {
    let x = ident::column(val_col);
    let y = ident::column_alt(val_col);
    let type_ = &theory.types[rel.columns[val_col]];
    let table_name = rel.name;
    match merge {
        MergeTy::Union => {
            let uf = ident::type_uf(type_);
            let sort_name = type_.name;
            let explain_hook = theory
                .features
                .explanations
                .then_some(explain_key_tagged)
                .flatten()
                .map(|sym_key_tagged| {
                    quote! {
                        if let Some(__ex) = &mut uf.explain {
                            let __x_find = uf.#uf.find(#x);
                            if old_val != __x_find {
                                let __key_hash = runtime::explain::hash_key(&__canon_key);
                                __ex.record_congruence(
                                    #table_name,
                                    #sort_name,
                                    __key_hash,
                                    vec![#(#sym_key_tagged,)*],
                                    __x_find.inner(),
                                    old_val.inner(),
                                );
                            }
                        }
                    }
                });
            quote! {
                let old_val = *#y;
                #explain_hook
                let changed = changed | (old_val != uf.#uf.union_mut(&mut #x, #y));
            }
        }
        MergeTy::Panic => match type_.kind {
            TypeKind::Symbolic => {
                let uf = ident::type_uf(type_);
                quote! {
                    if *#y != uf.#uf.find(#x) {
                        panic!("panic merge");
                    }
                }
            }
            TypeKind::Slotted => {
                let uf = ident::type_uf(type_);
                quote! {
                    if *#y != uf.#uf.find_applied(&mut uf.slots, #x) {
                        panic!("panic merge");
                    }
                }
            }
            TypeKind::Primitive { .. } => quote! {
                if *#y != #x {
                    panic!("panic merge");
                }
            },
        },
        MergeTy::Lattice { call } => {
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
            let inputs = [quote!(*#y), quote!(#x)];
            let call_expr = query::prim_call_expr(&fn_ident, uf_arg, ctx_kind, &inputs);
            let bind_new = match return_kind {
                PrimReturnKind::Iter => quote! { let (new_val,) = #call_expr.next().unwrap(); },
                PrimReturnKind::OptionVal => quote! { let new_val = #call_expr.unwrap(); },
                PrimReturnKind::DirectVal => quote! { let new_val = #call_expr; },
                PrimReturnKind::TupleVal => quote! { let (new_val,) = #call_expr; },
                PrimReturnKind::BoolPred => panic!("predicate cannot be lattice merge"),
            };
            quote! {
                let old_val = *#y;
                #bind_new
                *#y = new_val;
                #x = new_val;
                let changed = changed | (old_val != new_val);
            }
        }
    }
}

/// Shared `impl Relation for #rel_ty` emitter used across all table layouts.
#[allow(clippy::too_many_arguments)]
pub(crate) fn codegen_relation_trait_impl(
    cfg: &TableConfig<'_>,
    clear_body: TokenStream,
    clear_new_body: TokenStream,
    update_methods: TokenStream,
    serialize_method: TokenStream,
) -> TokenStream {
    let rel_ty = &cfg.rel_ty;
    let col_ty = &cfg.col_ty;
    let all_cols = &cfg.all_cols;
    let ctx_ty = &cfg.ctx_ty;
    let cost = cfg.cost;

    quote! {
        impl Relation for #rel_ty {
            type Row = (#(#col_ty,)*);
            type Unification = Unification;
            type Context = #ctx_ty;
            type Enode = Enode;
            type Eclass = Eclass;

            const COST: u32 = #cost;

            fn new() -> Self { Self::default() }
            #[inline(never)]
            fn clear(&mut self) { #clear_body }
            #[inline(never)]
            fn release(&mut self) { *self = Self::default(); }
            #[inline]
            fn has_new(&self) -> bool { !self.new.is_empty() }
            #[inline]
            fn last_modified(&self) -> TimeStamp { self.last_modified }
            #[inline]
            fn clear_new(&mut self) { #clear_new_body }
            #[inline]
            fn iter_new(&self) -> impl '_ + Iterator<Item = Self::Row> { self.new.iter().copied() }
            #[inline]
            fn iter_all(&self) -> impl '_ + Iterator<Item = Self::Row> {
                self.all.iter().copied().map(|(#(#all_cols,)* _ts,)| (#(#all_cols,)*))
            }
            #[inline]
            fn iter_since(
                &self,
                since: TimeStamp,
                latest_timestamp: TimeStamp,
            ) -> impl '_ + Iterator<Item = Self::Row> {
                runtime::iter_since_rows(
                    &self.new,
                    &self.all,
                    since,
                    latest_timestamp,
                    |(#(#all_cols,)* ts,)| { let _ = (#(#all_cols,)*); ts },
                    |(#(#all_cols,)* _ts,)| (#(#all_cols,)*),
                )
            }
            #[inline]
            fn len(&self) -> usize { self.all.len() }
            #update_methods
            #serialize_method
        }
    }
}

/// Dispatch slotted table codegen to the appropriate layout submodule.
fn codegen_slotted_table(cfg: &TableConfig<'_>) -> (TokenStream, TokenStream) {
    let primary = cfg.classify_primary();
    match primary {
        PrimaryKind::UnaryFd {
            primary_index,
            merge,
            val_is_symbolic,
        } => slotted_unary_fd::codegen(cfg, primary_index, merge, val_is_symbolic),
        PrimaryKind::HashMapFd {
            primary_index,
            key_columns,
            value_columns,
            ..
        } => slotted_hashmap_fd::codegen(cfg, primary_index, key_columns, value_columns),
        PrimaryKind::UnaryRel { primary_index } => slotted_unary_rel::codegen(cfg, primary_index),
        PrimaryKind::HashMapRel { primary_index, .. } => {
            slotted_hashmap_rel::codegen(cfg, primary_index)
        }
    }
}
