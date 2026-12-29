//! Codegen for tables that contain at least one opt-in `:slotted` sort column.
//!
//! Non-slotted tables continue to use `table_relation.rs` verbatim with zero overhead.
//! Slotted tables normalize rows into canonical slot shapes (`0..k-1` public slots,
//! `k..k+r-1` private `bound_slots`), support alpha-equivalent congruence closure,
//! redundant slot shrinkage, slot-permutation symmetries, safe live-wins subsumption,
//! and secondary `IndexedSortedList` indexes keyed by raw `u32` e-class IDs.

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
enum SlottedPrimaryKind<'a> {
    /// `(SlottedKey) -> NonSlottedVal`: flat `Vec<Option<(Val, TimeStamp[, bool])>>` indexed by `x0.id`.
    UnarySlottedFd {
        primary_index: IndexId,
        merge: &'a MergeTy,
        val_is_symbolic: bool,
    },
    /// General FD table with at least one `:slotted` column (all slotted constructors and multi-arg fns).
    HashMapFd {
        primary_index: IndexId,
        key_columns: &'a BTreeSet<ColumnId>,
        value_columns: &'a BTreeMap<ColumnId, MergeTy>,
    },
    /// Single-column slotted relation `(SlottedKey)`: flat `Vec<TimeStamp>` + `live_keys` indexed by `x0.id`.
    UnarySlottedRel { primary_index: IndexId },
    /// Non-FD relation with at least one `:slotted` column.
    HashMapRel { primary_index: IndexId },
}

fn classify_slotted_primary<'a>(
    rel: &RelationData,
    theory: &Theory,
    index_to_info: &'a TVec<IndexId, IndexInfo>,
) -> SlottedPrimaryKind<'a> {
    let is_slotted = |c: ColumnId| theory.types[rel.columns[c]].is_slotted();
    let is_symbolic = |c: ColumnId| theory.types[rel.columns[c]].kind == TypeKind::Symbolic;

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
                && is_slotted(ColumnId(0))
                && !is_slotted(ColumnId(1))
                && let Some(merge) = value_columns.get(&ColumnId(1))
            {
                return SlottedPrimaryKind::UnarySlottedFd {
                    primary_index,
                    merge,
                    val_is_symbolic: is_symbolic(ColumnId(1)),
                };
            }
            SlottedPrimaryKind::HashMapFd {
                primary_index,
                key_columns,
                value_columns,
            }
        }
        [] => {
            let Some((primary_index, _, _)) = non_fd_indexes
                .iter()
                .copied()
                .find(|&(_, _, value_columns)| value_columns.is_empty())
            else {
                panic!("if there is no FD index we need some \"all\" index");
            };
            if rel.columns.len() == 1 && is_slotted(ColumnId(0)) {
                SlottedPrimaryKind::UnarySlottedRel { primary_index }
            } else {
                SlottedPrimaryKind::HashMapRel { primary_index }
            }
        }
        [..] => panic!("TODO: implement multiple FD for slotted tables"),
    }
}

fn is_slot_col(rel: &RelationData, theory: &Theory, c: ColumnId) -> bool {
    theory.types[rel.columns[c]].name == "Slot"
}

/// Emit `normalize_shape(&mut uf, keys) -> (u32, SlotMapId, KeyTuple)` for a set of columns.
fn codegen_normalize_keys_fn(
    rel: &RelationData,
    theory: &Theory,
    cols: &BTreeSet<ColumnId>,
    bound_slots: &BTreeSet<ColumnId>,
    commutative: bool,
) -> TokenStream {
    let col_idents = cols.iter().copied().map(ident::column).collect_vec();
    let col_tys = cols
        .iter()
        .map(|&c| ident::type_ty(&theory.types[rel.columns[c]]))
        .collect_vec();

    let has_any_slot_data = cols
        .iter()
        .any(|&c| theory.types[rel.columns[c]].is_slotted() || is_slot_col(rel, theory, c));

    let canon_stmts: Vec<TokenStream> = cols
        .iter()
        .copied()
        .map(|c| {
            let id = ident::column(c);
            let ty = &theory.types[rel.columns[c]];
            match ty.kind {
                TypeKind::Slotted => {
                    let uf = ident::type_uf(ty);
                    quote! { let #id = uf.#uf.find_applied(&mut uf.slots, #id); }
                }
                TypeKind::Symbolic => {
                    let uf = ident::type_uf(ty);
                    quote! { let #id = uf.#uf.find(#id); }
                }
                TypeKind::Primitive { .. } => quote! {},
            }
        })
        .collect();

    if !has_any_slot_data {
        let comm_sort = if commutative && cols.len() == 2 {
            quote! { let (x0, x1) = if x0 > x1 { (x1, x0) } else { (x0, x1) }; }
        } else {
            quote! {}
        };
        return quote! {
            #[allow(unused_variables)]
            #[inline]
            fn normalize_keys(
                (#(#col_idents,)*): (#(#col_tys,)*),
                uf: &mut Unification,
            ) -> (u32, runtime::SlotMapId, (#(#col_tys,)*)) {
                #(#canon_stmts)*
                #comm_sort
                (0u32, runtime::SlotMapId::EMPTY, (#(#col_idents,)*))
            }
        };
    }

    let mark_bound_stmts: Vec<TokenStream> = cols
        .iter()
        .copied()
        .filter(|c| bound_slots.contains(c))
        .map(|c| {
            let id = ident::column(c);
            quote! { __norm.mark_bound(#id); }
        })
        .collect();

    let emit_single_order = |order: &[ColumnId]| -> TokenStream {
        let visit_stmts: Vec<TokenStream> = order
            .iter()
            .copied()
            .filter_map(|c| {
                let id = ident::column(c);
                let ty = &theory.types[rel.columns[c]];
                if ty.is_slotted() {
                    Some(quote! { __norm.visit_applied(&uf.slots, #id); })
                } else if is_slot_col(rel, theory, c) && !bound_slots.contains(&c) {
                    Some(quote! { __norm.visit_slot(#id); })
                } else {
                    None
                }
            })
            .collect();
        let mapped_cols: Vec<TokenStream> = order
            .iter()
            .copied()
            .map(|c| {
                let id = ident::column(c);
                let ty = &theory.types[rel.columns[c]];
                if ty.is_slotted() {
                    quote! { __norm.map_applied(&mut uf.slots, #id) }
                } else if is_slot_col(rel, theory, c) {
                    quote! { __norm.map_slot(#id) }
                } else {
                    quote! { #id }
                }
            })
            .collect();
        quote! {
            {
                let mut __norm = runtime::SlotNormalizer::new();
                #(#mark_bound_stmts)*
                #(#visit_stmts)*
                let (__num_pub, __shape_map) = __norm.finish(&mut uf.slots);
                let __shape = (#(#mapped_cols,)*);
                (__num_pub, __shape_map, __shape)
            }
        }
    };

    let ordered_cols: Vec<ColumnId> = cols.iter().copied().collect();
    let body = if commutative && ordered_cols.len() == 2 {
        let fwd = emit_single_order(&ordered_cols);
        let rev_cols = [ordered_cols[1], ordered_cols[0]];
        let rev = emit_single_order(&rev_cols);
        quote! {
            let __fwd = #fwd;
            let __rev = #rev;
            if __rev.2 < __fwd.2 { __rev } else { __fwd }
        }
    } else {
        emit_single_order(&ordered_cols)
    };

    let has_slot_col = cols.iter().any(|&c| is_slot_col(rel, theory, c));
    let slotted_col_idents: Vec<syn::Ident> = cols
        .iter()
        .copied()
        .filter(|&c| theory.types[rel.columns[c]].is_slotted())
        .map(ident::column)
        .collect();
    let closed_fast_path = if !has_slot_col && !slotted_col_idents.is_empty() {
        let comm_sort = if commutative && cols.len() == 2 {
            quote! { let (x0, x1) = if x0 > x1 { (x1, x0) } else { (x0, x1) }; }
        } else {
            quote! {}
        };
        quote! {
            if true #(&& #slotted_col_idents.map == runtime::SlotMapId::EMPTY)* {
                #comm_sort
                return (0u32, runtime::SlotMapId::EMPTY, (#(#col_idents,)*));
            }
        }
    } else {
        quote! {}
    };

    quote! {
        #[allow(unused_variables)]
        #[inline]
        fn normalize_keys(
            (#(#col_idents,)*): (#(#col_tys,)*),
            uf: &mut Unification,
        ) -> (u32, runtime::SlotMapId, (#(#col_tys,)*)) {
            #(#canon_stmts)*
            #closed_fast_path
            #body
        }
    }
}

/// Emit secondary `NonFd` index field, deferred rebuild method, and query methods for a slotted table.
/// Slotted key columns are indexed by their raw `u32` e-class ID (`x.id`), with their `SlotMapId`
/// (`x.map`) appended to the stored value tuple so `query.rs` can transport matched rows.
fn codegen_slotted_secondary_index(
    rel: &RelationData,
    theory: &Theory,
    key_columns: &BTreeSet<ColumnId>,
    value_columns: &BTreeSet<ColumnId>,
    info: &IndexInfo,
    commutative: bool,
) -> (TokenStream, TokenStream, TokenStream) {
    let field = ident::index_field(info);
    let flag = ident::deferred_flag_index(info);
    let fn_ident = ident::deferred_update_index(info);
    let slow_fn_ident = format_ident!("{fn_ident}_rebuild");
    let columns = rel.columns.enumerate().map(ident::column).collect_vec();

    let slotted_key_cols: Vec<ColumnId> = key_columns
        .iter()
        .copied()
        .filter(|&c| theory.types[rel.columns[c]].is_slotted())
        .collect();
    let slot_key_cols: Vec<ColumnId> = key_columns
        .iter()
        .copied()
        .filter(|&c| is_slot_col(rel, theory, c))
        .collect();
    let phys_key_cols: Vec<ColumnId> = key_columns
        .iter()
        .copied()
        .filter(|&c| !is_slot_col(rel, theory, c))
        .collect();

    let idx_key_tys: Vec<TokenStream> = phys_key_cols
        .iter()
        .map(|&c| {
            let ty = &theory.types[rel.columns[c]];
            if ty.is_slotted() {
                ident::type_raw_ty(ty)
            } else {
                ident::type_ty(ty)
            }
        })
        .collect();
    let idx_key_exprs: Vec<TokenStream> = phys_key_cols
        .iter()
        .map(|&c| {
            let id = ident::column(c);
            if theory.types[rel.columns[c]].is_slotted() {
                quote! { #id.id }
            } else {
                quote! { #id }
            }
        })
        .collect();

    let val_tys: Vec<TokenStream> = value_columns
        .iter()
        .map(|&c| ident::type_ty(&theory.types[rel.columns[c]]))
        .collect();
    let val_idents: Vec<syn::Ident> = value_columns.iter().copied().map(ident::column).collect();
    let key_map_tys: Vec<TokenStream> = slotted_key_cols
        .iter()
        .map(|_| quote! { runtime::SlotMapId })
        .collect();
    let key_map_exprs: Vec<TokenStream> = slotted_key_cols
        .iter()
        .map(|&c| {
            let id = ident::column(c);
            quote! { #id.map }
        })
        .collect();
    let key_map_idents: Vec<syn::Ident> = slotted_key_cols
        .iter()
        .map(|&c| format_ident!("__kmap_{}", c.0))
        .collect();
    let key_slot_tys: Vec<TokenStream> = slot_key_cols
        .iter()
        .map(|_| quote! { runtime::Slot })
        .collect();
    let key_slot_exprs: Vec<TokenStream> = slot_key_cols
        .iter()
        .map(|&c| {
            let id = ident::column(c);
            quote! { #id }
        })
        .collect();
    let key_slot_idents: Vec<syn::Ident> = slot_key_cols
        .iter()
        .map(|&c| format_ident!("__kslot_{}", c.0))
        .collect();

    let field_decl = quote! {
        #field: runtime::IndexedSortedList<(#(#idx_key_tys,)*), (#(#val_tys,)* #(#key_map_tys,)* #(#key_slot_tys,)* TimeStamp,)>,
        #flag: usize,
    };

    let sym_single_col = commutative
        && rel.columns.len() == 3
        && key_columns.len() == 1
        && (key_columns.contains(&ColumnId(0)) || key_columns.contains(&ColumnId(1)));

    let catchup_fn = format_ident!("catchup_{}", fn_ident);
    let apply_diff_fn = format_ident!("apply_diff_{}", fn_ident);
    let col_tys_all: Vec<TokenStream> = rel
        .columns
        .iter()
        .map(|ty| ident::type_ty(&theory.types[ty]))
        .collect();

    let deferred_method = if sym_single_col {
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
                for &(x0, x1, x2, timestamp,) in &self.all[start..] {
                    self.#field.push((#(#idx_key_exprs,)*), (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,));
                    if x0 != x1 {
                        let (x0, x1) = (x1, x0);
                        self.#field.push((#(#idx_key_exprs,)*), (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,));
                    }
                }
            }
            #[allow(dead_code)]
            #[inline]
            fn #catchup_fn(&mut self, old_all_len: usize) -> bool {
                if self.#flag == old_all_len {
                    return true;
                }
                if self.#flag != 0
                    && self.#flag < old_all_len
                    && (old_all_len - self.#flag).saturating_mul(16) < old_all_len
                {
                    let start = self.#flag;
                    self.#flag = old_all_len;
                    for &(x0, x1, x2, timestamp,) in &self.all[start..old_all_len] {
                        self.#field.push((#(#idx_key_exprs,)*), (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,));
                        if x0 != x1 {
                            let (x0, x1) = (x1, x0);
                            self.#field.push((#(#idx_key_exprs,)*), (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,));
                        }
                    }
                    return true;
                }
                false
            }
            #[allow(dead_code)]
            #[inline]
            fn #apply_diff_fn(
                &mut self,
                removed: &[(#(#col_tys_all,)* TimeStamp,)],
                readded: &[(#(#col_tys_all,)* TimeStamp,)],
                latest_timestamp: TimeStamp,
                old_all_len: usize,
                new_all_len: usize,
            ) {
                if self.#flag == old_all_len
                    && (removed.len() + readded.len()).saturating_mul(16) < old_all_len
                {
                    for &(x0, x1, x2, timestamp,) in removed {
                        self.#field.remove((#(#idx_key_exprs,)*), (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,));
                        if x0 != x1 {
                            let (x0, x1) = (x1, x0);
                            self.#field.remove((#(#idx_key_exprs,)*), (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,));
                        }
                    }
                    for &(x0, x1, x2, timestamp,) in readded {
                        self.#field.push((#(#idx_key_exprs,)*), (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,));
                        if x0 != x1 {
                            let (x0, x1) = (x1, x0);
                            self.#field.push((#(#idx_key_exprs,)*), (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,));
                        }
                    }
                    let timestamp = latest_timestamp;
                    for &(x0, x1, x2,) in &self.new {
                        self.#field.push((#(#idx_key_exprs,)*), (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,));
                        if x0 != x1 {
                            let (x0, x1) = (x1, x0);
                            self.#field.push((#(#idx_key_exprs,)*), (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,));
                        }
                    }
                    self.#flag = if self.#field.needs_compact() {
                        usize::MAX
                    } else {
                        new_all_len
                    };
                } else {
                    self.#flag = usize::MAX;
                }
            }
        }
    } else {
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
                    |(#(#columns,)* _timestamp,)| (#(#idx_key_exprs,)*),
                    |(#(#columns,)* timestamp,)| (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,),
                );
            }
            #[allow(dead_code)]
            #[inline]
            fn #catchup_fn(&mut self, old_all_len: usize) -> bool {
                if self.#flag == old_all_len {
                    return true;
                }
                if self.#flag != 0
                    && self.#flag < old_all_len
                    && (old_all_len - self.#flag).saturating_mul(16) < old_all_len
                {
                    let start = self.#flag;
                    self.#flag = old_all_len;
                    self.#field.extend_rows(
                        &self.all[start..old_all_len],
                        |(#(#columns,)* _timestamp,)| (#(#idx_key_exprs,)*),
                        |(#(#columns,)* timestamp,)| (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,),
                    );
                    return true;
                }
                false
            }
            #[allow(dead_code)]
            #[inline]
            fn #apply_diff_fn(
                &mut self,
                removed: &[(#(#col_tys_all,)* TimeStamp,)],
                readded: &[(#(#col_tys_all,)* TimeStamp,)],
                latest_timestamp: TimeStamp,
                old_all_len: usize,
                new_all_len: usize,
            ) {
                if self.#flag == old_all_len
                    && (removed.len() + readded.len()).saturating_mul(16) < old_all_len
                {
                    for &(#(#columns,)* timestamp,) in removed {
                        self.#field.remove(
                            (#(#idx_key_exprs,)*),
                            (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,),
                        );
                    }
                    self.#field.extend_rows(
                        readded,
                        |(#(#columns,)* _timestamp,)| (#(#idx_key_exprs,)*),
                        |(#(#columns,)* timestamp,)| (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,),
                    );
                    let timestamp = latest_timestamp;
                    for &(#(#columns,)*) in &self.new {
                        self.#field.push(
                            (#(#idx_key_exprs,)*),
                            (#(#val_idents,)* #(#key_map_exprs,)* #(#key_slot_exprs,)* timestamp,),
                        );
                    }
                    self.#flag = if self.#field.needs_compact() {
                        usize::MAX
                    } else {
                        new_all_len
                    };
                } else {
                    self.#flag = usize::MAX;
                }
            }
        }
    };

    let iter_all_ident = ident::index(ident::Q::IterAll, info);
    let iter_old_ident = ident::index(ident::Q::IterOld, info);
    let check_ident = ident::index_check(key_columns);
    let check_old_ident = ident::index_check_old(key_columns);
    let arg_idents: Vec<syn::Ident> = phys_key_cols.iter().copied().map(ident::column).collect();

    let query_methods = quote! {
        #[allow(dead_code)]
        #[inline]
        fn #iter_all_ident(&self, (#(#arg_idents,)*): (#(#idx_key_tys,)*)) -> impl Iterator<Item = (#(#val_tys,)* #(#key_map_tys,)* #(#key_slot_tys,)*)> + use<'_> {
            self.#field.iter((#(#arg_idents,)*))
                .map(|(#(#val_idents,)* #(#key_map_idents,)* #(#key_slot_idents,)* _timestamp,)| (#(#val_idents,)* #(#key_map_idents,)* #(#key_slot_idents,)*))
        }
        #[allow(dead_code)]
        #[inline]
        fn #iter_old_ident(&self, (#(#arg_idents,)*): (#(#idx_key_tys,)*), since: TimeStamp) -> impl Iterator<Item = (#(#val_tys,)* #(#key_map_tys,)* #(#key_slot_tys,)*)> + use<'_> {
            self.#field.iter((#(#arg_idents,)*))
                .filter_map(move |(#(#val_idents,)* #(#key_map_idents,)* #(#key_slot_idents,)* timestamp,)| (timestamp <= since).then_some((#(#val_idents,)* #(#key_map_idents,)* #(#key_slot_idents,)*)))
        }
        #[allow(dead_code)]
        #[inline]
        fn #check_ident(&self, key: (#(#idx_key_tys,)*)) -> bool {
            self.#field.contains_key(&key)
        }
        #[allow(dead_code)]
        #[inline]
        fn #check_old_ident(&self, key: (#(#idx_key_tys,)*), since: TimeStamp) -> bool {
            self.#iter_old_ident(key, since).next().is_some()
        }
    };

    (field_decl, deferred_method, query_methods)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn codegen_slotted_table_relation(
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
    bound_slots: &BTreeSet<ColumnId>,
) -> TokenStream {
    assert!(matches!(rel.kind, RelationKind::Table { .. }));

    let rel_ty = ident::rel_ty(rel);
    let rel_enode_ty = ident::rel_enode_ty(rel);
    let cost = u32::try_from(index_to_info.len() * rel.columns.len()).unwrap();
    let primary = classify_slotted_primary(rel, theory, index_to_info);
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

    let (secondary_fields, secondary_deferred_methods, secondary_query_methods): (
        Vec<_>,
        Vec<_>,
        Vec<_>,
    ) = secondary_non_fds
        .iter()
        .map(|(_, key_columns, value_columns, info)| {
            codegen_slotted_secondary_index(
                rel,
                theory,
                key_columns,
                value_columns,
                info,
                commutative,
            )
        })
        .collect_vecs();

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
    let secondary_catchup_fns: Vec<_> = secondary_deferred_fns
        .iter()
        .map(|f| format_ident!("catchup_{}", f))
        .collect();
    let secondary_apply_diff_fns: Vec<_> = secondary_deferred_fns
        .iter()
        .map(|f| format_ident!("apply_diff_{}", f))
        .collect();

    let serde_attr = crate::codegen::serde_derive();
    let serde_skip = crate::codegen::serde_skip();
    let serde_map = crate::codegen::serde_map_attr();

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
            type_
                .is_eclass()
                .then(|| format_ident!("max_sym_{}_plus1", ident::type_uf(type_)))
        })
        .collect_vec();
    let max_sym_u32: Vec<TokenStream> = max_sym_fields.iter().map(|_| quote!(u32)).collect();

    let bump_sym = |c: ColumnId, expr: TokenStream| -> TokenStream {
        let type_ = &theory.types[rel.columns[c]];
        let max_sym = format_ident!("max_sym_{}_plus1", ident::type_uf(type_));
        match type_.kind {
            TypeKind::Slotted => quote! { self.#max_sym = self.#max_sym.max(#expr.id.0 + 1); },
            TypeKind::Symbolic => quote! { self.#max_sym = self.#max_sym.max(#expr.0 + 1); },
            TypeKind::Primitive { .. } => quote! {},
        }
    };
    let bump_raw_sym = |c: ColumnId, expr: TokenStream| -> TokenStream {
        let type_ = &theory.types[rel.columns[c]];
        if type_.is_eclass() {
            let max_sym = format_ident!("max_sym_{}_plus1", ident::type_uf(type_));
            quote! { self.#max_sym = self.#max_sym.max(#expr.0 + 1); }
        } else {
            quote! {}
        }
    };

    let (no_fresh_uprooted, update_num_uprooted, reset_num_uprooted): (Vec<_>, Vec<_>, Vec<_>) =
        rel.columns
            .iter()
            .unique()
            .filter_map(|ty| {
                let type_ = &theory.types[ty];
                type_.is_eclass().then(|| {
                    let latest = ident::type_num_uprooted_at_latest_retain(type_);
                    let uf = ident::type_uf(type_);
                    let max_sym = format_ident!("max_sym_{}_plus1", uf);
                    (
                        quote!((self.#latest == uf.#uf.num_uprooted() || uf.#uf.min_uprooted() >= self.#max_sym)),
                        quote!(self.#latest = uf.#uf.num_uprooted();),
                        quote!(self.#latest = 0;),
                    )
                })
            })
            .collect_vecs();
    let no_fresh_uprooted = no_fresh_uprooted
        .into_iter()
        .reduce(|a, b| quote! { #a && #b })
        .unwrap_or(quote! { true });

    let (analysis_target_field, clear_analysis_target, clone_analysis_target) =
        if is_analysis_target {
            let k_raw_ty = ident::type_raw_ty(&theory.types[rel.columns[ColumnId(0)]]);
            (
                quote! {
                    #serde_skip
                    pub(crate) tightened_keys: Vec<#k_raw_ty>,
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
    let set_agg_changed = if is_aggregate_source {
        quote! { self.agg_changed = __changed; }
    } else {
        quote! {}
    };

    match primary {
        SlottedPrimaryKind::UnarySlottedFd {
            primary_index,
            merge,
            val_is_symbolic,
        } => {
            let k_type = &theory.types[rel.columns[ColumnId(0)]];
            let k_raw_ty = ident::type_raw_ty(k_type);
            let k_col_ty = ident::type_ty(k_type);
            let k_uf = ident::type_uf(k_type);
            let v_type = &theory.types[rel.columns[ColumnId(1)]];
            let v_ty = ident::type_ty(v_type);
            let fd_info = &index_to_info[primary_index];
            let iter_all_ident = ident::index(ident::Q::IterAll, fd_info);
            let iter_old_ident = ident::index(ident::Q::IterOld, fd_info);
            let check_ident = ident::index_check(&BTreeSet::from([ColumnId(0)]));
            let check_old_ident = ident::index_check_old(&BTreeSet::from([ColumnId(0)]));

            let find_v = if val_is_symbolic {
                let v_uf = ident::type_uf(v_type);
                quote! { uf.#v_uf.find(x1) }
            } else {
                quote! { x1 }
            };
            let merge_stmt = match merge {
                MergeTy::Union => {
                    let v_uf = ident::type_uf(v_type);
                    quote! {
                        let old_val = *y1;
                        let changed = changed | (old_val != uf.#v_uf.union_mut(&mut x1, y1));
                    }
                }
                MergeTy::Panic => {
                    if val_is_symbolic {
                        let v_uf = ident::type_uf(v_type);
                        quote! {
                            if *y1 != uf.#v_uf.find(x1) {
                                panic!("panic merge");
                            }
                        }
                    } else {
                        quote! {
                            if *y1 != x1 {
                                panic!("panic merge");
                            }
                        }
                    }
                }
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
                    let inputs = [quote!(*y1), quote!(x1)];
                    let call_expr = query::prim_call_expr(&fn_ident, uf_arg, ctx_kind, &inputs);
                    let bind_new = match return_kind {
                        PrimReturnKind::Iter => {
                            quote! { let (new_val,) = #call_expr.next().unwrap(); }
                        }
                        PrimReturnKind::OptionVal => quote! { let new_val = #call_expr.unwrap(); },
                        PrimReturnKind::DirectVal => quote! { let new_val = #call_expr; },
                        PrimReturnKind::TupleVal => quote! { let (new_val,) = #call_expr; },
                        PrimReturnKind::BoolPred => panic!("predicate cannot be lattice merge"),
                    };
                    quote! {
                        let old_val = *y1;
                        #bind_new
                        *y1 = new_val;
                        x1 = new_val;
                        let changed = changed | (old_val != new_val);
                    }
                }
            };

            let push_tightened_on_merge = if is_analysis_target {
                quote! { self.tightened_keys.push(k); }
            } else {
                quote! {}
            };

            let fd_entry_ty = if can_subsume {
                quote! { (#v_ty, TimeStamp, bool,) }
            } else {
                quote! { (#v_ty, TimeStamp,) }
            };
            let primary_fields = if can_subsume {
                quote! {
                    fd_vec: Vec<Option<#fd_entry_ty>>,
                    live_keys: Vec<#k_raw_ty>,
                    dead_keys: usize,
                    #serde_skip
                    deferred_subsumes: Vec<(#k_col_ty,)>,
                    #serde_skip
                    uprooted_buf: Vec<(#k_raw_ty, #v_ty, bool,)>,
                    #serde_skip
                    cp_frames: Vec<(TimeStamp, usize, usize, usize, usize, TimeStamp, usize, usize, bool, (#(#max_sym_u32,)*))>,
                    #serde_skip
                    cp_undo_vec: Vec<(u32, Option<#fd_entry_ty>)>,
                    #serde_skip
                    cp_undo_all: Vec<(#k_col_ty, #v_ty, TimeStamp,)>,
                    #serde_skip
                    cp_saved_live_keys: Option<Vec<#k_raw_ty>>,
                    #serde_skip
                    cp_all_rebuilt: bool,
                }
            } else {
                quote! {
                    fd_vec: Vec<Option<#fd_entry_ty>>,
                    live_keys: Vec<#k_raw_ty>,
                    dead_keys: usize,
                    #serde_skip
                    cp_frames: Vec<(TimeStamp, usize, usize, usize, usize, TimeStamp, usize, usize, bool, (#(#max_sym_u32,)*))>,
                    #serde_skip
                    cp_undo_vec: Vec<(u32, Option<#fd_entry_ty>)>,
                    #serde_skip
                    cp_undo_all: Vec<(#k_col_ty, #v_ty, TimeStamp,)>,
                    #serde_skip
                    cp_saved_live_keys: Option<Vec<#k_raw_ty>>,
                    #serde_skip
                    cp_all_rebuilt: bool,
                }
            };
            let clear_subsume = if can_subsume {
                quote! {
                    self.deferred_subsumes.clear();
                    self.uprooted_buf.clear();
                    self.cp_frames.clear();
                    self.cp_undo_vec.clear();
                    self.cp_undo_all.clear();
                    self.cp_saved_live_keys = None;
                    self.cp_all_rebuilt = false;
                }
            } else {
                quote! {
                    self.cp_frames.clear();
                    self.cp_undo_vec.clear();
                    self.cp_undo_all.clear();
                    self.cp_saved_live_keys = None;
                    self.cp_all_rebuilt = false;
                }
            };
            let clone_subsume = if can_subsume {
                quote! {
                    deferred_subsumes: self.deferred_subsumes.clone(),
                    uprooted_buf: self.uprooted_buf.clone(),
                    cp_frames: Vec::new(),
                    cp_undo_vec: Vec::new(),
                    cp_undo_all: Vec::new(),
                    cp_saved_live_keys: None,
                    cp_all_rebuilt: false,
                }
            } else {
                quote! {
                    cp_frames: Vec::new(),
                    cp_undo_vec: Vec::new(),
                    cp_undo_all: Vec::new(),
                    cp_saved_live_keys: None,
                    cp_all_rebuilt: false,
                }
            };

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
            let v_is_root = if val_is_symbolic {
                let v_uf = ident::type_uf(v_type);
                quote! { uf.#v_uf.is_root_mut(&mut x1_cur) }
            } else {
                quote! { true }
            };

            let bump_k = bump_raw_sym(ColumnId(0), quote!(k));
            let bump_v = bump_sym(ColumnId(1), quote!(v));
            let bump_y1 = bump_sym(ColumnId(1), quote!((*y1)));

            let update_begin_impl = quote! {
                for &(x0, mut x1) in insertions {
                    let k = uf.#k_uf.find_root_imm(x0.id);
                    let k_idx = k.0 as usize;
                    if k_idx >= self.fd_vec.len() {
                        self.fd_vec.resize(k_idx + 1, None);
                    }
                    let __cp_old = self.fd_vec[k_idx];
                    if let Some(#occ_pat) = &mut self.fd_vec[k_idx] {
                        let changed = false;
                        #merge_stmt
                        if changed {
                            if !self.cp_frames.is_empty() {
                                self.cp_undo_vec.push((k.0, __cp_old));
                            }
                            #bump_y1
                            let __old_ts = *timestamp;
                            if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                self.dirty_since_ts = __old_ts;
                            }
                            *timestamp = latest_timestamp;
                            self.new.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), *y1));
                            self.dirty = true;
                            self.all_needs_rebuild = true;
                            #push_tightened_on_merge
                        }
                    } else {
                        let v = #find_v;
                        if !self.cp_frames.is_empty() {
                            self.cp_undo_vec.push((k.0, None));
                        }
                        #bump_k
                        #bump_v
                        self.fd_vec[k_idx] = Some(#vac_val);
                        self.live_keys.push(k);
                        self.new.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), v));
                        self.dirty = true;
                    }
                }
            };

            let update_impl = if can_subsume {
                quote! {
                    if #no_fresh_uprooted {
                        return false;
                    }
                    #(#update_num_uprooted)*
                    if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                        self.cp_saved_live_keys = Some(self.live_keys.clone());
                    }
                    self.live_keys.retain(|&x0| {
                        if uf.#k_uf.is_root(x0) {
                            true
                        } else {
                            let __old_slot = self.fd_vec[x0.0 as usize].take();
                            if !self.cp_frames.is_empty() {
                                self.cp_undo_vec.push((x0.0, __old_slot));
                            }
                            let (mut x1_cur, _ts, subsumed,) = __old_slot.unwrap();
                            let _ = #v_is_root;
                            let k_new = uf.#k_uf.find_root_imm(x0);
                            self.uprooted_buf.push((k_new, x1_cur, subsumed,));
                            false
                        }
                    });
                    if !self.uprooted_buf.is_empty() {
                        self.dirty = true;
                        self.all_needs_rebuild = true;
                        let mut __buf = std::mem::take(&mut self.uprooted_buf);
                        for (k, mut x1, was_subsumed,) in __buf.drain(..) {
                            let k = uf.#k_uf.find_root_imm(k);
                            let k_idx = k.0 as usize;
                            if k_idx >= self.fd_vec.len() {
                                self.fd_vec.resize(k_idx + 1, None);
                            }
                            let __cp_old = self.fd_vec[k_idx];
                            if let Some((y1, timestamp, subsumed,)) = &mut self.fd_vec[k_idx] {
                                let changed = false;
                                #merge_stmt
                                let __revived = *subsumed && !was_subsumed;
                                if __revived {
                                    *subsumed = false;
                                }
                                if changed || __revived {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_vec.push((k.0, __cp_old));
                                    }
                                    #bump_y1
                                    *timestamp = latest_timestamp;
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    #push_tightened_on_merge
                                }
                            } else {
                                let v = #find_v;
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_vec.push((k.0, None));
                                }
                                #bump_k
                                #bump_v
                                self.fd_vec[k_idx] = Some((v, latest_timestamp, was_subsumed,));
                                self.live_keys.push(k);
                                self.dirty = true;
                            }
                        }
                        self.uprooted_buf = __buf;
                        true
                    } else {
                        false
                    }
                }
            } else {
                let record_uproot_new_root = if is_analysis_target {
                    quote! {
                        for &(k_uproot, _) in &insertions[offset..] {
                            let k_root = uf.#k_uf.find_root_imm(k_uproot.id);
                            if self.fd_vec.get(k_root.0 as usize).copied().flatten().is_none() {
                                self.tightened_keys.push(k_root);
                            }
                        }
                    }
                } else {
                    quote! {}
                };
                let fast_uproot_scan = if !val_is_symbolic {
                    quote! {
                        if uf.#k_uf.tick_uprooted().len().saturating_mul(8) < self.live_keys.len() {
                            for &raw_id in uf.#k_uf.tick_uprooted() {
                                let k = #k_raw_ty(raw_id);
                                if uf.#k_uf.is_root(k) {
                                    if let Some(&(x1_cur, __old_ts,)) = self.fd_vec.get(raw_id as usize).and_then(|s| s.as_ref()) {
                                        if !self.cp_frames.is_empty() {
                                            self.cp_undo_vec.push((raw_id, Some((x1_cur, __old_ts,))));
                                        }
                                        if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                            self.dirty_since_ts = __old_ts;
                                        }
                                        self.fd_vec[raw_id as usize] = Some((x1_cur, latest_timestamp,));
                                        self.new.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), x1_cur));
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                    }
                                } else if let Some(slot) = self.fd_vec.get_mut(raw_id as usize)
                                    && let Some((x1_cur, __old_ts,)) = slot.take()
                                {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_vec.push((raw_id, Some((x1_cur, __old_ts,))));
                                    }
                                    if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                        self.dirty_since_ts = __old_ts;
                                    }
                                    self.dead_keys += 1;
                                    let k_new = uf.#k_uf.find_root_imm(k);
                                    insertions.push((runtime::Applied::new(k_new, uf.#k_uf.live_slots(k_new)), x1_cur));
                                }
                            }
                            if self.dead_keys.saturating_mul(4) >= self.live_keys.len() {
                                if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                                    self.cp_saved_live_keys = Some(self.live_keys.clone());
                                }
                                self.live_keys.retain(|&x0| self.fd_vec[x0.0 as usize].is_some());
                                self.dead_keys = 0;
                            }
                        } else {
                            let mut __min_dirty_ts = self.dirty_since_ts;
                            if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                                self.cp_saved_live_keys = Some(self.live_keys.clone());
                            }
                            self.live_keys.retain(|&x0| {
                                let Some((mut x1_cur, __old_ts,)) = self.fd_vec[x0.0 as usize] else {
                                    return false;
                                };
                                if uf.#k_uf.is_root(x0) & #v_is_root {
                                    true
                                } else {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_vec.push((x0.0, self.fd_vec[x0.0 as usize]));
                                    }
                                    if __min_dirty_ts.0 == 0 || __old_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = __old_ts;
                                    }
                                    self.fd_vec[x0.0 as usize] = None;
                                    let k_new = uf.#k_uf.find_root_imm(x0);
                                    insertions.push((runtime::Applied::new(k_new, uf.#k_uf.live_slots(k_new)), x1_cur));
                                    false
                                }
                            });
                            self.dirty_since_ts = __min_dirty_ts;
                            self.dead_keys = 0;
                        }
                    }
                } else {
                    quote! {
                        let mut __min_dirty_ts = self.dirty_since_ts;
                        if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                            self.cp_saved_live_keys = Some(self.live_keys.clone());
                        }
                        self.live_keys.retain(|&x0| {
                            let Some((mut x1_cur, __old_ts,)) = self.fd_vec[x0.0 as usize] else {
                                return false;
                            };
                            if uf.#k_uf.is_root(x0) & #v_is_root {
                                true
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_vec.push((x0.0, self.fd_vec[x0.0 as usize]));
                                }
                                if __min_dirty_ts.0 == 0 || __old_ts.0 < __min_dirty_ts.0 {
                                    __min_dirty_ts = __old_ts;
                                }
                                self.fd_vec[x0.0 as usize] = None;
                                let k_new = uf.#k_uf.find_root_imm(x0);
                                insertions.push((runtime::Applied::new(k_new, uf.#k_uf.live_slots(k_new)), x1_cur));
                                false
                            }
                        });
                        self.dirty_since_ts = __min_dirty_ts;
                        self.dead_keys = 0;
                    }
                };
                quote! {
                    if #no_fresh_uprooted {
                        return false;
                    }
                    let offset = insertions.len();
                    #(#update_num_uprooted)*
                    #fast_uproot_scan
                    if insertions.len() > offset {
                        self.dirty = true;
                        self.all_needs_rebuild = true;
                        #record_uproot_new_root
                        self.update_begin(&insertions[offset..], uf, ctx, latest_timestamp);
                        true
                    } else {
                        false
                    }
                }
            };

            let rebuild_body = if can_subsume {
                quote! {
                    if self.dead_keys > 0 {
                        self.live_keys.retain(|&x0| self.fd_vec[x0.0 as usize].is_some());
                        self.dead_keys = 0;
                    }
                    for &x0 in &self.live_keys {
                        if let Some((x1, timestamp, subsumed,)) = self.fd_vec[x0.0 as usize] {
                            if !subsumed {
                                let app_k = runtime::Applied::new(x0, uf.#k_uf.live_slots(x0));
                                if timestamp == latest_timestamp {
                                    self.new.push((app_k, x1));
                                }
                                self.all.push((app_k, x1, timestamp,));
                            }
                        }
                    }
                }
            } else {
                quote! {
                    if self.dead_keys > 0 {
                        self.live_keys.retain(|&x0| self.fd_vec[x0.0 as usize].is_some());
                        self.dead_keys = 0;
                    }
                    for &x0 in &self.live_keys {
                        if let Some((x1, timestamp,)) = self.fd_vec[x0.0 as usize] {
                            let app_k = runtime::Applied::new(x0, uf.#k_uf.live_slots(x0));
                            if timestamp == latest_timestamp {
                                self.new.push((app_k, x1));
                            }
                            self.all.push((app_k, x1, timestamp,));
                        }
                    }
                }
            };

            let subsume_methods = if can_subsume {
                quote! {
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn apply_subsumes_raw(&mut self, subsumes: &mut Vec<(#k_col_ty,)>) {
                        for (x0,) in subsumes.drain(..) {
                            if let Some(__slot) = self.fd_vec.get_mut(x0.id.0 as usize)
                                && let Some((_, _ts, subsumed,)) = __slot
                            {
                                if !*subsumed {
                                    if !self.cp_frames.is_empty() {
                                        let __old = *__slot;
                                        self.cp_undo_vec.push((x0.id.0, __old));
                                    }
                                    *subsumed = true;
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
                            let k = uf.#k_uf.find_root_imm(x0.id);
                            if let Some(__slot) = self.fd_vec.get_mut(k.0 as usize)
                                && let Some((_, _ts, subsumed,)) = __slot
                            {
                                if !*subsumed {
                                    if !self.cp_frames.is_empty() {
                                        let __old = *__slot;
                                        self.cp_undo_vec.push((k.0, __old));
                                    }
                                    *subsumed = true;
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
                quote! {
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn apply_deletes(&mut self, deletes: &mut Vec<(#k_col_ty,)>, uf: &mut Unification) -> bool {
                        let mut removed = false;
                        for (x0,) in deletes.drain(..) {
                            let k = uf.#k_uf.find_root_imm(x0.id);
                            if let Some(slot) = self.fd_vec.get_mut(k.0 as usize) {
                                if let Some(__old) = slot.take() {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_vec.push((k.0, Some(__old)));
                                    }
                                    let __old_ts = __old.1;
                                    if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                        self.dirty_since_ts = __old_ts;
                                    }
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    removed = true;
                                }
                            }
                        }
                        if removed {
                            if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                                self.cp_saved_live_keys = Some(self.live_keys.clone());
                            }
                            self.live_keys.retain(|&k| self.fd_vec[k.0 as usize].is_some());
                        }
                        removed
                    }
                }
            } else {
                quote! {}
            };

            let analysis_extras = if is_analysis_target {
                quote! {
                    #[allow(dead_code)]
                    #[inline]
                    pub fn get_analysis(&self, k: #k_raw_ty) -> Option<#v_ty> {
                        self.fd_vec.get(k.0 as usize).copied().flatten().map(|(v, ..)| v)
                    }
                    #[allow(dead_code, unused_variables, clippy::panic, clippy::unwrap_used)]
                    #[inline(never)]
                    pub(crate) fn set_analysis(
                        &mut self,
                        k: #k_raw_ty,
                        mut x1: #v_ty,
                        uf: &mut Unification,
                        ctx: &mut #ctx_ty,
                        latest_timestamp: TimeStamp,
                    ) -> (bool, bool) {
                        let k_idx = k.0 as usize;
                        if k_idx >= self.fd_vec.len() {
                            self.fd_vec.resize(k_idx + 1, None);
                        }
                        let __cp_old = self.fd_vec[k_idx];
                        if let Some(#occ_pat) = &mut self.fd_vec[k_idx] {
                            let changed = false;
                            #merge_stmt
                            if changed {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_vec.push((k.0, __cp_old));
                                }
                                #bump_y1
                                let __old_ts = *timestamp;
                                if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                    self.dirty_since_ts = __old_ts;
                                }
                                *timestamp = latest_timestamp;
                                self.new.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), *y1));
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                (true, true)
                            } else {
                                (false, false)
                            }
                        } else {
                            let v = #find_v;
                            if !self.cp_frames.is_empty() {
                                self.cp_undo_vec.push((k.0, None));
                            }
                            #bump_k
                            #bump_v
                            self.fd_vec[k_idx] = Some(#vac_val);
                            self.live_keys.push(k);
                            self.new.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), v));
                            self.dirty = true;
                            (true, false)
                        }
                    }
                }
            } else {
                quote! {}
            };

            let raw_lookup = quote! { self.fd_vec.get(x0.id.0 as usize).copied().flatten() };
            let (iter_all_body, iter_old_body) = if can_subsume {
                (
                    quote! { #raw_lookup.into_iter().filter_map(|(x1, _ts, sub,)| (!sub).then_some((x1,))) },
                    quote! { #raw_lookup.into_iter().filter_map(move |(x1, ts, sub,)| (!sub && ts <= since).then_some((x1,))) },
                )
            } else {
                (
                    quote! { #raw_lookup.into_iter().map(|(x1, _ts,)| (x1,)) },
                    quote! { #raw_lookup.into_iter().filter_map(move |(x1, ts,)| (ts <= since).then_some((x1,))) },
                )
            };

            let agg_target_method = if is_aggregate_target {
                let read_old = if can_subsume {
                    quote! { self.fd_vec[k.0 as usize].take().map(|(v, ts, _)| (v, ts)) }
                } else {
                    quote! { self.fd_vec[k.0 as usize].take() }
                };
                let old_entry = if can_subsume {
                    quote! { Some((v, old_ts, false,)) }
                } else {
                    quote! { Some((v, old_ts,)) }
                };
                let new_entry = if can_subsume {
                    quote! { Some((v, latest_timestamp, false,)) }
                } else {
                    quote! { Some((v, latest_timestamp,)) }
                };
                quote! {
                    #[allow(dead_code, clippy::unwrap_used)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        let old_live = std::mem::take(&mut self.live_keys);
                        if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                            self.cp_saved_live_keys = Some(old_live.clone());
                        }
                        let mut old_map: runtime::HashMap<#k_raw_ty, (#v_ty, TimeStamp)> =
                            runtime::HashMap::with_capacity_and_hasher(old_live.len(), Default::default());
                        for k in old_live {
                            let __raw_old = self.fd_vec[k.0 as usize];
                            if let Some((v, ts)) = #read_old {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_vec.push((k.0, __raw_old));
                                }
                                old_map.insert(k, (v, ts));
                            }
                        }
                        self.new.clear();
                        let mut __changed = false;
                        let mut __rebuilt: Vec<(#k_col_ty, #v_ty, TimeStamp)> = Vec::with_capacity(rows.len());
                        for (app_k, v) in rows {
                            let k = app_k.id;
                            #bump_k
                            #bump_v
                            let idx = k.0 as usize;
                            if idx >= self.fd_vec.len() {
                                self.fd_vec.resize(idx + 1, None);
                            }
                            let ts = if let Some((old_v, old_ts)) = old_map.remove(&k)
                                && old_v == v
                            {
                                self.fd_vec[idx] = #old_entry;
                                old_ts
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_vec.push((k.0, None));
                                }
                                __changed = true;
                                self.fd_vec[idx] = #new_entry;
                                self.new.push((app_k, v));
                                latest_timestamp
                            };
                            self.live_keys.push(k);
                            __rebuilt.push((app_k, v, ts));
                        }
                        if !old_map.is_empty() {
                            __changed = true;
                        }
                        if __changed {
                            if !self.cp_frames.is_empty() {
                                self.cp_all_rebuilt = true;
                            }
                            self.all = __rebuilt;
                            self.new.sort_unstable();
                            self.all.sort_unstable_by_key(|&(_, _, ts,)| ts.0);
                            self.last_modified = latest_timestamp;
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                        #set_agg_changed
                        __changed
                    }
                }
            } else {
                quote! {}
            };

            quote! {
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
                    #subsume_methods
                    #delete_method
                    #analysis_extras
                    #aggregate_source_method
                    #agg_target_method
                    #[allow(dead_code, unused_variables)]
                    #[inline]
                    pub(crate) fn checkpoint(&mut self, cp_ts: TimeStamp) {
                        self.cp_frames.push((
                            cp_ts,
                            self.fd_vec.len(),
                            self.live_keys.len(),
                            self.dead_keys,
                            self.all.len(),
                            self.last_modified,
                            self.cp_undo_vec.len(),
                            self.cp_undo_all.len(),
                            self.cp_all_rebuilt,
                            (#(self.#max_sym_fields,)*),
                        ));
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn commit_checkpoint(&mut self) {
                        self.cp_frames.pop();
                        if self.cp_frames.is_empty() {
                            self.cp_undo_vec.clear();
                            self.cp_undo_all.clear();
                            self.cp_saved_live_keys = None;
                            self.cp_all_rebuilt = false;
                        }
                    }
                    #[allow(dead_code, unused_variables)]
                    #[inline(never)]
                    pub(crate) fn rollback(&mut self, uf: &Unification) {
                        let Some((
                            cp_ts,
                            saved_fd_len,
                            saved_live_len,
                            saved_dead,
                            saved_all_len,
                            saved_last_mod,
                            undo_vec_pos,
                            undo_all_pos,
                            prev_all_rebuilt,
                            (#(#max_sym_fields,)*),
                        )) = self.cp_frames.pop()
                        else {
                            return;
                        };
                        let touched = self.cp_undo_vec.len() > undo_vec_pos
                            || self.cp_undo_all.len() > undo_all_pos
                            || self.all.len() != saved_all_len
                            || self.cp_all_rebuilt;
                        for (idx, old) in self.cp_undo_vec.drain(undo_vec_pos..).rev() {
                            if (idx as usize) < saved_fd_len {
                                self.fd_vec[idx as usize] = old;
                            }
                        }
                        self.fd_vec.truncate(saved_fd_len);
                        if self.cp_frames.is_empty() {
                            if let Some(saved_live) = self.cp_saved_live_keys.take() {
                                self.live_keys = saved_live;
                            } else if self.live_keys.len() > saved_live_len {
                                self.live_keys.truncate(saved_live_len);
                            }
                        } else if self.live_keys.len() > saved_live_len {
                            self.live_keys.truncate(saved_live_len);
                        }
                        self.dead_keys = saved_dead;
                        if self.cp_all_rebuilt {
                            self.all.clear();
                            if #can_subsume {
                                for &x0 in &self.live_keys {
                                    if let Some((x1, ts, ..)) = self.fd_vec[x0.0 as usize] {
                                        let __skip = {
                                            // keep non-subsumed only
                                            false
                                        };
                                        let _ = __skip;
                                        let app_k = runtime::Applied::new(x0, uf.#k_uf.live_slots(x0));
                                        self.all.push((app_k, x1, ts,));
                                    }
                                }
                            } else {
                                for &x0 in &self.live_keys {
                                    if let Some((x1, ts, ..)) = self.fd_vec[x0.0 as usize] {
                                        let app_k = runtime::Applied::new(x0, uf.#k_uf.live_slots(x0));
                                        self.all.push((app_k, x1, ts,));
                                    }
                                }
                            }
                            self.all.sort_unstable_by_key(|&(_, _, ts,)| ts.0);
                            self.cp_undo_all.truncate(undo_all_pos);
                        } else if self.cp_undo_all.len() > undo_all_pos {
                            let cut = self.all.partition_point(|&(_, _, ts,)| ts <= cp_ts);
                            self.all.truncate(cut);
                            let mut min_ts = TimeStamp(u32::MAX);
                            for row in self.cp_undo_all.drain(undo_all_pos..) {
                                let (_, _, ts,) = row;
                                if ts <= cp_ts {
                                    if ts.0 < min_ts.0 {
                                        min_ts = ts;
                                    }
                                    self.all.push(row);
                                }
                            }
                            if min_ts.0 != u32::MAX {
                                let sort_start = self.all.partition_point(|&(_, _, ts,)| ts < min_ts);
                                self.all[sort_start..].sort_unstable_by_key(|&(_, _, ts,)| ts.0);
                            }
                        } else if self.all.len() > saved_all_len {
                            self.all.truncate(saved_all_len);
                        }
                        self.cp_all_rebuilt = prev_all_rebuilt;
                        self.new.clear();
                        self.last_modified = saved_last_mod;
                        if cp_ts.0 > 0 && saved_last_mod == cp_ts {
                            let start = self.all.partition_point(|&(_, _, ts,)| ts < cp_ts);
                            self.new.extend(self.all[start..].iter().copied().map(|(x0, x1, _ts,)| (x0, x1)));
                        }
                        #(self.#max_sym_fields = #max_sym_fields;)*
                        #(#reset_num_uprooted)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        self.dirty_since_ts = TimeStamp(0);
                        #clear_analysis_target
                        #clear_analysis_source
                        if touched {
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub fn get(&self, (x0,): (#k_col_ty,)) -> Option<#v_ty> {
                        self.#iter_all_ident((x0,)).next().map(|(v,)| v)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #iter_all_ident(&self, (x0,): (#k_col_ty,)) -> impl Iterator<Item = (#v_ty,)> + use<'_> {
                        #iter_all_body
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #iter_old_ident(&self, (x0,): (#k_col_ty,), since: TimeStamp) -> impl Iterator<Item = (#v_ty,)> + use<'_> {
                        #iter_old_body
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #check_ident(&self, key: (#k_col_ty,)) -> bool {
                        self.#iter_all_ident(key).next().is_some()
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #check_old_ident(&self, key: (#k_col_ty,), since: TimeStamp) -> bool {
                        self.#iter_old_ident(key, since).next().is_some()
                    }
                    #(#secondary_query_methods)*
                    #(#secondary_deferred_methods)*
                }
                impl Clone for #rel_ty {
                    #[inline(never)]
                    fn clone(&self) -> Self {
                        Self {
                            new: self.new.clone(),
                            all: self.all.clone(),
                            last_modified: self.last_modified,
                            fd_vec: self.fd_vec.clone(),
                            live_keys: self.live_keys.clone(),
                            dead_keys: self.dead_keys,
                            #clone_subsume
                            #(#secondary_field_idents: self.#secondary_field_idents.clone(),)*
                            #(#secondary_deferred_flags: self.#secondary_deferred_flags,)*
                            #clone_analysis_target
                            #clone_analysis_source
                            #clone_aggregate_source
                            #(#uf_num_uprooted_at_latest_retain: self.#uf_num_uprooted_at_latest_retain,)*
                            #(#max_sym_fields: self.#max_sym_fields,)*
                            dirty: self.dirty,
                            all_needs_rebuild: self.all_needs_rebuild,
                            dirty_since_ts: self.dirty_since_ts,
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
                    fn new() -> Self { Self::default() }
                    #[inline(never)]
                    fn clear(&mut self) {
                        self.new.clear();
                        self.all.clear();
                        self.last_modified = TimeStamp(0);
                        self.fd_vec.clear();
                        self.live_keys.clear();
                        self.dead_keys = 0;
                        #clear_subsume
                        #(self.#secondary_field_idents.clear();)*
                        #(self.#secondary_deferred_flags = 0;)*
                        #clear_analysis_target
                        #clear_analysis_source
                        #clear_aggregate_source
                        #(#reset_num_uprooted)*
                        #(self.#max_sym_fields = 0;)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        self.dirty_since_ts = TimeStamp(0);
                    }
                    #[inline(never)]
                    fn release(&mut self) { *self = Self::default(); }
                    fn has_new(&self) -> bool { !self.new.is_empty() }
                    fn last_modified(&self) -> TimeStamp { self.last_modified }
                    fn clear_new(&mut self) {
                        self.new.clear();
                        #clear_analysis_target
                        #clear_analysis_source
                        self.all_needs_rebuild = false;
                    }
                    fn iter_new(&self) -> impl '_ + Iterator<Item = Self::Row> { self.new.iter().copied() }
                    fn iter_all(&self) -> impl '_ + Iterator<Item = Self::Row> {
                        self.all.iter().copied().map(|(#(#all_cols,)* _ts,)| (#(#all_cols,)*))
                    }
                    fn iter_since(&self, since: TimeStamp, latest_timestamp: TimeStamp) -> impl '_ + Iterator<Item = Self::Row> {
                        let empty = since >= latest_timestamp;
                        let fast = !empty && since.0.checked_add(1) == Some(latest_timestamp.0);
                        let fast_iter = fast.then(|| self.new.iter().copied()).into_iter().flatten();
                        let slow_iter = (!empty && !fast)
                            .then(|| {
                                let start = self.all.partition_point(|&(#(#all_cols,)* ts,)| ts <= since);
                                self.all[start..].iter().copied().map(|(#(#all_cols,)* _ts,)| (#(#all_cols,)*))
                            })
                            .into_iter()
                            .flatten();
                        fast_iter.chain(slow_iter)
                    }
                    fn len(&self) -> usize { self.all.len() }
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
                            if !#can_subsume && self.all.len() > 64 {
                                let __old_all_len = self.all.len();
                                let mut __any_live_sec = false;
                                #(__any_live_sec |= self.#secondary_catchup_fns(__old_all_len);)*
                                let __keep_prefix = if __dirty_since.0 == 0 {
                                    __old_all_len
                                } else {
                                    self.all.partition_point(|&(_, _, ts,)| ts < __dirty_since)
                                };
                                let mut __removed = Vec::new();
                                let mut __write = __keep_prefix;
                                for __read in __keep_prefix..__old_all_len {
                                    let __row = self.all[__read];
                                    let (x0, _, ts,) = __row;
                                    let __keep = self.fd_vec
                                        .get(x0.id.0 as usize)
                                        .copied()
                                        .flatten()
                                        .is_some_and(|(_, cur_ts, ..)| cur_ts == ts)
                                        && x0.map == uf.#k_uf.live_slots(x0.id);
                                    if __keep {
                                        self.all[__write] = __row;
                                        __write += 1;
                                    } else {
                                        if let Some(&(cp_ts, ..)) = self.cp_frames.last()
                                            && ts <= cp_ts
                                        {
                                            self.cp_undo_all.push(__row);
                                        }
                                        if __any_live_sec {
                                            __removed.push(__row);
                                        }
                                    }
                                }
                                self.all.truncate(__write);
                                self.new.sort_unstable_by_key(|&(x0, _)| x0.id);
                                self.new.dedup_by_key(|(x0, _)| x0.id);
                                self.new.retain_mut(|(x0, x1)| {
                                    if let Some((cur_v, cur_ts, ..)) =
                                        self.fd_vec.get(x0.id.0 as usize).copied().flatten()
                                        && cur_ts == latest_timestamp
                                    {
                                        *x0 = runtime::Applied::new(x0.id, uf.#k_uf.live_slots(x0.id));
                                        *x1 = cur_v;
                                        true
                                    } else {
                                        false
                                    }
                                });
                                self.new.sort_unstable();
                                self.all.extend(self.new.iter().copied().map(|(x0, x1)| (x0, x1, latest_timestamp,)));
                                let __new_all_len = self.all.len();
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, _, ts,)| ts);
                                #(self.#secondary_apply_diff_fns(&__removed, &[], latest_timestamp, __old_all_len, __new_all_len);)*
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_all_rebuilt = true;
                                }
                                self.new.clear();
                                self.all.clear();
                                #rebuild_body
                                self.new.sort_unstable();
                                self.all.sort_unstable_by_key(|&(_, _, ts,)| ts.0);
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, _, ts,)| ts);
                                #(self.#secondary_deferred_flags = usize::MAX;)*
                            }
                        } else {
                            self.dirty_since_ts = TimeStamp(0);
                            self.new.sort_unstable();
                            self.all.extend(self.new.iter().copied().map(|(x0, x1)| (x0, x1, latest_timestamp,)));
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
                }
            }
        }
        SlottedPrimaryKind::HashMapFd {
            primary_index,
            key_columns,
            value_columns,
        } => {
            let field_ident = ident::index_field(&index_to_info[primary_index]);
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
                quote! {
                    if self.cp_frames.is_empty()
                        && self.child_parents.entries_len() > self.#field_ident.len().saturating_mul(4).max(256)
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
                if has_child_parents {
                    (
                        quote! { self.child_parents.checkpoint(); },
                        quote! { self.child_parents.commit_checkpoint(); },
                        quote! { self.child_parents.rollback(); },
                    )
                } else {
                    (quote! {}, quote! {}, quote! {})
                };
            let primary_fields = if can_subsume {
                quote! {
                    #serde_map
                    #field_ident: runtime::HashMap<(#(#key_ty,)*), #hm_entry_ty>,
                    #child_parents_field
                    #serde_skip
                    deferred_subsumes: Vec<(#(#key_ty,)*)>,
                    #serde_skip
                    uprooted_buf: Vec<(<Self as Relation>::Row, bool,)>,
                    #serde_skip
                    cp_frames: Vec<(TimeStamp, usize, TimeStamp, usize, usize, usize, bool, (#(#max_sym_u32,)*))>,
                    #serde_skip
                    cp_undo_map: Vec<((#(#key_ty,)*), Option<#hm_entry_ty>)>,
                    #serde_skip
                    cp_undo_all: Vec<(#(#col_ty,)* TimeStamp,)>,
                    #serde_skip
                    cp_undo_replaced: Vec<((#(#col_ty,)* TimeStamp,), (#(#col_ty,)* TimeStamp,))>,
                    #serde_skip
                    cp_all_rebuilt: bool,
                }
            } else {
                quote! {
                    #serde_map
                    #field_ident: runtime::HashMap<(#(#key_ty,)*), #hm_entry_ty>,
                    #child_parents_field
                    #serde_skip
                    cp_frames: Vec<(TimeStamp, usize, TimeStamp, usize, usize, usize, bool, (#(#max_sym_u32,)*))>,
                    #serde_skip
                    cp_undo_map: Vec<((#(#key_ty,)*), Option<#hm_entry_ty>)>,
                    #serde_skip
                    cp_undo_all: Vec<(#(#col_ty,)* TimeStamp,)>,
                    #serde_skip
                    cp_undo_replaced: Vec<((#(#col_ty,)* TimeStamp,), (#(#col_ty,)* TimeStamp,))>,
                    #serde_skip
                    cp_all_rebuilt: bool,
                }
            };
            let clear_subsume = if can_subsume {
                quote! {
                    self.deferred_subsumes.clear();
                    self.uprooted_buf.clear();
                    self.cp_frames.clear();
                    self.cp_undo_map.clear();
                    self.cp_undo_all.clear();
                    self.cp_undo_replaced.clear();
                    self.cp_all_rebuilt = false;
                }
            } else {
                quote! {
                    self.cp_frames.clear();
                    self.cp_undo_map.clear();
                    self.cp_undo_all.clear();
                    self.cp_undo_replaced.clear();
                    self.cp_all_rebuilt = false;
                }
            };
            let clone_subsume = if can_subsume {
                quote! {
                    deferred_subsumes: self.deferred_subsumes.clone(),
                    uprooted_buf: self.uprooted_buf.clone(),
                    cp_frames: Vec::new(),
                    cp_undo_map: Vec::new(),
                    cp_undo_all: Vec::new(),
                    cp_undo_replaced: Vec::new(),
                    cp_all_rebuilt: false,
                }
            } else {
                quote! {
                    cp_frames: Vec::new(),
                    cp_undo_map: Vec::new(),
                    cp_undo_all: Vec::new(),
                    cp_undo_replaced: Vec::new(),
                    cp_all_rebuilt: false,
                }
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

            let update_begin_impl = if can_subsume {
                quote! {
                    for &(#(mut #columns,)*) in insertions {
                        let __raw_key = (#(#key_ident,)*);
                        let (_num_pub, __shape_map, __canon_key) = Self::normalize_keys(__raw_key, uf);
                        let (#(#key_ident,)*) = __canon_key;
                        let mut __check_revive = false;
                        match self.#field_ident.entry(__canon_key) {
                            runtime::HashMapEntry::Occupied(mut entry) => {
                                let __cp_old = *entry.get();
                                let (#(#val_y,)* timestamp, subsumed,) = entry.get_mut();
                                let changed = false;
                                #merge_stmts
                                if changed {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_map.push((__canon_key, Some(__cp_old)));
                                    }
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
                                if *subsumed && __raw_key != __canon_key && #key_has_fresh_uproots {
                                    __check_revive = true;
                                }
                            }
                            runtime::HashMapEntry::Vacant(entry) => {
                                #(#project_vacant_vals)*
                                entry.insert((#(#value_ident,)* latest_timestamp, false,));
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_map.push((__canon_key, None));
                                }
                                #push_child_parents
                                #bump_vacant_all
                                self.new.push((#(#columns,)*));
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
                                if let Some(__entry_ref) = self.#field_ident.get_mut(&__canon_key) {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_map.push((__canon_key, Some(*__entry_ref)));
                                    }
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
                    }
                }
            } else {
                quote! {
                    for &(#(mut #columns,)*) in insertions {
                        let (_num_pub, __shape_map, __canon_key) = Self::normalize_keys((#(#key_ident,)*), uf);
                        let (#(#key_ident,)*) = __canon_key;
                        match self.#field_ident.entry(__canon_key) {
                            runtime::HashMapEntry::Occupied(mut entry) => {
                                let __cp_old = *entry.get();
                                let (#(#val_y,)* timestamp,) = entry.get_mut();
                                let changed = false;
                                #merge_stmts
                                if changed {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_map.push((__canon_key, Some(__cp_old)));
                                    }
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
                                    self.new.push((#(#columns,)*));
                                    #push_source_occupied
                                }
                            }
                            runtime::HashMapEntry::Vacant(entry) => {
                                #(#project_vacant_vals)*
                                entry.insert((#(#value_ident,)* latest_timestamp,));
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_map.push((__canon_key, None));
                                }
                                #push_child_parents
                                #bump_vacant_all
                                self.new.push((#(#columns,)*));
                                #push_source_vacant
                                self.dirty = true;
                            }
                        }
                    }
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
                let (fast_body, slow_body) = if can_subsume {
                    (
                        quote! {
                            let __tick_len = uf.#out_uf.tick_uprooted().len();
                            for __ti in 0..__tick_len {
                                let __raw_u = uf.#out_uf.tick_uprooted()[__ti];
                                for __key in self.child_parents.iter(__raw_u) {
                                    let (#(#key_ident,)*) = __key;
                                    if #keys_are_canon {
                                        if let Some(__entry_ref) = self.#field_ident.get_mut(&__key) {
                                            let __cp_old = *__entry_ref;
                                            let (#(#val_y,)* __row_ts, subsumed,) = __entry_ref;
                                            if !(#vals_canon_check) {
                                                if !self.cp_frames.is_empty() {
                                                    self.cp_undo_map.push((__key, Some(__cp_old)));
                                                }
                                                __any_val_uprooted = true;
                                                if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                                    __min_dirty_ts = *__row_ts;
                                                }
                                                let (#(#value_ident,)*) = (#(*#val_y,)*);
                                                #record_val_uproot_parent
                                                if !*subsumed {
                                                    #push_source_occupied
                                                }
                                            }
                                        }
                                    } else if let Some(__removed_val) = self.#field_ident.remove(&__key) {
                                        if !self.cp_frames.is_empty() {
                                            self.cp_undo_map.push((__key, Some(__removed_val)));
                                        }
                                        let (#(#value_ident,)* __row_ts, subsumed,) = __removed_val;
                                        if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                            __min_dirty_ts = __row_ts;
                                        }
                                        self.uprooted_buf.push(((#(#columns,)*), subsumed,));
                                    }
                                }
                            }
                        },
                        quote! {
                            let __cp_active = !self.cp_frames.is_empty();
                            let __cp_undo_map = &mut self.cp_undo_map;
                            self.#field_ident.retain(|&(#(#key_ident,)*), __entry_ref| {
                                let __cp_old = *__entry_ref;
                                let (#(#val_y,)* __row_ts, subsumed,) = __entry_ref;
                                if #keys_are_canon {
                                    if !(#vals_canon_check) {
                                        if __cp_active {
                                            __cp_undo_map.push(((#(#key_ident,)*), Some(__cp_old)));
                                        }
                                        __any_val_uprooted = true;
                                        if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                            __min_dirty_ts = *__row_ts;
                                        }
                                        let (#(#value_ident,)*) = (#(*#val_y,)*);
                                        #record_val_uproot_parent
                                        if !*subsumed {
                                            #push_source_occupied
                                        }
                                    }
                                    true
                                } else {
                                    if __cp_active {
                                        __cp_undo_map.push(((#(#key_ident,)*), Some(__cp_old)));
                                    }
                                    if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = *__row_ts;
                                    }
                                    let (#(#value_ident,)*) = (#(*#val_y,)*);
                                    self.uprooted_buf.push(((#(#columns,)*), *subsumed,));
                                    false
                                }
                            });
                        },
                    )
                } else {
                    (
                        quote! {
                            let __tick_len = uf.#out_uf.tick_uprooted().len();
                            for __ti in 0..__tick_len {
                                let __raw_u = uf.#out_uf.tick_uprooted()[__ti];
                                for __key in self.child_parents.iter(__raw_u) {
                                    let (#(#key_ident,)*) = __key;
                                    if #keys_are_canon {
                                        if let Some(__entry_ref) = self.#field_ident.get_mut(&__key) {
                                            let __cp_old = *__entry_ref;
                                            let (#(#val_y,)* __row_ts,) = __entry_ref;
                                            if !(#vals_canon_check) {
                                                if !self.cp_frames.is_empty() {
                                                    self.cp_undo_map.push((__key, Some(__cp_old)));
                                                }
                                                __any_val_uprooted = true;
                                                if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                                    __min_dirty_ts = *__row_ts;
                                                }
                                                let (#(#value_ident,)*) = (#(*#val_y,)*);
                                                #record_val_uproot_parent
                                                #push_source_occupied
                                            }
                                        }
                                    } else if let Some(__removed_val) = self.#field_ident.remove(&__key) {
                                        if !self.cp_frames.is_empty() {
                                            self.cp_undo_map.push((__key, Some(__removed_val)));
                                        }
                                        let (#(#value_ident,)* __row_ts,) = __removed_val;
                                        if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                            __min_dirty_ts = __row_ts;
                                        }
                                        insertions.push((#(#columns,)*));
                                    }
                                }
                            }
                        },
                        quote! {
                            let __cp_active = !self.cp_frames.is_empty();
                            let __cp_undo_map = &mut self.cp_undo_map;
                            self.#field_ident.retain(|&(#(#key_ident,)*), __entry_ref| {
                                let __cp_old = *__entry_ref;
                                let (#(#val_y,)* __row_ts,) = __entry_ref;
                                if #keys_are_canon {
                                    if !(#vals_canon_check) {
                                        if __cp_active {
                                            __cp_undo_map.push(((#(#key_ident,)*), Some(__cp_old)));
                                        }
                                        __any_val_uprooted = true;
                                        if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                            __min_dirty_ts = *__row_ts;
                                        }
                                        let (#(#value_ident,)*) = (#(*#val_y,)*);
                                        #record_val_uproot_parent
                                        #push_source_occupied
                                    }
                                    true
                                } else {
                                    if __cp_active {
                                        __cp_undo_map.push(((#(#key_ident,)*), Some(__cp_old)));
                                    }
                                    if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = *__row_ts;
                                    }
                                    let (#(#value_ident,)*) = (#(*#val_y,)*);
                                    insertions.push((#(#columns,)*));
                                    false
                                }
                            });
                        },
                    )
                };
                quote! {
                    if (true #(&& uf.#other_ufs.num_uprooted() == 0)*)
                        && uf.#out_uf.tick_uprooted().len().saturating_mul(8) < self.#field_ident.len()
                    {
                        #fast_body
                    } else {
                        #slow_body
                    }
                }
            } else if can_subsume {
                quote! {
                    let __cp_active = !self.cp_frames.is_empty();
                    let __cp_undo_map = &mut self.cp_undo_map;
                    self.#field_ident.retain(|&(#(#key_ident,)*), __entry_ref| {
                        let __cp_old = *__entry_ref;
                        let (#(#val_y,)* __row_ts, subsumed,) = __entry_ref;
                        if #keys_are_canon {
                            if !(#vals_canon_check) {
                                if __cp_active {
                                    __cp_undo_map.push(((#(#key_ident,)*), Some(__cp_old)));
                                }
                                __any_val_uprooted = true;
                                if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                    __min_dirty_ts = *__row_ts;
                                }
                                let (#(#value_ident,)*) = (#(*#val_y,)*);
                                #record_val_uproot_parent
                                if !*subsumed {
                                    #push_source_occupied
                                }
                            }
                            true
                        } else {
                            if __cp_active {
                                __cp_undo_map.push(((#(#key_ident,)*), Some(__cp_old)));
                            }
                            if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                __min_dirty_ts = *__row_ts;
                            }
                            let (#(#value_ident,)*) = (#(*#val_y,)*);
                            self.uprooted_buf.push(((#(#columns,)*), *subsumed,));
                            false
                        }
                    });
                }
            } else {
                quote! {
                    let __cp_active = !self.cp_frames.is_empty();
                    let __cp_undo_map = &mut self.cp_undo_map;
                    self.#field_ident.retain(|&(#(#key_ident,)*), __entry_ref| {
                        let __cp_old = *__entry_ref;
                        let (#(#val_y,)* __row_ts,) = __entry_ref;
                        if #keys_are_canon {
                            if !(#vals_canon_check) {
                                if __cp_active {
                                    __cp_undo_map.push(((#(#key_ident,)*), Some(__cp_old)));
                                }
                                __any_val_uprooted = true;
                                if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                    __min_dirty_ts = *__row_ts;
                                }
                                let (#(#value_ident,)*) = (#(*#val_y,)*);
                                #record_val_uproot_parent
                                #push_source_occupied
                            }
                            true
                        } else {
                            if __cp_active {
                                __cp_undo_map.push(((#(#key_ident,)*), Some(__cp_old)));
                            }
                            if __min_dirty_ts.0 == 0 || __row_ts.0 < __min_dirty_ts.0 {
                                __min_dirty_ts = *__row_ts;
                            }
                            let (#(#value_ident,)*) = (#(*#val_y,)*);
                            insertions.push((#(#columns,)*));
                            false
                        }
                    });
                }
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
                                    let __cp_old = *entry.get();
                                    let (#(#val_y,)* timestamp, subsumed,) = entry.get_mut();
                                    let changed = false;
                                    #merge_stmts
                                    let __revived = *subsumed && !was_subsumed;
                                    if __revived {
                                        *subsumed = false;
                                    }
                                    if changed || __revived {
                                        if !self.cp_frames.is_empty() {
                                            self.cp_undo_map.push((__canon_key, Some(__cp_old)));
                                        }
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
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_map.push((__canon_key, None));
                                    }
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
                quote! {
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn apply_subsumes_raw(&mut self, subsumes: &mut Vec<(#(#key_ty,)*)>) {
                        for key in subsumes.drain(..) {
                            if let Some(__entry_ref) = self.#field_ident.get_mut(&key) {
                                let __cp_old = *__entry_ref;
                                let (#subsume_val_pat __row_ts, subsumed,) = __entry_ref;
                                if !*subsumed {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_map.push((key, Some(__cp_old)));
                                    }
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
                    fn apply_subsumes_deferred(&mut self, uf: &mut Unification) {
                        for key in self.deferred_subsumes.drain(..) {
                            let (_num_pub, _shape_map, __canon_key) = Self::normalize_keys(key, uf);
                            if let Some(__entry_ref) = self.#field_ident.get_mut(&__canon_key) {
                                let __cp_old = *__entry_ref;
                                let (#subsume_val_pat __row_ts, subsumed,) = __entry_ref;
                                if !*subsumed {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_map.push((__canon_key, Some(__cp_old)));
                                    }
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
                quote! {
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn apply_deletes(&mut self, deletes: &mut Vec<(#(#key_ty,)*)>, uf: &mut Unification) -> bool {
                        let mut removed = false;
                        for key in deletes.drain(..) {
                            let (_num_pub, _shape_map, __canon_key) = Self::normalize_keys(key, uf);
                            if let Some(__removed_val) = self.#field_ident.remove(&__canon_key) {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_map.push((__canon_key, Some(__removed_val)));
                                }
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
                    if can_subsume {
                        quote! {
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
                                    if let Some(&(value, _ts, false,)) = self.#field_ident.get(&__key) {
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
                                #parent_root_body_sub
                            }
                        }
                    } else {
                        quote! {
                            #[allow(dead_code)]
                            #[inline]
                            pub(crate) fn is_key_live(&self, key: &(#(#key_ty,)*)) -> bool {
                                self.#field_ident.contains_key(key)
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
                                    if let Some(&(value, _ts,)) = self.#field_ident.get(&__key) {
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
                                #parent_root_body_plain
                            }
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
                    if can_subsume {
                        (
                            quote! {
                                fn serialize(&self, out: &mut Vec<(Self::Enode, Self::Eclass)>) {
                                    for (&(#(#key_ident,)*), &(value, _timestamp, subsumed,)) in self.#field_ident.iter() {
                                        if !subsumed {
                                            out.push((Enode::#rel_enode_ty(#(#key_ident.into(),)*), value.into()));
                                        }
                                    }
                                }
                            },
                            quote! {
                                #[allow(dead_code)]
                                pub fn for_each_enode(&self, mut f: impl FnMut(#out_ty, #sort_enode_ty)) {
                                    for (&(#(#key_ident,)*), &(value, _timestamp, subsumed,)) in self.#field_ident.iter() {
                                        if !subsumed {
                                            f(value, #sort_enode_ty::#rel_enode_ty(#(#key_ident,)*));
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
                                    for (#(#columns,)*) in self.iter_since(since, latest_timestamp) {
                                        f(#(#value_ident,)* #sort_enode_ty::#rel_enode_ty(#(#key_ident,)*));
                                    }
                                }
                            },
                        )
                    } else {
                        (
                            quote! {
                                fn serialize(&self, out: &mut Vec<(Self::Enode, Self::Eclass)>) {
                                    for (&(#(#key_ident,)*), &(value, _timestamp,)) in self.#field_ident.iter() {
                                        out.push((Enode::#rel_enode_ty(#(#key_ident.into(),)*), value.into()));
                                    }
                                }
                            },
                            quote! {
                                #[allow(dead_code)]
                                pub fn for_each_enode(&self, mut f: impl FnMut(#out_ty, #sort_enode_ty)) {
                                    for (&(#(#key_ident,)*), &(value, _timestamp,)) in self.#field_ident.iter() {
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
                    }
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
                    fn #entry_ident(&self, key: (#(#key_ty,)*), _delta: &mut Delta, uf: &mut Unification) -> (#(#val_ty,)*) {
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
                    fn #entry_ident(&self, key: (#(#key_ty,)*), delta: &mut Delta, uf: &mut Unification) -> (#(#val_ty,)*) {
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
                    fn #check_extra_ident(&self, (#(#arg,)*): (#(#arg_types,)*), uf: &mut Unification) -> bool {
                        self.#iter_all_ident((#(#key_ident,)*), uf)
                            .next()
                            .is_some_and(|(#(#val_alt,)*)| true #(&& #cmp_checks)*)
                    }
                    #[allow(dead_code)]
                    fn #check_extra_old_ident(&self, (#(#arg,)*): (#(#arg_types,)*), since: TimeStamp, uf: &mut Unification) -> bool {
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
                quote! {
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        let mut old_map = std::mem::take(&mut self.#field_ident);
                        if !self.cp_frames.is_empty() {
                            for (&k, &v) in &old_map {
                                self.cp_undo_map.push((k, Some(v)));
                            }
                        }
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
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_map.push((key, None));
                                }
                                __changed = true;
                                self.#field_ident.insert(key, #new_entry);
                                self.new.push((#(#columns,)*));
                            }
                        }
                        if !old_map.is_empty() {
                            __changed = true;
                        }
                        if __changed {
                            if !self.cp_frames.is_empty() {
                                self.cp_all_rebuilt = true;
                            }
                            self.all.clear();
                            for (&(#(#key_ident,)*), &#rebuild_pat) in self.#field_ident.iter() {
                                self.all.push((#(#columns,)* ts,));
                            }
                            self.new.sort_unstable();
                            self.all.sort_unstable_by_key(|&(#(#columns,)* ts,)| ts.0);
                            self.last_modified = latest_timestamp;
                            #(self.#secondary_deferred_flags = usize::MAX;)*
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

            quote! {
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
                    #subsume_methods
                    #delete_method
                    #analysis_source_extras
                    #best_source_extras
                    #aggregate_source_method
                    #agg_target_method
                    #for_each_enode_method
                    #[allow(dead_code, unused_variables)]
                    #[inline]
                    pub(crate) fn checkpoint(&mut self, cp_ts: TimeStamp) {
                        #cp_child_parents_chk
                        self.cp_frames.push((
                            cp_ts,
                            self.all.len(),
                            self.last_modified,
                            self.cp_undo_map.len(),
                            self.cp_undo_all.len(),
                            self.cp_undo_replaced.len(),
                            self.cp_all_rebuilt,
                            (#(self.#max_sym_fields,)*),
                        ));
                    }
                    #[allow(dead_code)]
                    #[inline]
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
                    #[inline(never)]
                    pub(crate) fn rollback(&mut self, _uf: &Unification) {
                        let Some((
                            cp_ts,
                            saved_all_len,
                            saved_last_mod,
                            undo_map_pos,
                            undo_all_pos,
                            undo_rep_pos,
                            prev_all_rebuilt,
                            (#(#max_sym_fields,)*),
                        )) = self.cp_frames.pop()
                        else {
                            return;
                        };
                        let touched = self.cp_undo_map.len() > undo_map_pos
                            || self.cp_undo_all.len() > undo_all_pos
                            || self.cp_undo_replaced.len() > undo_rep_pos
                            || self.all.len() != saved_all_len
                            || self.cp_all_rebuilt;
                        for (k, old) in self.cp_undo_map.drain(undo_map_pos..).rev() {
                            match old {
                                Some(v) => {
                                    self.#field_ident.insert(k, v);
                                }
                                None => {
                                    self.#field_ident.remove(&k);
                                }
                            }
                        }
                        #cp_child_parents_rb
                        if self.cp_all_rebuilt {
                            self.all.clear();
                            let latest_timestamp = TimeStamp(u32::MAX);
                            #rebuild_body
                            self.all.sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                            self.cp_undo_all.truncate(undo_all_pos);
                            self.cp_undo_replaced.truncate(undo_rep_pos);
                        } else {
                            let had_all_removed = self.cp_undo_all.len() > undo_all_pos;
                            let had_all_rep = self.cp_undo_replaced.len() > undo_rep_pos;
                            if had_all_removed || had_all_rep {
                                let cut = self.all.partition_point(|&(#(#all_cols,)* ts,)| ts <= cp_ts);
                                self.all.truncate(cut);
                                for (updated_row, orig_row) in self.cp_undo_replaced.drain(undo_rep_pos..).rev() {
                                    let (#(#all_cols,)* uts,) = updated_row;
                                    if uts <= cp_ts {
                                        let lo = self.all.partition_point(|&(#(#all_cols,)* ts,)| ts < uts);
                                        for slot in &mut self.all[lo..] {
                                            if *slot == updated_row {
                                                *slot = orig_row;
                                                break;
                                            }
                                            let (#(#all_cols,)* ts,) = *slot;
                                            if ts > uts {
                                                break;
                                            }
                                        }
                                    }
                                }
                                let mut min_ts = TimeStamp(u32::MAX);
                                for row in self.cp_undo_all.drain(undo_all_pos..) {
                                    let (#(#all_cols,)* ts,) = row;
                                    if ts <= cp_ts {
                                        if ts.0 < min_ts.0 {
                                            min_ts = ts;
                                        }
                                        self.all.push(row);
                                    }
                                }
                                if min_ts.0 != u32::MAX {
                                    let sort_start = self.all.partition_point(|&(#(#all_cols,)* ts,)| ts < min_ts);
                                    self.all[sort_start..].sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                                }
                            } else if self.all.len() > saved_all_len {
                                self.all.truncate(saved_all_len);
                            }
                        }
                        self.cp_all_rebuilt = prev_all_rebuilt;
                        self.new.clear();
                        self.last_modified = saved_last_mod;
                        if cp_ts.0 > 0 && saved_last_mod == cp_ts {
                            let start = self.all.partition_point(|&(#(#all_cols,)* ts,)| ts < cp_ts);
                            self.new.extend(self.all[start..].iter().copied().map(|(#(#all_cols,)* _ts,)| (#(#all_cols,)*)));
                        }
                        #(self.#max_sym_fields = #max_sym_fields;)*
                        #(#reset_num_uprooted)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        self.dirty_since_ts = TimeStamp(0);
                        #clear_analysis_target
                        #clear_analysis_source
                        #clear_best_dirty
                        if touched {
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn get_raw(&self, key: (#(#key_ty,)*), uf: &mut Unification) -> Option<(#(#val_ty,)*)> {
                        let (_num_pub, __shape_map, __canon_key) = Self::normalize_keys(key, uf);
                        self.#field_ident.get(&__canon_key).copied()
                            .map(|#raw_hit_pat| (#(#lift_val_exprs,)*))
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #iter_all_ident(&self, key: (#(#key_ty,)*), uf: &mut Unification) -> impl Iterator<Item = (#(#val_ty,)*)> + use<> {
                        let (_num_pub, __shape_map, __canon_key) = Self::normalize_keys(key, uf);
                        #live_hit_check.into_iter()
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #iter_old_ident(&self, key: (#(#key_ty,)*), since: TimeStamp, uf: &mut Unification) -> impl Iterator<Item = (#(#val_ty,)*)> + use<> {
                        let (_num_pub, __shape_map, __canon_key) = Self::normalize_keys(key, uf);
                        #old_hit_check.into_iter()
                    }
                    #entry_impl
                    #[allow(dead_code)]
                    #[inline]
                    fn #check_ident(&self, key: (#(#key_ty,)*), uf: &mut Unification) -> bool {
                        self.#iter_all_ident(key, uf).next().is_some()
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #check_old_ident(&self, key: (#(#key_ty,)*), since: TimeStamp, uf: &mut Unification) -> bool {
                        self.#iter_old_ident(key, since, uf).next().is_some()
                    }
                    #(#check_fns)*
                    #(#secondary_query_methods)*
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
                            #(#secondary_deferred_flags: self.#secondary_deferred_flags,)*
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
                impl Relation for #rel_ty {
                    type Row = (#(#col_ty,)*);
                    type Unification = Unification;
                    type Context = #ctx_ty;
                    type Enode = Enode;
                    type Eclass = Eclass;
                    const COST: u32 = #cost;
                    fn new() -> Self { Self::default() }
                    #[inline(never)]
                    fn clear(&mut self) {
                        self.new.clear();
                        self.all.clear();
                        self.last_modified = TimeStamp(0);
                        self.#field_ident.clear();
                        #clear_child_parents
                        #clear_subsume
                        #(self.#secondary_field_idents.clear();)*
                        #(self.#secondary_deferred_flags = 0;)*
                        #clear_analysis_target
                        #clear_analysis_source
                        #clear_best_dirty
                        #clear_aggregate_source
                        #(#reset_num_uprooted)*
                        #(self.#max_sym_fields = 0;)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        self.dirty_since_ts = TimeStamp(0);
                    }
                    #[inline(never)]
                    fn release(&mut self) { *self = Self::default(); }
                    fn has_new(&self) -> bool { !self.new.is_empty() }
                    fn last_modified(&self) -> TimeStamp { self.last_modified }
                    fn clear_new(&mut self) {
                        self.new.clear();
                        #clear_analysis_target
                        #clear_analysis_source
                        self.all_needs_rebuild = false;
                    }
                    fn iter_new(&self) -> impl '_ + Iterator<Item = Self::Row> { self.new.iter().copied() }
                    fn iter_all(&self) -> impl '_ + Iterator<Item = Self::Row> {
                        self.all.iter().copied().map(|(#(#all_cols,)* _ts,)| (#(#all_cols,)*))
                    }
                    fn iter_since(&self, since: TimeStamp, latest_timestamp: TimeStamp) -> impl '_ + Iterator<Item = Self::Row> {
                        let empty = since >= latest_timestamp;
                        let fast = !empty && since.0.checked_add(1) == Some(latest_timestamp.0);
                        let fast_iter = fast.then(|| self.new.iter().copied()).into_iter().flatten();
                        let slow_iter = (!empty && !fast)
                            .then(|| {
                                let start = self.all.partition_point(|&(#(#all_cols,)* ts,)| ts <= since);
                                self.all[start..].iter().copied().map(|(#(#all_cols,)* _ts,)| (#(#all_cols,)*))
                            })
                            .into_iter()
                            .flatten();
                        fast_iter.chain(slow_iter)
                    }
                    fn len(&self) -> usize { self.all.len() }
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
                                            if let Some(&(cp_ts, ..)) = self.cp_frames.last()
                                                && ts <= cp_ts
                                            {
                                                self.cp_undo_replaced.push((__updated_row, __row));
                                            }
                                            if __any_live_sec {
                                                __removed.push(__row);
                                                __readded.push(__updated_row);
                                            }
                                            self.all[__write] = __updated_row;
                                            __write += 1;
                                        }
                                        None => {
                                            if let Some(&(cp_ts, ..)) = self.cp_frames.last()
                                                && ts <= cp_ts
                                            {
                                                self.cp_undo_all.push(__row);
                                            }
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
                                if !self.cp_frames.is_empty() {
                                    self.cp_all_rebuilt = true;
                                }
                                self.new.clear();
                                self.all.clear();
                                #rebuild_body
                                self.new.sort_unstable();
                                self.all.sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#all_cols,)* ts,)| ts);
                                #(self.#secondary_deferred_flags = usize::MAX;)*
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
                    #extract_impl
                }
            }
        }
        SlottedPrimaryKind::UnarySlottedRel { primary_index } => {
            let k_type = &theory.types[rel.columns[ColumnId(0)]];
            let k_raw_ty = ident::type_raw_ty(k_type);
            let k_col_ty = ident::type_ty(k_type);
            let k_uf = ident::type_uf(k_type);
            let all_col_set: BTreeSet<ColumnId> = BTreeSet::from([ColumnId(0)]);
            let p_info = &index_to_info[primary_index];
            let iter_all_ident = ident::index(ident::Q::IterAll, p_info);
            let iter_old_ident = ident::index(ident::Q::IterOld, p_info);
            let check_ident = ident::index_check(&all_col_set);
            let check_old_ident = ident::index_check_old(&all_col_set);
            let bump_k = bump_raw_sym(ColumnId(0), quote!(k));
            let k_max_sym = format_ident!("max_sym_{}_plus1", k_uf);

            let delete_field = if can_delete {
                quote! {
                    #serde_skip
                    pending_deletes: Vec<(#k_col_ty,)>,
                }
            } else {
                quote! {}
            };
            let clear_delete = if can_delete {
                quote! { self.pending_deletes.clear(); }
            } else {
                quote! {}
            };
            let clone_delete = if can_delete {
                quote! { pending_deletes: self.pending_deletes.clone(), }
            } else {
                quote! {}
            };
            let delete_method = if can_delete {
                quote! {
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn apply_deletes(&mut self, deletes: &mut Vec<(#k_col_ty,)>, _uf: &mut Unification) -> bool {
                        let mut any = false;
                        for row in deletes.drain(..) {
                            self.pending_deletes.push(row);
                            any = true;
                        }
                        any
                    }
                }
            } else {
                quote! {}
            };
            let apply_deletes_block = if can_delete {
                quote! {
                    let mut any_deleted = false;
                    if !self.pending_deletes.is_empty() {
                        for (x0,) in self.pending_deletes.drain(..) {
                            let k = uf.#k_uf.find_root_imm(x0.id);
                            if let Some(ts) = self.present.get_mut(k.0 as usize) {
                                if ts.0 != 0 {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_present.push((k.0, *ts));
                                    }
                                    *ts = TimeStamp(0);
                                    any_deleted = true;
                                }
                            }
                        }
                        if any_deleted {
                            if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                                self.cp_saved_live_keys = Some(self.live_keys.clone());
                            }
                            self.live_keys.retain(|&k| self.present[k.0 as usize].0 != 0);
                            self.new.retain(|&(x0,)| self.present.get(x0.id.0 as usize).is_some_and(|ts| ts.0 != 0));
                        }
                    }
                }
            } else {
                quote! { let any_deleted = false; }
            };
            let guard = if can_delete {
                quote! {
                    if insertions.is_empty() && !has_uproots && self.pending_deletes.is_empty() {
                        #(#reset_num_uprooted)*
                        return;
                    }
                }
            } else {
                quote! {
                    if insertions.is_empty() && !has_uproots {
                        #(#reset_num_uprooted)*
                        return;
                    }
                }
            };
            let agg_target_method = if is_aggregate_target {
                quote! {
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        let old_live = std::mem::take(&mut self.live_keys);
                        if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                            self.cp_saved_live_keys = Some(old_live.clone());
                        }
                        let mut old_map: runtime::HashMap<#k_raw_ty, TimeStamp> =
                            runtime::HashMap::with_capacity_and_hasher(old_live.len(), Default::default());
                        for k in old_live {
                            let ts = self.present[k.0 as usize];
                            if !self.cp_frames.is_empty() && ts.0 != 0 {
                                self.cp_undo_present.push((k.0, ts));
                            }
                            self.present[k.0 as usize] = TimeStamp(0);
                            if ts.0 != 0 {
                                old_map.insert(k, ts);
                            }
                        }
                        self.new.clear();
                        let mut __changed = false;
                        let mut __rebuilt: Vec<(#k_col_ty, TimeStamp)> = Vec::with_capacity(rows.len());
                        for (app_k,) in rows {
                            let k = app_k.id;
                            #bump_k
                            let idx = k.0 as usize;
                            if idx >= self.present.len() {
                                self.present.resize(idx + 1, TimeStamp(0));
                            }
                            let ts = if let Some(old_ts) = old_map.remove(&k) {
                                self.present[idx] = old_ts;
                                old_ts
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_present.push((k.0, TimeStamp(0)));
                                }
                                __changed = true;
                                self.present[idx] = latest_timestamp;
                                self.new.push((app_k,));
                                latest_timestamp
                            };
                            self.live_keys.push(k);
                            __rebuilt.push((app_k, ts));
                        }
                        if !old_map.is_empty() {
                            __changed = true;
                        }
                        if __changed {
                            if !self.cp_frames.is_empty() {
                                self.cp_all_rebuilt = true;
                            }
                            self.all = __rebuilt;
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
                        removed: &[(#k_col_ty,)],
                        added: &[(#k_col_ty,)],
                        uf: &mut Unification,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        if removed.is_empty() && added.is_empty() {
                            return false;
                        }
                        self.new.clear();
                        let mut __min_dirty_ts = TimeStamp(0);
                        let mut __changed = false;
                        for &(app_k,) in removed {
                            let k = app_k.id;
                            let idx = k.0 as usize;
                            if idx < self.present.len() {
                                let old_ts = self.present[idx];
                                if old_ts.0 != 0 {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_present.push((k.0, old_ts));
                                    }
                                    self.present[idx] = TimeStamp(0);
                                    if __min_dirty_ts.0 == 0 || old_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = old_ts;
                                    }
                                    __changed = true;
                                }
                            }
                        }
                        for &(app_k,) in added {
                            let k = uf.#k_uf.find_root_imm(app_k.id);
                            let app_k = runtime::Applied::new(k, uf.#k_uf.live_slots(k));
                            #bump_k
                            let idx = k.0 as usize;
                            if idx >= self.present.len() {
                                self.present.resize(idx + 1, TimeStamp(0));
                            }
                            if self.present[idx].0 == 0 {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_present.push((k.0, TimeStamp(0)));
                                }
                                self.present[idx] = latest_timestamp;
                                self.live_keys.push(k);
                                self.new.push((app_k,));
                                __changed = true;
                            }
                        }
                        if !__changed {
                            return false;
                        }
                        self.new.sort_unstable();
                        self.new.dedup();
                        if __min_dirty_ts.0 != 0 {
                            if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                                self.cp_saved_live_keys = Some(self.live_keys.clone());
                            }
                            self.live_keys.retain(|&k| self.present[k.0 as usize].0 != 0);
                            if self.all.len() > 64 {
                                let __old_all_len = self.all.len();
                                let mut __any_live_sec = false;
                                #(__any_live_sec |= self.#secondary_catchup_fns(__old_all_len);)*
                                let __keep_prefix =
                                    self.all.partition_point(|&(_, ts,)| ts < __min_dirty_ts);
                                let mut __rem = Vec::new();
                                let mut __write = __keep_prefix;
                                for __read in __keep_prefix..__old_all_len {
                                    let __row = self.all[__read];
                                    let (x0, ts,) = __row;
                                    if self.present.get(x0.id.0 as usize).copied() == Some(ts)
                                        && x0.map == uf.#k_uf.live_slots(x0.id)
                                    {
                                        self.all[__write] = __row;
                                        __write += 1;
                                    } else {
                                        if let Some(&(cp_ts, ..)) = self.cp_frames.last()
                                            && ts <= cp_ts
                                        {
                                            self.cp_undo_all.push(__row);
                                        }
                                        if __any_live_sec {
                                            __rem.push(__row);
                                        }
                                    }
                                }
                                self.all.truncate(__write);
                                self.all.extend(self.new.iter().copied().map(|(x0,)| (x0, latest_timestamp,)));
                                let __new_all_len = self.all.len();
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, ts,)| ts);
                                #(self.#secondary_apply_diff_fns(&__rem, &[], latest_timestamp, __old_all_len, __new_all_len);)*
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_all_rebuilt = true;
                                }
                                self.all.clear();
                                for &k in &self.live_keys {
                                    let ts = self.present[k.0 as usize];
                                    let app_k = runtime::Applied::new(k, uf.#k_uf.live_slots(k));
                                    self.all.push((app_k, ts,));
                                }
                                self.all.sort_unstable_by_key(|&(_, ts,)| ts.0);
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, ts,)| ts);
                                #(self.#secondary_deferred_flags = usize::MAX;)*
                            }
                        } else {
                            self.all.extend(self.new.iter().copied().map(|(x0,)| (x0, latest_timestamp,)));
                            if !self.new.is_empty() {
                                self.last_modified = latest_timestamp;
                            }
                        }
                        #set_agg_changed
                        true
                    }
                }
            } else {
                quote! {}
            };

            quote! {
                #[allow(unreachable_pub, unnameable_types)]
                #[derive(Debug, Default)]
                #serde_attr
                pub struct #rel_ty {
                    new: Vec<<Self as Relation>::Row>,
                    all: Vec<(#k_col_ty, TimeStamp,)>,
                    last_modified: TimeStamp,
                    present: Vec<TimeStamp>,
                    live_keys: Vec<#k_raw_ty>,
                    #(#secondary_fields)*
                    #delete_field
                    #aggregate_source_field
                    #(#uf_num_uprooted_at_latest_retain: usize,)*
                    #(#max_sym_fields: u32,)*
                    dirty: bool,
                    all_needs_rebuild: bool,
                    #serde_skip
                    cp_frames: Vec<(TimeStamp, usize, usize, usize, TimeStamp, usize, usize, bool, (#(#max_sym_u32,)*))>,
                    #serde_skip
                    cp_undo_present: Vec<(u32, TimeStamp)>,
                    #serde_skip
                    cp_undo_all: Vec<(#k_col_ty, TimeStamp,)>,
                    #serde_skip
                    cp_saved_live_keys: Option<Vec<#k_raw_ty>>,
                    #serde_skip
                    cp_all_rebuilt: bool,
                }
                #[allow(unreachable_pub)]
                impl #rel_ty {
                    #delete_method
                    #aggregate_source_method
                    #agg_target_method
                    #[allow(dead_code, unused_variables)]
                    #[inline]
                    pub(crate) fn checkpoint(&mut self, cp_ts: TimeStamp) {
                        self.cp_frames.push((
                            cp_ts,
                            self.present.len(),
                            self.live_keys.len(),
                            self.all.len(),
                            self.last_modified,
                            self.cp_undo_present.len(),
                            self.cp_undo_all.len(),
                            self.cp_all_rebuilt,
                            (#(self.#max_sym_fields,)*),
                        ));
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn commit_checkpoint(&mut self) {
                        self.cp_frames.pop();
                        if self.cp_frames.is_empty() {
                            self.cp_undo_present.clear();
                            self.cp_undo_all.clear();
                            self.cp_saved_live_keys = None;
                            self.cp_all_rebuilt = false;
                        }
                    }
                    #[allow(dead_code, unused_variables)]
                    #[inline(never)]
                    pub(crate) fn rollback(&mut self, uf: &Unification) {
                        let Some((
                            cp_ts,
                            saved_present_len,
                            saved_live_len,
                            saved_all_len,
                            saved_last_mod,
                            undo_p_pos,
                            undo_all_pos,
                            prev_all_rebuilt,
                            (#(#max_sym_fields,)*),
                        )) = self.cp_frames.pop()
                        else {
                            return;
                        };
                        let touched = self.cp_undo_present.len() > undo_p_pos
                            || self.cp_undo_all.len() > undo_all_pos
                            || self.all.len() != saved_all_len
                            || self.cp_all_rebuilt;
                        for (idx, old_ts) in self.cp_undo_present.drain(undo_p_pos..).rev() {
                            if (idx as usize) < saved_present_len {
                                self.present[idx as usize] = old_ts;
                            }
                        }
                        self.present.truncate(saved_present_len);
                        if self.cp_frames.is_empty() {
                            if let Some(saved_live) = self.cp_saved_live_keys.take() {
                                self.live_keys = saved_live;
                            } else if self.live_keys.len() > saved_live_len {
                                self.live_keys.truncate(saved_live_len);
                            }
                        } else if self.live_keys.len() > saved_live_len {
                            self.live_keys.truncate(saved_live_len);
                        }
                        if self.cp_all_rebuilt {
                            self.all.clear();
                            for &k in &self.live_keys {
                                let ts = self.present[k.0 as usize];
                                if ts.0 != 0 {
                                    self.all.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), ts,));
                                }
                            }
                            self.all.sort_unstable_by_key(|&(_, ts,)| ts.0);
                            self.cp_undo_all.truncate(undo_all_pos);
                        } else if self.cp_undo_all.len() > undo_all_pos {
                            let cut = self.all.partition_point(|&(_, ts,)| ts <= cp_ts);
                            self.all.truncate(cut);
                            let mut min_ts = TimeStamp(u32::MAX);
                            for row in self.cp_undo_all.drain(undo_all_pos..) {
                                let (_, ts,) = row;
                                if ts <= cp_ts {
                                    if ts.0 < min_ts.0 {
                                        min_ts = ts;
                                    }
                                    self.all.push(row);
                                }
                            }
                            if min_ts.0 != u32::MAX {
                                let sort_start = self.all.partition_point(|&(_, ts,)| ts < min_ts);
                                self.all[sort_start..].sort_unstable_by_key(|&(_, ts,)| ts.0);
                            }
                        } else if self.all.len() > saved_all_len {
                            self.all.truncate(saved_all_len);
                        }
                        self.cp_all_rebuilt = prev_all_rebuilt;
                        self.new.clear();
                        self.last_modified = saved_last_mod;
                        if cp_ts.0 > 0 && saved_last_mod == cp_ts {
                            let start = self.all.partition_point(|&(_, ts,)| ts < cp_ts);
                            self.new.extend(self.all[start..].iter().copied().map(|(x0, _ts,)| (x0,)));
                        }
                        #(self.#max_sym_fields = #max_sym_fields;)*
                        #(#reset_num_uprooted)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        #clear_delete
                        if touched {
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                    }
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub fn retain_rows(&mut self, mut keep: impl FnMut(<Self as Relation>::Row) -> bool) {
                        let mut any_removed = false;
                        for &k in &self.live_keys {
                            let row = (runtime::Applied::closed(k),);
                            if !keep(row) {
                                self.present[k.0 as usize] = TimeStamp(0);
                                any_removed = true;
                            }
                        }
                        if any_removed {
                            self.live_keys.retain(|&k| self.present[k.0 as usize].0 != 0);
                            self.new.retain(|&(x0,)| self.present.get(x0.id.0 as usize).is_some_and(|ts| ts.0 != 0));
                            self.all.retain(|&(x0, _ts,)| self.present.get(x0.id.0 as usize).is_some_and(|ts| ts.0 != 0));
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub fn contains(&self, (x0,): (#k_col_ty,)) -> bool {
                        self.present.get(x0.id.0 as usize).is_some_and(|ts| ts.0 != 0)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #check_ident(&self, (x0,): (#k_col_ty,)) -> bool {
                        self.present.get(x0.id.0 as usize).is_some_and(|ts| ts.0 != 0)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #check_old_ident(&self, (x0,): (#k_col_ty,), since: TimeStamp) -> bool {
                        self.present.get(x0.id.0 as usize).is_some_and(|&ts| ts.0 != 0 && ts <= since)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #iter_all_ident(&self, key: (#k_col_ty,)) -> impl Iterator<Item = ()> + use<> {
                        self.#check_ident(key).then_some(()).into_iter()
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #iter_old_ident(&self, key: (#k_col_ty,), since: TimeStamp) -> impl Iterator<Item = ()> + use<> {
                        self.#check_old_ident(key, since).then_some(()).into_iter()
                    }
                    #(#secondary_query_methods)*
                    #(#secondary_deferred_methods)*
                }
                impl Clone for #rel_ty {
                    #[inline(never)]
                    fn clone(&self) -> Self {
                        Self {
                            new: self.new.clone(),
                            all: self.all.clone(),
                            last_modified: self.last_modified,
                            present: self.present.clone(),
                            live_keys: self.live_keys.clone(),
                            #(#secondary_field_idents: self.#secondary_field_idents.clone(),)*
                            #(#secondary_deferred_flags: self.#secondary_deferred_flags,)*
                            #clone_delete
                            #clone_aggregate_source
                            #(#uf_num_uprooted_at_latest_retain: self.#uf_num_uprooted_at_latest_retain,)*
                            #(#max_sym_fields: self.#max_sym_fields,)*
                            dirty: self.dirty,
                            all_needs_rebuild: self.all_needs_rebuild,
                            cp_frames: Vec::new(),
                            cp_undo_present: Vec::new(),
                            cp_undo_all: Vec::new(),
                            cp_saved_live_keys: None,
                            cp_all_rebuilt: false,
                        }
                    }
                }
                impl Relation for #rel_ty {
                    type Row = (#k_col_ty,);
                    type Unification = Unification;
                    type Context = #ctx_ty;
                    type Enode = Enode;
                    type Eclass = Eclass;
                    const COST: u32 = #cost;
                    fn new() -> Self { Self::default() }
                    #[inline(never)]
                    fn clear(&mut self) {
                        self.new.clear();
                        self.all.clear();
                        self.last_modified = TimeStamp(0);
                        self.present.clear();
                        self.live_keys.clear();
                        #(self.#secondary_field_idents.clear();)*
                        #(self.#secondary_deferred_flags = 0;)*
                        #clear_delete
                        #clear_aggregate_source
                        #(#reset_num_uprooted)*
                        #(self.#max_sym_fields = 0;)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        self.cp_frames.clear();
                        self.cp_undo_present.clear();
                        self.cp_undo_all.clear();
                        self.cp_saved_live_keys = None;
                        self.cp_all_rebuilt = false;
                    }
                    #[inline(never)]
                    fn release(&mut self) { *self = Self::default(); }
                    fn has_new(&self) -> bool { !self.new.is_empty() }
                    fn last_modified(&self) -> TimeStamp { self.last_modified }
                    fn clear_new(&mut self) {
                        self.new.clear();
                        self.all_needs_rebuild = false;
                    }
                    fn iter_new(&self) -> impl '_ + Iterator<Item = Self::Row> { self.new.iter().copied() }
                    fn iter_all(&self) -> impl '_ + Iterator<Item = Self::Row> {
                        self.all.iter().copied().map(|(x0, _ts,)| (x0,))
                    }
                    fn iter_since(&self, since: TimeStamp, latest_timestamp: TimeStamp) -> impl '_ + Iterator<Item = Self::Row> {
                        let empty = since >= latest_timestamp;
                        let fast = !empty && since.0.checked_add(1) == Some(latest_timestamp.0);
                        let fast_iter = fast.then(|| self.new.iter().copied()).into_iter().flatten();
                        let slow_iter = (!empty && !fast)
                            .then(|| {
                                let start = self.all.partition_point(|&(_, ts,)| ts <= since);
                                self.all[start..].iter().copied().map(|(x0, _ts,)| (x0,))
                            })
                            .into_iter()
                            .flatten();
                        fast_iter.chain(slow_iter)
                    }
                    fn len(&self) -> usize { self.all.len() }
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn update_begin(&mut self, _insertions: &[Self::Row], _uf: &mut Unification, _ctx: &mut #ctx_ty, _latest_timestamp: TimeStamp) {}
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn update(&mut self, _insertions: &mut Vec<Self::Row>, _uf: &mut Unification, _ctx: &mut #ctx_ty, _latest_timestamp: TimeStamp) -> bool { false }
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn update_finalize(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, _ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) {
                        #agg_src_reset
                        if #is_aggregate_target {
                            insertions.clear();
                            #(#reset_num_uprooted)*
                            return;
                        }
                        assert!(self.new.is_empty());
                        let has_uproots = uf.#k_uf.num_uprooted() > 0 && uf.#k_uf.min_uprooted() < self.#k_max_sym;
                        #guard
                        let mut any_uprooted = false;
                        if has_uproots {
                            if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                                self.cp_saved_live_keys = Some(self.live_keys.clone());
                            }
                            self.live_keys.retain(|&k| {
                                if uf.#k_uf.is_root(k) {
                                    true
                                } else {
                                    let __old_ts = self.present[k.0 as usize];
                                    if !self.cp_frames.is_empty() && __old_ts.0 != 0 {
                                        self.cp_undo_present.push((k.0, __old_ts));
                                    }
                                    self.present[k.0 as usize] = TimeStamp(0);
                                    any_uprooted = true;
                                    insertions.push((runtime::Applied::closed(k),));
                                    false
                                }
                            });
                        }
                        for (x0,) in insertions.drain(..) {
                            let k = uf.#k_uf.find_root_imm(x0.id);
                            #bump_k
                            let idx = k.0 as usize;
                            if idx >= self.present.len() {
                                self.present.resize(idx + 1, TimeStamp(0));
                            }
                            if self.present[idx].0 == 0 {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_present.push((k.0, TimeStamp(0)));
                                }
                                self.present[idx] = latest_timestamp;
                                self.live_keys.push(k);
                                self.new.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)),));
                            }
                        }
                        #apply_deletes_block
                        if !any_uprooted && !any_deleted && self.new.is_empty() {
                            #(#reset_num_uprooted)*
                            return;
                        }
                        self.new.sort_unstable();
                        if any_uprooted || any_deleted {
                            if !self.cp_frames.is_empty() {
                                self.cp_all_rebuilt = true;
                            }
                            self.all.clear();
                            for &k in &self.live_keys {
                                let ts = self.present[k.0 as usize];
                                self.all.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), ts,));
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
                        #(#reset_num_uprooted)*
                        #agg_src_mark
                    }
                    #[inline(never)]
                    fn deferred_update(&mut self) {
                        #(self.#secondary_deferred_fns();)*
                    }
                }
            }
        }
        SlottedPrimaryKind::HashMapRel { primary_index } => {
            let all_col_set: BTreeSet<ColumnId> = rel.columns.enumerate().collect();
            let normalize_fn =
                codegen_normalize_keys_fn(rel, theory, &all_col_set, bound_slots, false);
            let p_info = &index_to_info[primary_index];
            let iter_all_ident = ident::index(ident::Q::IterAll, p_info);
            let iter_old_ident = ident::index(ident::Q::IterOld, p_info);
            let check_ident = ident::index_check(&all_col_set);
            let check_old_ident = ident::index_check_old(&all_col_set);

            let row_is_canon = rel
                .columns
                .iter_enumerate()
                .filter_map(|(c, ty)| {
                    let type_ = &theory.types[ty];
                    let id = ident::column(c);
                    match type_.kind {
                        TypeKind::Slotted => {
                            let uf = ident::type_uf(type_);
                            Some(quote! { uf.#uf.is_canonical_applied(&uf.slots, #id) })
                        }
                        TypeKind::Symbolic => {
                            let uf = ident::type_uf(type_);
                            Some(quote! { uf.#uf.is_root(#id) })
                        }
                        TypeKind::Primitive { .. } => None,
                    }
                })
                .reduce(|a, b| quote! { #a && #b })
                .unwrap_or(quote! { true });

            let delete_field = if can_delete {
                quote! {
                    #serde_skip
                    pending_deletes: Vec<(#(#col_ty,)*)>,
                }
            } else {
                quote! {}
            };
            let clear_delete = if can_delete {
                quote! { self.pending_deletes.clear(); }
            } else {
                quote! {}
            };
            let clone_delete = if can_delete {
                quote! { pending_deletes: self.pending_deletes.clone(), }
            } else {
                quote! {}
            };
            let delete_method = if can_delete {
                quote! {
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn apply_deletes(&mut self, deletes: &mut Vec<(#(#col_ty,)*)>, uf: &mut Unification) -> bool {
                        let mut any = false;
                        for row in deletes.drain(..) {
                            let (_np, _sm, canon) = Self::normalize_keys(row, uf);
                            self.pending_deletes.push(canon);
                            any = true;
                        }
                        any
                    }
                }
            } else {
                quote! {}
            };
            let apply_deletes_block = if can_delete {
                quote! {
                    let mut any_deleted = false;
                    if !self.pending_deletes.is_empty() {
                        for row in self.pending_deletes.drain(..) {
                            let (_np, _sm, canon) = Self::normalize_keys(row, uf);
                            if let Some(__old_ts) = self.primary_set.remove(&canon) {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_set.push((canon, Some(__old_ts)));
                                }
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
            let bump_all: TokenStream = rel
                .columns
                .enumerate()
                .map(|c| {
                    let id = ident::column(c);
                    bump_sym(c, quote!(#id))
                })
                .collect();
            let has_uproots_expr = {
                let checks: Vec<_> = rel
                    .columns
                    .iter()
                    .unique()
                    .filter_map(|ty| {
                        let type_ = &theory.types[ty];
                        type_.is_eclass().then(|| {
                            let uf = ident::type_uf(type_);
                            let max_sym = format_ident!("max_sym_{}_plus1", uf);
                            quote! { (uf.#uf.num_uprooted() > 0 && uf.#uf.min_uprooted() < self.#max_sym) }
                        })
                    })
                    .collect();
                quote! { (false #(|| #checks)*) }
            };
            let has_other_sort_uproots_expr = {
                let out_ty = rel.columns.iter().last();
                let checks: Vec<_> = rel
                    .columns
                    .iter()
                    .unique()
                    .filter_map(|ty| {
                        if Some(ty) == out_ty {
                            return None;
                        }
                        let type_ = &theory.types[ty];
                        type_.is_eclass().then(|| {
                            let uf = ident::type_uf(type_);
                            let max_sym = format_ident!("max_sym_{}_plus1", uf);
                            quote! { (uf.#uf.num_uprooted() > 0 && uf.#uf.min_uprooted() < self.#max_sym) }
                        })
                    })
                    .collect();
                quote! { (false #(|| #checks)*) }
            };
            let guard = if can_delete {
                quote! {
                    if insertions.is_empty() && !has_uproots && self.pending_deletes.is_empty() {
                        #(#reset_num_uprooted)*
                        return;
                    }
                }
            } else {
                quote! {
                    if insertions.is_empty() && !has_uproots {
                        #(#reset_num_uprooted)*
                        return;
                    }
                }
            };

            let agg_target_method = if is_aggregate_target {
                quote! {
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        let mut old_set = std::mem::take(&mut self.primary_set);
                        if !self.cp_frames.is_empty() {
                            for (&k, &ts) in &old_set {
                                self.cp_undo_set.push((k, Some(ts)));
                            }
                        }
                        self.new.clear();
                        let mut __changed = false;
                        for row in rows {
                            let (#(#all_cols,)*) = row;
                            #bump_all
                            if let Some(old_ts) = old_set.remove(&row) {
                                self.primary_set.insert(row, old_ts);
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_set.push((row, None));
                                }
                                __changed = true;
                                self.primary_set.insert(row, latest_timestamp);
                                self.new.push(row);
                            }
                        }
                        if !old_set.is_empty() {
                            __changed = true;
                        }
                        if __changed {
                            if !self.cp_frames.is_empty() {
                                self.cp_all_rebuilt = true;
                            }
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
                        let has_uproots = #has_other_sort_uproots_expr;
                        if removed.is_empty() && added.is_empty() && !has_uproots {
                            return false;
                        }
                        self.new.clear();
                        let mut __min_dirty_ts = TimeStamp(0);
                        let mut __changed = false;
                        for &row in removed {
                            if let Some(old_ts) = self.primary_set.remove(&row) {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_set.push((row, Some(old_ts)));
                                }
                                if __min_dirty_ts.0 == 0 || old_ts.0 < __min_dirty_ts.0 {
                                    __min_dirty_ts = old_ts;
                                }
                                __changed = true;
                            } else {
                                let (_np, _sm, canon) = Self::normalize_keys(row, uf);
                                if let Some(old_ts) = self.primary_set.remove(&canon) {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_set.push((canon, Some(old_ts)));
                                    }
                                    if __min_dirty_ts.0 == 0 || old_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = old_ts;
                                    }
                                    __changed = true;
                                }
                            }
                        }
                        let mut __uprooted_rows = Vec::new();
                        if has_uproots {
                            let __cp_active = !self.cp_frames.is_empty();
                            let __cp_undo_set = &mut self.cp_undo_set;
                            self.primary_set.retain(|&(#(#all_cols,)*), &mut old_ts| {
                                if #row_is_canon {
                                    true
                                } else {
                                    if __cp_active {
                                        __cp_undo_set.push(((#(#all_cols,)*), Some(old_ts)));
                                    }
                                    if __min_dirty_ts.0 == 0 || old_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = old_ts;
                                    }
                                    __uprooted_rows.push((#(#all_cols,)*));
                                    __changed = true;
                                    false
                                }
                            });
                        }
                        for row in __uprooted_rows.into_iter().chain(added.iter().copied()) {
                            let (_np, _sm, canon) = Self::normalize_keys(row, uf);
                            let (#(#all_cols,)*) = canon;
                            #bump_all
                            if let runtime::HashMapEntry::Vacant(entry) = self.primary_set.entry(canon) {
                                entry.insert(latest_timestamp);
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_set.push((canon, None));
                                }
                                self.new.push(canon);
                                __changed = true;
                            }
                        }
                        if !__changed {
                            return false;
                        }
                        self.new.sort_unstable();
                        self.new.dedup();
                        if __min_dirty_ts.0 != 0 {
                            if self.all.len() > 64 {
                                let __old_all_len = self.all.len();
                                let mut __any_live_sec = false;
                                #(__any_live_sec |= self.#secondary_catchup_fns(__old_all_len);)*
                                let __keep_prefix = self
                                    .all
                                    .partition_point(|&(#(#all_cols,)* ts,)| ts < __min_dirty_ts);
                                let mut __rem = Vec::new();
                                let mut __write = __keep_prefix;
                                for __read in __keep_prefix..__old_all_len {
                                    let __row = self.all[__read];
                                    let (#(#all_cols,)* ts,) = __row;
                                    if self.primary_set.get(&(#(#all_cols,)*)).copied() == Some(ts) {
                                        self.all[__write] = __row;
                                        __write += 1;
                                    } else {
                                        if let Some(&(cp_ts, ..)) = self.cp_frames.last()
                                            && ts <= cp_ts
                                        {
                                            self.cp_undo_all.push(__row);
                                        }
                                        if __any_live_sec {
                                            __rem.push(__row);
                                        }
                                    }
                                }
                                self.all.truncate(__write);
                                self.all.extend(self.new.iter().copied().map(|(#(#all_cols,)*)| (#(#all_cols,)* latest_timestamp,)));
                                let __new_all_len = self.all.len();
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#all_cols,)* ts,)| ts);
                                #(self.#secondary_apply_diff_fns(&__rem, &[], latest_timestamp, __old_all_len, __new_all_len);)*
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_all_rebuilt = true;
                                }
                                self.all.clear();
                                for (&(#(#all_cols,)*), &ts) in self.primary_set.iter() {
                                    self.all.push((#(#all_cols,)* ts,));
                                }
                                self.all.sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#all_cols,)* ts,)| ts);
                                #(self.#secondary_deferred_flags = usize::MAX;)*
                            }
                        } else {
                            self.all.extend(self.new.iter().copied().map(|(#(#all_cols,)*)| (#(#all_cols,)* latest_timestamp,)));
                            if !self.new.is_empty() {
                                self.last_modified = latest_timestamp;
                            }
                        }
                        #set_agg_changed
                        true
                    }
                }
            } else {
                quote! {}
            };

            quote! {
                #[allow(unreachable_pub, unnameable_types)]
                #[derive(Debug, Default)]
                #serde_attr
                pub struct #rel_ty {
                    new: Vec<<Self as Relation>::Row>,
                    all: Vec<(#(#col_ty,)* TimeStamp,)>,
                    last_modified: TimeStamp,
                    #serde_map
                    primary_set: runtime::HashMap<(#(#col_ty,)*), TimeStamp>,
                    #(#secondary_fields)*
                    #delete_field
                    #aggregate_source_field
                    #(#uf_num_uprooted_at_latest_retain: usize,)*
                    #(#max_sym_fields: u32,)*
                    dirty: bool,
                    all_needs_rebuild: bool,
                    #serde_skip
                    cp_frames: Vec<(TimeStamp, usize, TimeStamp, usize, usize, bool, (#(#max_sym_u32,)*))>,
                    #serde_skip
                    cp_undo_set: Vec<((#(#col_ty,)*), Option<TimeStamp>)>,
                    #serde_skip
                    cp_undo_all: Vec<(#(#col_ty,)* TimeStamp,)>,
                    #serde_skip
                    cp_all_rebuilt: bool,
                }
                #[allow(unreachable_pub)]
                impl #rel_ty {
                    #normalize_fn
                    #delete_method
                    #aggregate_source_method
                    #agg_target_method
                    #[allow(dead_code, unused_variables)]
                    #[inline]
                    pub(crate) fn checkpoint(&mut self, cp_ts: TimeStamp) {
                        self.cp_frames.push((
                            cp_ts,
                            self.all.len(),
                            self.last_modified,
                            self.cp_undo_set.len(),
                            self.cp_undo_all.len(),
                            self.cp_all_rebuilt,
                            (#(self.#max_sym_fields,)*),
                        ));
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn commit_checkpoint(&mut self) {
                        self.cp_frames.pop();
                        if self.cp_frames.is_empty() {
                            self.cp_undo_set.clear();
                            self.cp_undo_all.clear();
                            self.cp_all_rebuilt = false;
                        }
                    }
                    #[allow(dead_code, unused_variables)]
                    #[inline(never)]
                    pub(crate) fn rollback(&mut self, _uf: &Unification) {
                        let Some((
                            cp_ts,
                            saved_all_len,
                            saved_last_mod,
                            undo_set_pos,
                            undo_all_pos,
                            prev_all_rebuilt,
                            (#(#max_sym_fields,)*),
                        )) = self.cp_frames.pop()
                        else {
                            return;
                        };
                        let touched = self.cp_undo_set.len() > undo_set_pos
                            || self.cp_undo_all.len() > undo_all_pos
                            || self.all.len() != saved_all_len
                            || self.cp_all_rebuilt;
                        for (row, old_ts) in self.cp_undo_set.drain(undo_set_pos..).rev() {
                            match old_ts {
                                Some(ts) => {
                                    self.primary_set.insert(row, ts);
                                }
                                None => {
                                    self.primary_set.remove(&row);
                                }
                            }
                        }
                        if self.cp_all_rebuilt {
                            self.all.clear();
                            for (&(#(#all_cols,)*), &ts) in self.primary_set.iter() {
                                self.all.push((#(#all_cols,)* ts,));
                            }
                            self.all.sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                            self.cp_undo_all.truncate(undo_all_pos);
                        } else if self.cp_undo_all.len() > undo_all_pos {
                            let cut = self.all.partition_point(|&(#(#all_cols,)* ts,)| ts <= cp_ts);
                            self.all.truncate(cut);
                            let mut min_ts = TimeStamp(u32::MAX);
                            for row in self.cp_undo_all.drain(undo_all_pos..) {
                                let (#(#all_cols,)* ts,) = row;
                                if ts <= cp_ts {
                                    if ts.0 < min_ts.0 {
                                        min_ts = ts;
                                    }
                                    self.all.push(row);
                                }
                            }
                            if min_ts.0 != u32::MAX {
                                let sort_start = self.all.partition_point(|&(#(#all_cols,)* ts,)| ts < min_ts);
                                self.all[sort_start..].sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                            }
                        } else if self.all.len() > saved_all_len {
                            self.all.truncate(saved_all_len);
                        }
                        self.cp_all_rebuilt = prev_all_rebuilt;
                        self.new.clear();
                        self.last_modified = saved_last_mod;
                        if cp_ts.0 > 0 && saved_last_mod == cp_ts {
                            let start = self.all.partition_point(|&(#(#all_cols,)* ts,)| ts < cp_ts);
                            self.new.extend(self.all[start..].iter().copied().map(|(#(#all_cols,)* _ts,)| (#(#all_cols,)*)));
                        }
                        #(self.#max_sym_fields = #max_sym_fields;)*
                        #(#reset_num_uprooted)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        #clear_delete
                        if touched {
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                    }
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub fn retain_rows(&mut self, mut keep: impl FnMut(<Self as Relation>::Row) -> bool) {
                        let before = self.primary_set.len();
                        self.primary_set.retain(|&row, _| keep(row));
                        if self.primary_set.len() != before {
                            self.new.retain(|&row| self.primary_set.contains_key(&row));
                            self.all.retain(|&(#(#all_cols,)* _ts,)| self.primary_set.contains_key(&(#(#all_cols,)*)));
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub fn contains(&self, key: (#(#col_ty,)*), uf: &mut Unification) -> bool {
                        let (_np, _sm, canon) = Self::normalize_keys(key, uf);
                        self.primary_set.contains_key(&canon)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #check_ident(&self, key: (#(#col_ty,)*), uf: &mut Unification) -> bool {
                        self.contains(key, uf)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #check_old_ident(&self, key: (#(#col_ty,)*), since: TimeStamp, uf: &mut Unification) -> bool {
                        let (_np, _sm, canon) = Self::normalize_keys(key, uf);
                        self.primary_set.get(&canon).is_some_and(|&ts| ts <= since)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #iter_all_ident(&self, key: (#(#col_ty,)*), uf: &mut Unification) -> impl Iterator<Item = ()> + use<> {
                        self.#check_ident(key, uf).then_some(()).into_iter()
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #iter_old_ident(&self, key: (#(#col_ty,)*), since: TimeStamp, uf: &mut Unification) -> impl Iterator<Item = ()> + use<> {
                        self.#check_old_ident(key, since, uf).then_some(()).into_iter()
                    }
                    #(#secondary_query_methods)*
                    #(#secondary_deferred_methods)*
                }
                impl Clone for #rel_ty {
                    #[inline(never)]
                    fn clone(&self) -> Self {
                        Self {
                            new: self.new.clone(),
                            all: self.all.clone(),
                            last_modified: self.last_modified,
                            primary_set: self.primary_set.clone(),
                            #(#secondary_field_idents: self.#secondary_field_idents.clone(),)*
                            #(#secondary_deferred_flags: self.#secondary_deferred_flags,)*
                            #clone_delete
                            #clone_aggregate_source
                            #(#uf_num_uprooted_at_latest_retain: self.#uf_num_uprooted_at_latest_retain,)*
                            #(#max_sym_fields: self.#max_sym_fields,)*
                            dirty: self.dirty,
                            all_needs_rebuild: self.all_needs_rebuild,
                            cp_frames: Vec::new(),
                            cp_undo_set: Vec::new(),
                            cp_undo_all: Vec::new(),
                            cp_all_rebuilt: false,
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
                    fn new() -> Self { Self::default() }
                    #[inline(never)]
                    fn clear(&mut self) {
                        self.new.clear();
                        self.all.clear();
                        self.last_modified = TimeStamp(0);
                        self.primary_set.clear();
                        #(self.#secondary_field_idents.clear();)*
                        #(self.#secondary_deferred_flags = 0;)*
                        #clear_delete
                        #clear_aggregate_source
                        #(#reset_num_uprooted)*
                        #(self.#max_sym_fields = 0;)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        self.cp_frames.clear();
                        self.cp_undo_set.clear();
                        self.cp_undo_all.clear();
                        self.cp_all_rebuilt = false;
                    }
                    #[inline(never)]
                    fn release(&mut self) { *self = Self::default(); }
                    fn has_new(&self) -> bool { !self.new.is_empty() }
                    fn last_modified(&self) -> TimeStamp { self.last_modified }
                    fn clear_new(&mut self) {
                        self.new.clear();
                        self.all_needs_rebuild = false;
                    }
                    fn iter_new(&self) -> impl '_ + Iterator<Item = Self::Row> { self.new.iter().copied() }
                    fn iter_all(&self) -> impl '_ + Iterator<Item = Self::Row> {
                        self.all.iter().copied().map(|(#(#all_cols,)* _ts,)| (#(#all_cols,)*))
                    }
                    fn iter_since(&self, since: TimeStamp, latest_timestamp: TimeStamp) -> impl '_ + Iterator<Item = Self::Row> {
                        let empty = since >= latest_timestamp;
                        let fast = !empty && since.0.checked_add(1) == Some(latest_timestamp.0);
                        let fast_iter = fast.then(|| self.new.iter().copied()).into_iter().flatten();
                        let slow_iter = (!empty && !fast)
                            .then(|| {
                                let start = self.all.partition_point(|&(#(#all_cols,)* ts,)| ts <= since);
                                self.all[start..].iter().copied().map(|(#(#all_cols,)* _ts,)| (#(#all_cols,)*))
                            })
                            .into_iter()
                            .flatten();
                        fast_iter.chain(slow_iter)
                    }
                    fn len(&self) -> usize { self.all.len() }
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn update_begin(&mut self, _insertions: &[Self::Row], _uf: &mut Unification, _ctx: &mut #ctx_ty, _latest_timestamp: TimeStamp) {}
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn update(&mut self, _insertions: &mut Vec<Self::Row>, _uf: &mut Unification, _ctx: &mut #ctx_ty, _latest_timestamp: TimeStamp) -> bool { false }
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn update_finalize(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, _ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) {
                        #agg_src_reset
                        if #is_aggregate_target {
                            insertions.clear();
                            #(#reset_num_uprooted)*
                            return;
                        }
                        assert!(self.new.is_empty());
                        let has_uproots = #has_uproots_expr;
                        #guard
                        let mut any_uprooted = false;
                        if has_uproots {
                            let __cp_active = !self.cp_frames.is_empty();
                            let __cp_undo_set = &mut self.cp_undo_set;
                            self.primary_set.retain(|&(#(#all_cols,)*), &mut __old_ts| {
                                if #row_is_canon {
                                    true
                                } else {
                                    if __cp_active {
                                        __cp_undo_set.push(((#(#all_cols,)*), Some(__old_ts)));
                                    }
                                    any_uprooted = true;
                                    insertions.push((#(#all_cols,)*));
                                    false
                                }
                            });
                        }
                        for row in insertions.drain(..) {
                            let (_np, _sm, canon) = Self::normalize_keys(row, uf);
                            let (#(#all_cols,)*) = canon;
                            #bump_all
                            if let runtime::HashMapEntry::Vacant(entry) = self.primary_set.entry(canon) {
                                entry.insert(latest_timestamp);
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_set.push((canon, None));
                                }
                                self.new.push(canon);
                            }
                        }
                        #apply_deletes_block
                        if !any_uprooted && !any_deleted && self.new.is_empty() {
                            #(#reset_num_uprooted)*
                            return;
                        }
                        self.new.sort_unstable();
                        if any_uprooted || any_deleted {
                            if !self.cp_frames.is_empty() {
                                self.cp_all_rebuilt = true;
                            }
                            self.all.clear();
                            for (&(#(#all_cols,)*), &ts) in self.primary_set.iter() {
                                self.all.push((#(#all_cols,)* ts,));
                            }
                            self.all.sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                            self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#all_cols,)* ts,)| ts);
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        } else {
                            self.all.extend(self.new.iter().copied().map(|(#(#all_cols,)*)| (#(#all_cols,)* latest_timestamp,)));
                            if !self.new.is_empty() {
                                self.last_modified = latest_timestamp;
                            }
                        }
                        #(#reset_num_uprooted)*
                        #agg_src_mark
                    }
                    #[inline(never)]
                    fn deferred_update(&mut self) {
                        #(self.#secondary_deferred_fns();)*
                    }
                }
            }
        }
    }
}
