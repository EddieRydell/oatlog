//! Secondary IndexedSortedList index codegen and slotted key normalization.

use crate::{
    codegen::{MultiUnzipVec as _, ident, relation::PrimaryKind},
    ids::{ColumnId, IndexId},
    lir::{IndexInfo, MergeTy, RelationData, Theory, TypeKind},
};
use itertools::Itertools as _;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use std::collections::BTreeSet;
pub(crate) fn codegen_secondary_deferred_method(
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

pub(crate) fn per_index(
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
            let is_unary_vec = matches!(primary, PrimaryKind::UnaryFd { .. });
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
                    PrimaryKind::UnaryRel { primary_index } if primary_index == idx_id => {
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

pub(crate) fn is_slot_col(rel: &RelationData, theory: &Theory, c: ColumnId) -> bool {
    theory.types[rel.columns[c]].name == "Slot"
}

/// Emit `normalize_shape(&mut uf, keys) -> (u32, SlotMapId, KeyTuple)` for a set of columns.
pub(crate) fn codegen_normalize_keys_fn(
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
pub(crate) fn codegen_slotted_secondary_index(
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
