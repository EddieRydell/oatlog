use crate::{
    codegen::{MultiUnzipVec as _, ident},
    ids::{ColumnId, IndexId},
    lir::{IndexInfo, MergeTy, RelationData, RelationKind, Theory, TypeKind},
    typed_vec::{TVec, tvec},
};
use itertools::Itertools as _;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn codegen_table_relation(
    rel: &RelationData,
    theory: &Theory,
    index_to_info: &TVec<IndexId, IndexInfo>,
    can_subsume: bool,
    can_delete: bool,
) -> TokenStream {
    assert!(matches!(rel.kind, RelationKind::Table { .. }));

    let rel_ty = ident::rel_ty(rel);

    let cost = u32::try_from(index_to_info.len() * rel.columns.len()).unwrap();

    let query_functions: TokenStream = index_to_info
        .iter()
        .map(|index| per_index(rel, theory, index, can_subsume))
        .collect();

    let (update_impl, subsume_field, subsume_method, delete_field, delete_method) =
        update_with_category(rel, theory, index_to_info, can_subsume, can_delete);

    let serde_map = crate::codegen::serde_map_attr();
    let index_fields = index_to_info
        .iter()
        .map(|index_info| match &index_info {
            IndexInfo::Fd {
                key_columns,
                value_columns,
                generate_check_value_subsets: _,
            } => {
                let key_ty = key_columns
                    .iter()
                    .map(|col| ident::type_ty(&theory.types[rel.columns[col]]));
                let val_ty = value_columns
                    .iter()
                    .map(|(col, _)| ident::type_ty(&theory.types[rel.columns[col]]));
                let field = ident::index_field(index_info);
                if can_subsume {
                    quote! {
                        #serde_map
                        #field: runtime::HashMap<(#(#key_ty,)*), (#(#val_ty,)* TimeStamp, bool,)>
                    }
                } else {
                    quote! {
                        #serde_map
                        #field: runtime::HashMap<(#(#key_ty,)*), (#(#val_ty,)* TimeStamp,)>
                    }
                }
            }
            IndexInfo::NonFd {
                key_columns,
                value_columns,
            } => {
                let key_ty = key_columns
                    .iter()
                    .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]));
                let val_ty = value_columns
                    .iter()
                    .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]));
                let field = ident::index_field(index_info);
                quote! {
                    #field: runtime::IndexedSortedList<(#(#key_ty,)*), (#(#val_ty,)* TimeStamp,)>
                }
            }
        })
        .collect_vec();

    let uf_num_uprooted_at_latest_retain = rel
        .columns
        .iter()
        .map(|ty| ident::type_num_uprooted_at_latest_retain(&theory.types[ty]))
        .unique()
        .collect_vec();

    let col_ty = rel
        .columns
        .iter()
        .map(|ty| ident::type_ty(&theory.types[ty]))
        .collect_vec();
    let all_cols = rel.columns.enumerate().map(ident::column).collect_vec();

    let extract_impl = {
        let mut implementation = quote!();

        if let RelationKind::Table {
            index_to_info,
            extract_cost: Some(_),
            ..
        } = &rel.kind
        {
            for info in index_to_info {
                let IndexInfo::Fd {
                    key_columns,
                    value_columns,
                    generate_check_value_subsets: _,
                } = info
                else {
                    continue;
                };

                if value_columns.len() != 1 {
                    continue;
                }

                let value_columns: Vec<ColumnId> = value_columns.iter().map(|x| *x.0).collect();

                let &[out_col] = value_columns.as_slice() else {
                    continue;
                };

                let is_symbolic =
                    |x: ColumnId| theory.types[rel.columns[x]].kind == TypeKind::Symbolic;
                if !is_symbolic(out_col) {
                    continue;
                }
                let index_ident = ident::index_field(info);
                let rel_ty = ident::rel_enode_ty(rel);

                let key_idents = key_columns.iter().copied().map(ident::column).collect_vec();

                implementation = if can_subsume {
                    quote! {
                        fn serialize(&self, out: &mut Vec<(Self::Enode, Self::Eclass)>) {
                            for (&(#(#key_idents,)*), &(value, _timestamp, subsumed,)) in self.#index_ident.iter() {
                                if !subsumed {
                                    out.push((Enode::#rel_ty(#(#key_idents.into(),)*), value.into()))
                                }
                            }
                        }
                    }
                } else {
                    quote! {
                        fn serialize(&self, out: &mut Vec<(Self::Enode, Self::Eclass)>) {
                            for (&(#(#key_idents,)*), &(value, _timestamp,)) in self.#index_ident.iter() {
                                out.push((Enode::#rel_ty(#(#key_idents.into(),)*), value.into()))
                            }
                        }
                    }
                };
            }
        }

        implementation
    };
    let serde_attr = crate::codegen::serde_derive();
    quote! {
        #[allow(unreachable_pub, unnameable_types)]
        #[derive(Clone, Debug, Default)]
        #serde_attr
        pub struct #rel_ty {
            new: Vec<<Self as Relation>::Row>,
            // all is just scratch space to construct indexes
            all: Vec<(#(#col_ty,)* TimeStamp,)>,
            #(#index_fields,)*
            #subsume_field
            #delete_field
            #(#uf_num_uprooted_at_latest_retain: usize,)*
            dirty: bool,
            deferred: bool,
        }
        impl Relation for #rel_ty {
            type Row = (#(#col_ty,)*);
            type Unification = Unification;
            type Enode = Enode;
            type Eclass = Eclass;

            const COST: u32 = #cost;

            fn new() -> Self {
                Self::default()
            }
            fn has_new(&self) -> bool {
                !self.new.is_empty()
            }
            fn clear_new(&mut self) {
                self.new.clear();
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
                        self.all.iter().copied().filter_map(move |(#(#all_cols,)* timestamp,)| {
                            (timestamp > since).then_some((#(#all_cols,)*))
                        })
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
        impl #rel_ty {
            #subsume_method
            #delete_method
            #query_functions
        }
    }
}

// cases:
//
// Math -> Math (run in update_begin, fixpoint)
// Math -> i64  (bump/panic in update_finalize)
// i64  -> Math (run in update_begin, bump in update_finalize)
// i64  -> i64  ()

// assume multi FD is only when we have EClass -> EClass
// i64 <-> EClass only possible when there is no lattice.

//
// Primary FD (primary FD is the "source of truth" for the relation)
//
//                 | (Math, *) -> Math       | (Math,*) -> lattice(i64)      | i64 -> Math                   | i64 -> lattice(i64)   | (i64, i64)        | (i64, Math)
// ----------------|-------------------------|-------------------------------|-------------------------------|-----------------------|-------------------|----------------
// update_begin    | put insertions in FD    | put insertions in FD          | put insertions in FD          | put insertions in FD  |                   |
// ----------------|-------------------------|-------------------------------|-------------------------------|-----------------------|-------------------|----------------
// update          | retain canonical        | (can not unify at this point) | (can not unify at this point) |                       |                   |
//                 | re-insert non-canonical | run in update to simplify     | run in update to simplify     |                       |                   |
// ----------------|-------------------------|-------------------------------|-------------------------------|-----------------------|-------------------|----------------
// update_finalize |                         |                               |                               |                       | insert/sort/dedup | insert/sort/dedup
//                 |                         |                               |                               |                       |                   | canonicalize in-place
//
// post work:
// fill all/new from FD
// reconstruct non-fd

// TODO: relations such as (i64, i64) should have incremental/persistent indexes, since elements
// will never be removed from them.

fn update_with_category(
    rel: &RelationData,
    theory: &Theory,
    index_to_info: &TVec<IndexId, IndexInfo>,
    can_subsume: bool,
    can_delete: bool,
) -> (TokenStream, TokenStream, TokenStream, TokenStream, TokenStream) {
    /// Classify the primary index.
    /// In the case of relations, it is the relation that contains ALL.
    #[derive(Copy, Clone, Eq, PartialEq, Debug)]
    enum PrimaryCategory<'a> {
        /// `(Math, *) -> Math`
        EclassToEclass(&'a BTreeSet<ColumnId>, &'a BTreeMap<ColumnId, MergeTy>),
        /// `(Math, *) -> lattice(i64)` (unsupported)
        EclassToLattice(&'a BTreeSet<ColumnId>, &'a BTreeMap<ColumnId, MergeTy>),
        /// `i64 -> Math`
        PrimitiveToEclass(&'a BTreeSet<ColumnId>, &'a BTreeMap<ColumnId, MergeTy>),
        /// `i64 -> lattice(i64)` (maybe supported?)
        PrimitiveToLattice(&'a BTreeSet<ColumnId>, &'a BTreeMap<ColumnId, MergeTy>),
        /// `(i64, i64)`
        PrimitiveRelation(&'a BTreeSet<ColumnId>),
        /// `(Math, *)`
        EclassRelation(&'a BTreeSet<ColumnId>),
    }
    use PrimaryCategory::{
        EclassRelation, EclassToEclass, EclassToLattice, PrimitiveRelation, PrimitiveToEclass,
        PrimitiveToLattice,
    };

    let is_symbolic = |x: ColumnId| theory.types[rel.columns[x]].kind == TypeKind::Symbolic;

    let (primary_index, classification): (IndexId, PrimaryCategory<'_>) = {
        let mut fd_indexes: Vec<(
            IndexId,
            &BTreeSet<ColumnId>,
            &BTreeMap<ColumnId, MergeTy>,
            &BTreeSet<BTreeSet<ColumnId>>,
        )> = vec![];
        let mut non_fd_indexes: Vec<(IndexId, &BTreeSet<ColumnId>, &BTreeSet<ColumnId>)> = vec![];
        for (id, index) in index_to_info.iter_enumerate() {
            match index {
                IndexInfo::Fd {
                    key_columns,
                    value_columns,
                    generate_check_value_subsets,
                } => {
                    fd_indexes.push((id, key_columns, value_columns, generate_check_value_subsets));
                }
                IndexInfo::NonFd {
                    key_columns,
                    value_columns,
                } => {
                    non_fd_indexes.push((id, key_columns, value_columns));
                }
            }
        }

        match fd_indexes.as_slice() {
            &[(id, key_columns, value_columns, _generate_check_value_subsets)] => {
                let key_has_symbolic = key_columns.iter().copied().any(is_symbolic);
                let value_has_symbolic = value_columns.keys().copied().any(is_symbolic);

                let category = match (key_has_symbolic, value_has_symbolic) {
                    (true, true) => EclassToEclass(key_columns, value_columns),
                    (true, false) => EclassToLattice(key_columns, value_columns),
                    (false, true) => PrimitiveToEclass(key_columns, value_columns),
                    (false, false) => PrimitiveToLattice(key_columns, value_columns),
                };

                (id, category)
            }
            [] => {
                let Some((id, key_columns, _value_columns)) = non_fd_indexes
                    .iter()
                    .copied()
                    .find(|&(_id, _key_columns, value_columns)| value_columns.is_empty())
                else {
                    panic!("if there is no FD index we need some \"all\" index");
                };

                if key_columns.iter().copied().any(is_symbolic) {
                    (id, EclassRelation(key_columns))
                } else {
                    (id, PrimitiveRelation(key_columns))
                }
            }
            [..] => {
                panic!("TODO: implement multiple FD, it is sound if we have Eclass -> Eclass")
            }
        }
    };

    let find_cols = |x: Box<dyn Iterator<Item = ColumnId>>| -> Vec<TokenStream> {
        x.map(|x| {
            let ty = &theory.types[rel.columns[x]];
            let col_ident = ident::column(x);
            match ty.kind {
                TypeKind::Symbolic => {
                    let uf_ident = ident::type_uf(ty);
                    quote!(uf.#uf_ident.find(#col_ident))
                }
                TypeKind::Primitive { type_path: _ } => {
                    quote!(#col_ident)
                }
            }
        })
        .collect_vec()
    };

    let update_begin_impl = match classification {
        EclassToEclass(key_columns, value_columns)
        | EclassToLattice(key_columns, value_columns)
        | PrimitiveToEclass(key_columns, value_columns)
        | PrimitiveToLattice(key_columns, value_columns) => {
            let columns = rel.columns.enumerate().map(ident::column).collect_vec();

            let field_ident = ident::index_field(&index_to_info[primary_index]);

            let find_keys = find_cols(Box::new(key_columns.iter().copied()));
            let find_values = find_cols(Box::new(value_columns.keys().copied()));

            let has_union_merge = value_columns
                .values()
                .any(|m| matches!(m, MergeTy::Union));
            let table_name = rel.name;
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

            let merge_expr: TokenStream = {
                let merge: TokenStream = value_columns
                    .iter()
                    .map(|(&column, merge)| match merge {
                        MergeTy::Union => {
                            let val_y = ident::column_alt(column);
                            let val_x = ident::column(column);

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
                            let val_y = ident::column_alt(column);
                            let val_x = ident::column(column);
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
                            }
                        }
                        MergeTy::Lattice { call } => {
                            let val_y = ident::column_alt(column);
                            let val_x = ident::column(column);

                            let relation = theory.relations[*call].as_ref().unwrap();
                            let RelationKind::Primitive { takes_uf, .. } = relation.kind else {
                                panic!("lattice function is not primitive?")
                            };
                            let ident = format_ident!("{}", relation.name);
                            let uf_arg = if takes_uf {
                                quote!(uf,)
                            } else {
                                quote!()
                            };

                            quote! {
                                let old_val = *#val_y;
                                let (new_val,) = #ident(#uf_arg *#val_y, #val_x).next().unwrap();
                                *#val_y = new_val;
                                #val_x = new_val;
                                let changed = changed | (old_val != new_val);
                            }
                        },
                    })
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
                quote! {
                    {
                        let #entry_pat = entry.get_mut();
                        let changed = false;
                        #merge
                        if changed {
                            *timestamp = latest_timestamp;
                            self.dirty = true;
                        }
                    }
                }
            };

            let vacant_val = if can_subsume {
                quote! { (#(#find_values,)* latest_timestamp, false,) }
            } else {
                quote! { (#(#find_values,)* latest_timestamp,) }
            };

            let register_vacant_explain = if has_union_merge {
                let out_ident = ident::column(union_val_col.unwrap());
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

            quote! {
                for &(#(mut #columns,)*) in insertions {
                    let __canon_key = (#(#find_keys,)*);
                    match self.#field_ident.entry(__canon_key) {
                         runtime::HashMapEntry::Occupied(mut entry) => #merge_expr,
                         runtime::HashMapEntry::Vacant(entry) => {
                             #register_vacant_explain
                             entry.insert(#vacant_val);
                             self.dirty = true;
                         }
                    }
                }
            }
        }
        PrimitiveRelation(_key_columns) | EclassRelation(_key_columns) => {
            quote!(/* intentionally a no-op */)
        }
    };

    let update_impl = {
        match classification {
            EclassToEclass(key_columns, value_columns)
            | EclassToLattice(key_columns, value_columns)
            | PrimitiveToEclass(key_columns, value_columns) => {
                let (no_fresh_uprooted, update_num_uprooted): (Vec<_>, Vec<_>) = rel
                    .columns
                    .iter()
                    .unique()
                    .filter_map(|ty| {
                        let type_ = &theory.types[ty];
                        (type_.kind == TypeKind::Symbolic).then(|| {
                            let latest = ident::type_num_uprooted_at_latest_retain(type_);
                            let uf = ident::type_uf(type_);
                            (
                                quote!(self.#latest == uf.#uf.num_uprooted()),
                                quote!(self.#latest = uf.#uf.num_uprooted();),
                            )
                        })
                    })
                    .collect();

                let field_ident = ident::index_field(&index_to_info[primary_index]);

                let no_fresh_uprooted = no_fresh_uprooted
                    .into_iter()
                    .reduce(|a, b| quote! {#a && #b})
                    .unwrap_or(quote! { true });

                let key_ident = key_columns.iter().copied().map(ident::column).collect_vec();
                let value_ident = value_columns
                    .keys()
                    .copied()
                    .map(ident::column)
                    .collect_vec();

                let is_root = rel
                    .columns
                    .iter_enumerate()
                    .filter_map(|(c, ty)| {
                        let type_ = &theory.types[ty];
                        (type_.kind == TypeKind::Symbolic).then(|| {
                            let uf = ident::type_uf(type_);
                            let col = ident::column(c);
                            quote! {
                                uf.#uf.is_root_mut(&mut #col)
                            }
                        })
                    })
                    .reduce(|a, b| quote! { #a & #b })
                    .unwrap_or(quote! { true });

                let columns = rel.columns.enumerate().map(ident::column).collect_vec();

                let union_val_col = value_columns
                    .iter()
                    .find_map(|(&c, m)| matches!(m, MergeTy::Union).then_some(c));
                let table_name = rel.name;
                let (capture_orig_hash, stage_uprooted_explain) = if let Some(out_col) = union_val_col
                {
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
                    )
                } else {
                    (quote! {}, quote! {})
                };

                let retain_impl = if can_subsume {
                    quote! {
                        self.#field_ident.retain(|&(#(mut #key_ident,)*), &mut (#(mut #value_ident,)* _timestamp, subsumed,)| {
                            #capture_orig_hash
                            if #is_root {
                                true
                            } else {
                                #stage_uprooted_explain
                                insertions.push((#(#columns,)*));
                                if subsumed {
                                    self.pending_subsumes.push((#(#key_ident,)*));
                                }
                                false
                            }
                        });
                    }
                } else {
                    quote! {
                        self.#field_ident.retain(|&(#(mut #key_ident,)*), &mut (#(mut #value_ident,)* _timestamp)| {
                            #capture_orig_hash
                            if #is_root {
                                true
                            } else {
                                #stage_uprooted_explain
                                insertions.push((#(#columns,)*));
                                false
                            }
                        });
                    }
                };

                    let clear_staged_explain = if union_val_col.is_some() {
                        quote! {
                            if let Some(__ex) = &mut uf.explain {
                                __ex.clear_staged(#table_name);
                            }
                        }
                    } else {
                        quote! {}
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
                        self.update_begin(&insertions[offset..], uf, latest_timestamp);
                        #clear_staged_explain
                        true
                    } else {
                        false
                    }
                }
            }
            PrimitiveToLattice(..) | PrimitiveRelation(..) | EclassRelation(..) => {
                quote! { return false; }
            }
        }
    };

    let indexes_reconstruct_impl: TokenStream = {
        index_to_info
            .iter_enumerate()
            .filter_map(|(id, info)| {
                match classification {
                    EclassToEclass(..)
                    | EclassToLattice(..)
                    | PrimitiveToEclass(..)
                    | PrimitiveToLattice(..) => {
                        if id == primary_index {
                            return None;
                        }
                    }
                    PrimitiveRelation(..) | EclassRelation(..) => {}
                }

                match info {
                    IndexInfo::Fd { .. } => unreachable!(),
                    IndexInfo::NonFd {
                        key_columns,
                        value_columns,
                    } => {
                        let key_ident =
                            key_columns.iter().copied().map(ident::column).collect_vec();
                        let value_ident = value_columns
                            .iter()
                            .copied()
                            .map(ident::column)
                            .collect_vec();

                        let columns = rel.columns.enumerate().map(ident::column).collect_vec();

                        let sort_impl = {
                            let all_symbolic = rel.columns.enumerate().all(is_symbolic);

                            if key_columns.is_empty() {
                                quote! {}
                            } else if all_symbolic && rel.columns.len() <= 3 {
                                let mut is_key_col = tvec![false; rel.columns.len()];
                                for c in key_columns {
                                    is_key_col[*c] = true;
                                }

                                let bit_pattern: String = is_key_col
                                    .iter()
                                    .copied()
                                    .map(|x| if x { '1' } else { '0' })
                                    .collect();

                                let row_ident = format_ident!("RowSort{bit_pattern}");

                                if bit_pattern.chars().any(|c| c == '1') {
                                    quote! {
                                        <#row_ident<()>>::sort(&mut self.all);
                                    }
                                } else {
                                    // ???
                                    // this happens in eggcc benchmark for some reason.
                                    quote! {}
                                }
                            } else {
                                quote! {
                                    self.all.sort_unstable_by_key(
                                        |&(#(#columns,)* timestamp,)|
                                            (#(#key_ident,)*)
                                    );
                                }
                            }
                        };

                        let field = ident::index_field(info);

                        let reconstruct = quote! {
                            #sort_impl

                            self.#field.reconstruct(
                                &mut self.all,
                                |(#(#columns,)* timestamp,)| (#(#key_ident,)*),
                                |(#(#columns,)* timestamp,)| (#(#value_ident,)* timestamp,),
                            );
                        };
                        Some(reconstruct)
                    }
                }
            })
            .collect()
    };

    let (update_finalize_impl, deferred_update_impl) = {
        let reset_num_uprooted_at_latest_retain_impl: TokenStream = rel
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
            quote! { RadixSortable::wrap(&mut self.new).voracious_sort(); }
        } else {
            quote! { self.new.sort_unstable(); }
        };

        let field_ident = ident::index_field(&index_to_info[primary_index]);
        let columns = rel.columns.enumerate().map(ident::column).collect_vec();
        let cols_find = find_cols(Box::new(rel.columns.enumerate()));

        let (prepare_new_and_all_impl, early_return_if_clean) = match classification {
            EclassToEclass(key_columns, value_columns)
            | EclassToLattice(key_columns, value_columns)
            | PrimitiveToEclass(key_columns, value_columns)
            | PrimitiveToLattice(key_columns, value_columns) => {
                let key_ident = key_columns.iter().copied().map(ident::column).collect_vec();
                let value_ident = value_columns
                    .keys()
                    .copied()
                    .map(ident::column)
                    .collect_vec();
                let columns = rel.columns.enumerate().map(ident::column).collect_vec();

                let body = if can_subsume {
                    quote! {
                        // find is not needed because this index is used for congruence closure

                        self.new.extend(
                            self.#field_ident.iter()
                            .filter_map(|(&(#(#key_ident,)*), &(#(#value_ident,)* timestamp, subsumed,))| {
                                if !subsumed && timestamp == latest_timestamp {
                                    Some((#(#columns,)*))
                                } else {
                                    None
                                }
                            })
                        );

                        #sort_new_impl

                        self.all.clear();
                        self.all.extend(
                            self.#field_ident.iter()
                                .filter_map(|(&(#(#key_ident,)*), &(#(#value_ident,)* timestamp, subsumed,))| {
                                    (!subsumed).then_some((#(#columns,)* timestamp,))
                                })
                        );
                    }
                } else {
                    quote! {
                        // find is not needed because this index is used for congruence closure

                        self.new.extend(
                            self.#field_ident.iter()
                            .filter_map(|(&(#(#key_ident,)*), &(#(#value_ident,)* timestamp,))| {
                                if timestamp == latest_timestamp {
                                    Some((#(#columns,)*))
                                } else {
                                    None
                                }
                            })
                        );

                        // NOTE: since we get all elements of new from an index, we already know that it is
                        // deduplicated.
                        // we get a regression if it is not sorted.
                        #sort_new_impl

                        // NOTE: we could just reuse the allocation for insertions to maintain all.
                        // This is canonical because entire index is canonicalized in update() +
                        // update_begin().
                        self.all.clear();
                        self.all.extend(
                            self.#field_ident.iter()
                                .map(|(&(#(#key_ident,)*), &(#(#value_ident,)* timestamp,))| (#(#columns,)* timestamp,))
                        );
                    }
                };
                let guard = quote! {
                    if !self.dirty {
                        insertions.clear();
                        #reset_num_uprooted_at_latest_retain_impl
                        return;
                    }
                    self.dirty = false;
                };
                (body, guard)
            }
            PrimitiveRelation(key_columns) | EclassRelation(key_columns) => {
                let key_ident = key_columns.iter().copied().map(ident::column).collect_vec();
                let is_eclass = matches!(classification, EclassRelation(_));

                let not_in_old = quote! {
                    !self.#field_ident.contains_key(&(#(#key_ident,)*))
                };

                let sym_ufs = rel
                    .columns
                    .iter()
                    .unique()
                    .filter_map(|ty| {
                        let type_ = &theory.types[ty];
                        (type_.kind == TypeKind::Symbolic).then(|| ident::type_uf(type_))
                    })
                    .collect_vec();
                let guard = if is_eclass {
                    if can_delete {
                        quote! {
                            let has_uproots = false #(|| uf.#sym_ufs.num_uprooted() > 0)*;
                            if insertions.is_empty() && !has_uproots && self.pending_deletes.is_empty() {
                                #reset_num_uprooted_at_latest_retain_impl
                                return;
                            }
                        }
                    } else {
                        quote! {
                            let has_uproots = false #(|| uf.#sym_ufs.num_uprooted() > 0)*;
                            if insertions.is_empty() && !has_uproots {
                                #reset_num_uprooted_at_latest_retain_impl
                                return;
                            }
                        }
                    }
                } else if can_delete {
                    quote! {
                        if insertions.is_empty() && self.pending_deletes.is_empty() {
                            return;
                        }
                    }
                } else {
                    quote! {
                        if insertions.is_empty() {
                            return;
                        }
                    }
                };

                let rebuild_from_old = if is_eclass {
                    quote! {
                        let mut any_uprooted = false;
                        self.all.clear();
                        for ((#(#columns,)*), (timestamp,)) in self.#field_ident.iter_key_value() {
                            let canon = (#(#cols_find,)*);
                            if canon == (#(#columns,)*) {
                                self.all.push((#(#columns,)* timestamp,));
                            } else {
                                any_uprooted = true;
                                insertions.push(canon);
                            }
                        }
                    }
                } else {
                    quote! {
                        let any_uprooted = false;
                        self.all.clear();
                        self.all.extend(
                            self.#field_ident.iter_key_value().map(|((#(#columns,)*), (timestamp,))| {
                                (#(#columns,)* timestamp,)
                            })
                        );
                    }
                };

                let apply_non_fd_deletes = if can_delete {
                    quote! {
                        let mut any_deleted = false;
                        if !self.pending_deletes.is_empty() {
                            let to_delete: std::collections::BTreeSet<_> = self.pending_deletes.drain(..).collect();
                            let before_all = self.all.len();
                            self.all.retain(|&(#(#columns,)* _timestamp,)| !to_delete.contains(&(#(#columns,)*)));
                            let before_new = self.new.len();
                            self.new.retain(|row| !to_delete.contains(row));
                            any_deleted = self.all.len() != before_all || self.new.len() != before_new;
                        }
                    }
                } else {
                    quote! {
                        let any_deleted = false;
                    }
                };

                let body = quote! {
                    assert_eq!(self.new.len(), 0);
                    self.deferred_update();

                    #[cfg(debug_assertions)]
                    {
                        let mut old: Vec<_> = self.#field_ident.iter_key_value().map(|((#(#columns,)*), _)| {
                            (#(#columns,)*)
                        }).collect();
                        let n = old.len();
                        old.sort();
                        old.dedup();

                        assert_eq!(n, old.len(), "old contains only unique elements");
                    }

                    #rebuild_from_old

                    self.new.extend(
                        insertions
                            .iter()
                            .map(|&(#(#columns,)*)| (#(#cols_find,)*))
                            .filter(|&(#(#columns,)*)| #not_in_old)
                    );

                    #sort_new_impl
                    self.new.dedup();

                    #apply_non_fd_deletes

                    if !any_uprooted && !any_deleted && self.new.is_empty() {
                        insertions.clear();
                        #reset_num_uprooted_at_latest_retain_impl
                        return;
                    }

                    self.all.extend(
                        self.new.iter().copied().map(|(#(#columns,)*)| (#(#columns,)* latest_timestamp,))
                    );
                };
                (body, guard)
            }
        };

        (
            quote! {
                assert!(self.new.is_empty());

                #early_return_if_clean
                #prepare_new_and_all_impl
                insertions.clear();

                #[cfg(debug_assertions)]
                {
                    self.new.iter().for_each(|&(#(#columns,)*)| {
                        assert_eq!((#(#columns,)*), (#(#cols_find,)*), "new is canonical");
                    });

                    let mut new = self.new.clone();
                    new.sort();
                    new.dedup();
                    assert_eq!(new.len(), self.new.len(), "new only has unique elements");


                    self.all.iter().for_each(|&(#(#columns,)* _timestamp)| {
                        assert_eq!((#(#columns,)*), (#(#cols_find,)*), "all is canonical");
                    });

                    let mut all_: Vec<_> = self.all.clone();
                    all_.sort();
                    all_.dedup();
                    assert_eq!(all_.len(), self.all.len(), "all only has unique elements");

                    let mut all_: Vec<_> = self.all.iter().map(|&(#(#columns,)* _timestamp)| (#(#columns,)*)).collect();

                    all_.sort();
                    all_.dedup();
                    assert_eq!(all_.len(), self.all.len(), "all does not have duplicate timestamps");
                }

                // At this point we know that there is no overlap between old and new because of
                // filtering
                //
                // We also know that new only contains root e-classes.
                self.deferred = true;

                // to run eagerly:
                // self.deferred_update();

                #reset_num_uprooted_at_latest_retain_impl
            },
            quote! {
                #indexes_reconstruct_impl
            },
        )
    };

    let (subsume_field, subsume_method) = if can_subsume {
        match classification {
            EclassToEclass(key_columns, value_columns)
            | EclassToLattice(key_columns, value_columns)
            | PrimitiveToEclass(key_columns, value_columns)
            | PrimitiveToLattice(key_columns, value_columns) => {
                let field_ident = ident::index_field(&index_to_info[primary_index]);
                let key_ty = key_columns
                    .iter()
                    .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]))
                    .collect_vec();
                let key_ident = key_columns.iter().copied().map(ident::column).collect_vec();
                let find_keys = find_cols(Box::new(key_columns.iter().copied()));
                let val_ignore = value_columns.keys().map(|_| quote!(_)).collect_vec();
                (
                    quote! { pending_subsumes: Vec<(#(#key_ty,)*)>, },
                    quote! {
                        #[allow(unused_variables)]
                        fn apply_subsumes(
                            &mut self,
                            subsumes: &mut Vec<(#(#key_ty,)*)>,
                            uf: &mut Unification,
                        ) {
                            for (#(#key_ident,)*) in subsumes.drain(..).chain(self.pending_subsumes.drain(..)) {
                                if let Some((#(#val_ignore,)* _timestamp, subsumed,)) =
                                    self.#field_ident.get_mut(&(#(#find_keys,)*))
                                {
                                    if !*subsumed {
                                        *subsumed = true;
                                        self.dirty = true;
                                    }
                                }
                            }
                        }
                    },
                )
            }
            PrimitiveRelation(..) | EclassRelation(..) => {
                panic!("subsume is only supported on FD relations")
            }
        }
    } else {
        (quote!(), quote!())
    };

    let (delete_field, delete_method) = if can_delete {
        match classification {
            EclassToEclass(key_columns, _)
            | EclassToLattice(key_columns, _)
            | PrimitiveToEclass(key_columns, _)
            | PrimitiveToLattice(key_columns, _) => {
                let field_ident = ident::index_field(&index_to_info[primary_index]);
                let key_ty = key_columns
                    .iter()
                    .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]))
                    .collect_vec();
                let key_ident = key_columns.iter().copied().map(ident::column).collect_vec();
                let find_keys = find_cols(Box::new(key_columns.iter().copied()));
                (
                    quote! {},
                    quote! {
                        #[allow(unused_variables)]
                        fn apply_deletes(
                            &mut self,
                            deletes: &mut Vec<(#(#key_ty,)*)>,
                            uf: &mut Unification,
                        ) -> bool {
                            let mut removed = false;
                            for (#(#key_ident,)*) in deletes.drain(..) {
                                if self.#field_ident.remove(&(#(#find_keys,)*)).is_some() {
                                    self.dirty = true;
                                    removed = true;
                                }
                            }
                            removed
                        }
                    },
                )
            }
            PrimitiveRelation(key_columns) | EclassRelation(key_columns) => {
                let key_ty = key_columns
                    .iter()
                    .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]))
                    .collect_vec();
                let key_ident = key_columns.iter().copied().map(ident::column).collect_vec();
                let find_keys = find_cols(Box::new(key_columns.iter().copied()));
                (
                    quote! { pending_deletes: Vec<(#(#key_ty,)*)>, },
                    quote! {
                        #[allow(unused_variables)]
                        fn apply_deletes(
                            &mut self,
                            deletes: &mut Vec<(#(#key_ty,)*)>,
                            uf: &mut Unification,
                        ) -> bool {
                            let mut any = false;
                            for (#(#key_ident,)*) in deletes.drain(..) {
                                self.pending_deletes.push((#(#find_keys,)*));
                                any = true;
                            }
                            any
                        }
                    },
                )
            }
        }
    } else {
        (quote!(), quote!())
    };

    (
        quote! {
            // Called once at beginning of canonicalization.
            #[allow(unreachable_code, clippy::panic, clippy::unwrap_used)]
            fn update_begin(&mut self, insertions: &[Self::Row], uf: &mut Unification, latest_timestamp: TimeStamp) {
                // everything in "insertions" is considered new.
                #update_begin_impl
            }
            fn update(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, latest_timestamp: TimeStamp) -> bool {
                #update_impl
            }
            fn update_finalize(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, latest_timestamp: TimeStamp) {
                // everything in "insertions" is considered new.
                #update_finalize_impl
            }
            fn deferred_update(&mut self) {
                if self.deferred {
                    self.deferred = false;
                    #deferred_update_impl
                }
            }
        },
        subsume_field,
        subsume_method,
        delete_field,
        delete_method,
    )
}

/// Generate iter check and entry for a given index.
fn per_index(
    rel: &RelationData,
    theory: &Theory,
    index: &IndexInfo,
    can_subsume: bool,
) -> TokenStream {
    match index {
        IndexInfo::Fd {
            key_columns,
            value_columns,
            generate_check_value_subsets,
        } => {
            let check_fns = generate_check_value_subsets
                .iter()
                .map(|check_value_subset| {
                    assert!(!check_value_subset.is_empty());
                    let (arg, arg_types) = Iterator::chain(key_columns.iter(), check_value_subset)
                        .copied()
                        .collect::<BTreeSet<ColumnId>>()
                        .into_iter()
                        .map(|c| {
                            (
                                ident::column(c),
                                ident::type_ty(&theory.types[rel.columns[c]]),
                            )
                        })
                        .collect_vecs();
                    let key = key_columns.iter().map(|&c| ident::column(c)).collect_vec();
                    let val = value_columns
                        .iter()
                        .map(|(&c, _)| ident::column_alt(c))
                        .collect_vec();
                    let (value_subset, value_subset_alt) = check_value_subset
                        .iter()
                        .map(|&c| (ident::column(c), ident::column_alt(c)))
                        .collect_vecs();
                    let check_extra_ident = ident::index_check(
                        &Iterator::chain(key_columns.iter(), check_value_subset)
                            .copied()
                            .collect(),
                    );
                    let iter_all_ident = ident::index(ident::Q::IterAll, index);
                    quote! {
                        fn #check_extra_ident(&self, (#(#arg,)*): (#(#arg_types,)*)) -> bool {
                            self.#iter_all_ident((#(#key,)*))
                                .next()
                                .is_some_and(|(#(#val,)*)| true #(&& #value_subset == #value_subset_alt)*)
                        }
                    }
                });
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
            let (val, val_ty, entry_make_value):
                (Vec<syn::Ident>, Vec<TokenStream>, Vec<Option<TokenStream>>) =
                 value_columns.iter().map(|(&c,m)| {
                let ty = &theory.types[rel.columns[c]];
                let uf = ident::type_uf(ty);
                (
                    ident::column(c),
                    ident::type_ty(ty),
                    match m {
                        MergeTy::Union => Some(quote! {
                            uf.#uf.add_eclass()
                        }),
                        MergeTy::Panic => Some(quote! {
                            panic!("entry on value not present in database for a panic-merge implicit rule")
                        }),
                        MergeTy::Lattice { call: _ } => None,
                    }
                )
            }).collect_vecs();

            let index_field = ident::index_field(index);
            let iter_all_ident = ident::index(ident::Q::IterAll, index);
            let iter_old_ident = ident::index(ident::Q::IterOld, index);
            let entry_ident = ident::index(ident::Q::Entry, index);
            let check_ident = ident::index_check(key_columns);
            let relation_delta = ident::delta_row(rel);

            let has_panic_merge = value_columns
                .values()
                .any(|m| matches!(m, MergeTy::Panic));
            let entry_impl = if has_panic_merge {
                let entry_lookup = if can_subsume {
                    quote! {
                        if let Some((#(#val,)* _timestamp, _subsumed,)) = self.#index_field.get(&(#(#key,)*)).copied() {
                            return (#(#val,)*);
                        }
                    }
                } else {
                    quote! {
                        if let Some((#(#val,)*)) = self.#iter_all_ident((#(#key,)*)).next() {
                            return (#(#val,)*);
                        }
                    }
                };
                quote! {
                    #[allow(clippy::panic)]
                    fn #entry_ident(&self, (#(#key,)*): (#(#key_ty,)*), _delta: &mut Delta, _uf: &mut Unification) -> (#(#val_ty,)*) {
                        #entry_lookup
                        panic!("entry on value not present in database for a panic-merge implicit rule")
                    }
                }
            } else if let Some(entry_make_value) =
                entry_make_value.into_iter().collect::<Option<Vec<_>>>()
            {
                let entry_lookup = if can_subsume {
                    quote! {
                        if let Some((#(#val,)* _timestamp, _subsumed,)) = self.#index_field.get(&(#(#key,)*)).copied() {
                            return (#(#val,)*);
                        }
                    }
                } else {
                    quote! {
                        if let Some((#(#val,)*)) = self.#iter_all_ident((#(#key,)*)).next() {
                            return (#(#val,)*);
                        }
                    }
                };
                quote! {
                    fn #entry_ident(&self, (#(#key,)*): (#(#key_ty,)*), delta: &mut Delta, uf: &mut Unification) -> (#(#val_ty,)*) {
                        #entry_lookup
                        #(let #val = #entry_make_value;)*
                        delta.#relation_delta.push((#(#all,)*));
                        (#(#val,)*)
                    }
                }
            } else {
                quote!()
            };

            let (iter_all_body, iter_old_body) = if can_subsume {
                (
                    quote! {
                        self.#index_field.get(&(#(#key,)*)).into_iter().copied()
                            .filter_map(|(#(#val,)* _timestamp, subsumed,)| (!subsumed).then_some((#(#val,)*)))
                    },
                    quote! {
                        self.#index_field.get(&(#(#key,)*)).into_iter().copied()
                            .filter_map(move |(#(#val,)* timestamp, subsumed,)| (!subsumed && timestamp <= since).then_some((#(#val,)*)))
                    },
                )
            } else {
                (
                    quote! {
                        self.#index_field.get(&(#(#key,)*)).into_iter().copied()
                            .map(|(#(#val,)* _timestamp,)| (#(#val,)*))
                    },
                    quote! {
                        self.#index_field.get(&(#(#key,)*)).into_iter().copied()
                            .filter_map(move |(#(#val,)* timestamp,)| (timestamp <= since).then_some((#(#val,)*)))
                    },
                )
            };

            quote! {
                fn #iter_all_ident(&self, (#(#key,)*): (#(#key_ty,)*)) -> impl Iterator<Item = (#(#val_ty,)*)> + use<'_> {
                    #iter_all_body
                }
                fn #iter_old_ident(&self, (#(#key,)*): (#(#key_ty,)*), since: TimeStamp) -> impl Iterator<Item = (#(#val_ty,)*)> + use<'_> {
                    #iter_old_body
                }
                #entry_impl
                fn #check_ident(&self, (#(#key,)*): (#(#key_ty,)*)) -> bool {
                    self.#iter_all_ident((#(#key,)*)).next().is_some()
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

            let index_field = ident::index_field(index);
            let iter_all_ident = ident::index(ident::Q::IterAll, index);
            let iter_old_ident = ident::index(ident::Q::IterOld, index);
            let check_ident = ident::index_check(key_columns);
            quote! {
                fn #iter_all_ident(&self, (#(#key,)*): (#(#key_ty,)*)) -> impl Iterator<Item = (#(#val_ty,)*)> + use<'_> {
                    self.#index_field.iter((#(#key,)*))
                        .map(|(#(#val,)* _timestamp)| (#(#val,)*))
                }
                fn #iter_old_ident(&self, (#(#key,)*): (#(#key_ty,)*), since: TimeStamp) -> impl Iterator<Item = (#(#val_ty,)*)> + use<'_> {
                    self.#index_field.iter((#(#key,)*))
                        .filter_map(move |(#(#val,)* timestamp,)| (timestamp <= since).then_some((#(#val,)*)))
                }
                fn #check_ident(&self, (#(#key,)*): (#(#key_ty,)*)) -> bool {
                    self.#iter_all_ident((#(#key,)*)).next().is_some()
                }
            }
        }
    }
}
