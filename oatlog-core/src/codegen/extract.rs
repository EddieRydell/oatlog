use crate::{
    codegen::{ident, serde_derive},
    ids::{ColumnId, TypeId},
    lir::{IndexInfo, RelationKind, Theory, TypeKind},
};
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use std::collections::BTreeMap;
pub(crate) fn codegen_extract(theory: &Theory) -> (TokenStream, TokenStream) {
    let mut enode_ty = TokenStream::new();
    let mut extract_expr_ty = TokenStream::new();
    let mut enode_inputs = TokenStream::new();
    let mut enode_default_cost = TokenStream::new();
    let mut map_extract = TokenStream::new();

    // Per-symbolic-sort typed enodes: TypeId -> (variants, same_sort_child_arms, dangling_arms, relation var idents)
    let mut sort_variants: BTreeMap<
        TypeId,
        (TokenStream, TokenStream, TokenStream, Vec<syn::Ident>),
    > = BTreeMap::new();

    for rel in &theory.relations {
        let Some(rel) = rel.as_ref() else {
            continue;
        };

        let RelationKind::Table {
            index_to_info,
            extract_cost,
            bound_slots,
            ..
        } = &rel.kind
        else {
            continue;
        };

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

            let is_symbolic = |x: ColumnId| theory.types[rel.columns[x]].is_eclass();

            let rel_ty = ident::rel_enode_ty(rel);

            if extract_cost.is_some() {
                let out_col = *value_columns.keys().next().unwrap();
                let out_type_id = rel.columns[out_col];
                if theory.types[out_type_id].is_eclass() {
                    let typed_inner = key_columns
                        .iter()
                        .copied()
                        .map(|x| ident::type_ty(&theory.types[rel.columns[x]]))
                        .reduce(|a, b| quote!(#a, #b))
                        .unwrap_or(quote!());
                    let pat_vars: Vec<syn::Ident> =
                        key_columns.iter().copied().map(ident::column).collect();
                    let push_children: Vec<TokenStream> = key_columns
                        .iter()
                        .copied()
                        .filter(|&x| rel.columns[x] == out_type_id)
                        .map(|x| {
                            let v = ident::column(x);
                            if theory.types[out_type_id].is_slotted() {
                                quote! { out.push(#v.id); }
                            } else {
                                quote! { out.push(#v); }
                            }
                        })
                        .collect();
                    let child_arm = quote! {
                        Self::#rel_ty(#(#pat_vars,)*) => {
                            #(#push_children)*
                        }
                    };
                    let dangling_arm = if theory.types[out_type_id].is_slotted() {
                        let bound_vars: Vec<syn::Ident> = key_columns
                            .iter()
                            .copied()
                            .filter(|c| bound_slots.contains(c))
                            .map(ident::column)
                            .collect();
                        let mut checks: Vec<TokenStream> = Vec::new();
                        for &c in key_columns {
                            if bound_slots.contains(&c) {
                                continue;
                            }
                            let v = ident::column(c);
                            let cty = &theory.types[rel.columns[c]];
                            if cty.is_slotted() {
                                checks.push(quote! {
                                    (#v.map != runtime::SlotMapId::EMPTY
                                        && !slots.get(#v.map).iter().all(|&(_, s)| {
                                            (false #(|| s == #bound_vars)*)
                                                || slots.contains_value(val_map, s)
                                        }))
                                });
                            } else if cty.name == "Slot" {
                                checks.push(quote! {
                                    !((false #(|| #v == #bound_vars)*)
                                        || slots.contains_value(val_map, #v))
                                });
                            }
                        }
                        if checks.is_empty() {
                            quote! { Self::#rel_ty(..) => false, }
                        } else {
                            quote! {
                                Self::#rel_ty(#(#pat_vars,)*) => false #(|| #checks)*,
                            }
                        }
                    } else {
                        quote! {}
                    };
                    let entry = sort_variants.entry(out_type_id).or_default();
                    entry.0.extend(quote!(#rel_ty(#typed_inner),));
                    entry.1.extend(child_arm);
                    entry.2.extend(dangling_arm);
                    entry.3.push(ident::rel_var(rel));
                }
            }

            enode_ty.extend({
                let inner = key_columns
                    .iter()
                    .copied()
                    .map(|x| {
                        if is_symbolic(x) {
                            quote!(Eclass)
                        } else {
                            let ty = &theory.types[rel.columns[x]];
                            ident::type_ty(ty)
                        }
                    })
                    .reduce(|a, b| quote!(#a, #b))
                    .unwrap_or(quote!());

                quote!(#rel_ty(#inner),)
            });

            extract_expr_ty.extend({
                let inner = key_columns
                    .iter()
                    .copied()
                    .map(|x| {
                        if is_symbolic(x) {
                            quote!(Box<Self>)
                        } else {
                            let ty = &theory.types[rel.columns[x]];
                            ident::type_ty(ty)
                        }
                    })
                    .reduce(|a, b| quote!(#a, #b))
                    .unwrap_or(quote!());
                quote!(#rel_ty(#inner),)
            });

            enode_inputs.extend({
                let columns: TokenStream = key_columns
                    .iter()
                    .copied()
                    .map(|x| {
                        let c = ident::column(x);
                        quote!(#c)
                    })
                    .reduce(|a, b| quote!(#a, #b))
                    .unwrap_or(quote!());

                let input_columns: TokenStream = key_columns
                    .iter()
                    .copied()
                    .filter(|&x| is_symbolic(x))
                    .map(|x| {
                        let c = ident::column(x);
                        quote!(#c)
                    })
                    .reduce(|a, b| quote!(#a, #b))
                    .unwrap_or(quote!());

                quote!(Enode::#rel_ty(#columns) => vec![#input_columns],)
            });

            enode_default_cost.extend({
                let cost_expr = match extract_cost {
                    Some(c) => quote!(Some(#c)),
                    None => quote!(None),
                };
                quote!(Enode::#rel_ty(..) => #cost_expr,)
            });

            map_extract.extend({
                let columns: TokenStream = key_columns
                    .iter()
                    .copied()
                    .map(|x| {
                        let c = ident::column(x);
                        quote!(#c)
                    })
                    .reduce(|a, b| quote!(#a, #b))
                    .unwrap_or(quote!());

                let rec_columns: TokenStream = key_columns
                    .iter()
                    .copied()
                    .map(|x| {
                        let col = ident::column(x);
                        if is_symbolic(x) {
                            quote!(Box::new(#col.map_extract(extract)?))
                        } else {
                            quote!(#col)
                        }
                    })
                    .reduce(|a, b| quote!(#a, #b))
                    .unwrap_or(quote!());

                quote! {
                    Enode::#rel_ty(#columns) => ExtractExpr::#rel_ty(
                        #rec_columns
                    ),
                }
            });

            break;
        }
    }

    let mut eclass_ty = TokenStream::new();
    let mut eclass_into = TokenStream::new();

    for ty in &theory.types {
        if !ty.is_eclass() {
            continue;
        }

        let variant_ident = ident::type_raw_ty(ty);
        let ty_ident = ident::type_ty(ty);
        eclass_ty.extend(quote!(#variant_ident(#ty_ident),));

        eclass_into.extend(quote! {
            impl From<#ty_ident> for Eclass {
                fn from(val: #ty_ident) -> Self {
                    Eclass::#variant_ident(val)
                }
            }
        });
    }

    let serde_attr = serde_derive();
    let mut per_sort_enode_enums = TokenStream::new();
    let mut per_sort_enode_methods = TokenStream::new();
    for (type_id, (variants, child_arms, dangling_arms, rel_vars)) in sort_variants {
        let ty_data = &theory.types[type_id];
        let sort_ty = ident::type_ty(ty_data);
        let sort_raw_ty = ident::type_raw_ty(ty_data);
        let sort_enode_ty = ident::sort_enode_ty(ty_data);
        let for_each_fn = ident::sort_for_each_enode(ty_data);
        let for_each_since_fn = format_ident!("{for_each_fn}_since");
        let count_fn = ident::sort_enode_count(ty_data);
        let dangling_method = if ty_data.is_slotted() {
            quote! {
                pub fn has_dangling_slot(&self, slots: &runtime::SlotMapArena, val_map: runtime::SlotMapId) -> bool {
                    match *self {
                        #dangling_arms
                    }
                }
            }
        } else {
            quote! {}
        };

        per_sort_enode_enums.extend(quote! {
            #[allow(unreachable_pub, unnameable_types, clippy::empty_enum_variants_with_brackets)]
            #[derive(Copy, Clone, Hash, Debug, Eq, PartialEq, Ord, PartialOrd)]
            #serde_attr
            pub enum #sort_enode_ty {
                #variants
            }
            #[allow(dead_code, unreachable_pub, unused_variables)]
            impl #sort_enode_ty {
                pub fn same_sort_children(&self, out: &mut Vec<#sort_raw_ty>) {
                    out.clear();
                    match *self {
                        #child_arms
                    }
                }
                #dangling_method
            }
        });
        per_sort_enode_methods.extend(quote! {
            #[allow(dead_code, unreachable_pub)]
            pub fn #for_each_fn(&self, mut f: impl FnMut(#sort_ty, #sort_enode_ty)) {
                #(self.#rel_vars.for_each_enode(&mut f);)*
            }
            #[allow(dead_code, unreachable_pub)]
            pub fn #for_each_since_fn(
                &self,
                since: runtime::TimeStamp,
                mut f: impl FnMut(#sort_ty, #sort_enode_ty),
            ) {
                let latest = self.latest_timestamp;
                #(self.#rel_vars.for_each_enode_since(since, latest, &mut f);)*
            }
            #[allow(dead_code, unreachable_pub)]
            pub fn #count_fn(&self) -> usize {
                0usize #(+ self.#rel_vars.len())*
            }
        });
    }

    (
        quote! {
            #per_sort_enode_enums

            #[allow(unreachable_pub, unnameable_types, clippy::empty_enum_variants_with_brackets)]
            #[derive(Copy, Clone, Hash, Debug, Eq, PartialEq, Ord, PartialOrd)]
            #serde_attr
            pub enum Enode {
                #enode_ty
            }

            #[allow(unreachable_pub, unnameable_types, clippy::empty_enum_variants_with_brackets)]
            #[derive(Copy, Clone, Hash, Debug, Eq, PartialEq, Ord, PartialOrd)]
            #serde_attr
            pub enum Eclass {
                #eclass_ty
            }

            #eclass_into

            #[allow(unreachable_pub, unnameable_types, clippy::empty_enum_variants_with_brackets)]
            #[derive(Clone, Hash, Debug, Eq, PartialEq, Ord, PartialOrd)]
            #serde_attr
            pub enum ExtractExpr {
                #extract_expr_ty
            }

            impl EnodeInputs<Eclass> for Enode {
                fn inputs(self) -> Vec<Eclass> {
                    match self {
                        #enode_inputs
                    }
                }
            }

            impl EnodeDefaultCost for Enode {
                fn default_cost(self) -> Option<u64> {
                    match self {
                        #enode_default_cost
                    }
                }
            }

            impl EclassMapExtract<Enode, ExtractExpr> for Eclass {
                #[allow(unreachable_code)]
                fn map_extract(self, extract: impl Fn(Self) -> Option<Enode> + Copy) -> Option<ExtractExpr> {
                    Some(match extract(self)? {
                        #map_extract
                    })
                }
            }
        },
        per_sort_enode_methods,
    )
}


pub(crate) fn codegen_typed_api(theory: &Theory) -> TokenStream {
    use crate::lir::MergeTy;
    const RESERVED_GET_NAMES: &[&str] = &[
        "total_relation_entry_count",
        "relation_entry_count",
        "total_uf_count",
        "uf_count",
    ];
    let mut methods = TokenStream::new();

    for rel in &theory.relations {
        let Some(rel) = rel.as_ref() else {
            continue;
        };
        let RelationKind::Table { index_to_info, .. } = &rel.kind else {
            continue;
        };

        let rel_var = ident::rel_var(rel);
        let rel_ty = ident::rel_ty(rel);
        let iter_fn = ident::rel_iter_api(rel);
        methods.extend(quote! {
            pub fn #iter_fn(&self) -> impl '_ + Iterator<Item = <#rel_ty as Relation>::Row> {
                self.#rel_var.iter_all()
            }
        });

        // Look for the primary FD whose single value column is the last column.
        let last_col = rel.columns.len().checked_sub(1).map(ColumnId);
        let primary_fd = last_col.and_then(|out_col| {
            index_to_info.iter().find_map(|info| match info {
                IndexInfo::Fd {
                    key_columns,
                    value_columns,
                    ..
                } if value_columns.len() == 1 && value_columns.contains_key(&out_col) => {
                    Some((info, key_columns, out_col, &value_columns[&out_col]))
                }
                _ => None,
            })
        });

        let Some((fd_info, key_columns, out_col, merge_ty)) = primary_fd else {
            continue;
        };

        let key_args: Vec<_> = key_columns.iter().copied().map(ident::column).collect();
        let key_tys: Vec<_> = key_columns
            .iter()
            .map(|&c| ident::type_ty(&theory.types[rel.columns[c]]))
            .collect();
        let canon_keys: Vec<_> = key_columns
            .iter()
            .map(|&c| {
                let arg = ident::column(c);
                let ty = &theory.types[rel.columns[c]];
                match ty.kind {
                    TypeKind::Symbolic => {
                        let uf = ident::type_uf(ty);
                        quote! { let #arg = self.uf.#uf.find(#arg); }
                    }
                    TypeKind::Slotted => {
                        let uf = ident::type_uf(ty);
                        quote! { let #arg = self.uf.#uf.find_applied(&mut self.uf.slots, #arg); }
                    }
                    TypeKind::Primitive { .. } => quote! {},
                }
            })
            .collect();

        let out_ty_data = &theory.types[rel.columns[out_col]];
        let out_ty = ident::type_ty(out_ty_data);
        let canon_out = match out_ty_data.kind {
            TypeKind::Symbolic => {
                let uf = ident::type_uf(out_ty_data);
                quote! { self.uf.#uf.find(out) }
            }
            TypeKind::Slotted => {
                let uf = ident::type_uf(out_ty_data);
                quote! { self.uf.#uf.find_applied(&mut self.uf.slots, out) }
            }
            TypeKind::Primitive { .. } => quote! { out },
        };
        let iter_all_ident = ident::index(ident::Q::IterAll, fd_info);
        let entry_ident = ident::index(ident::Q::Entry, fd_info);
        let insert_fn = ident::delta_insert_row(rel);
        let rel_has_slotted = rel.columns.iter().any(|ty| theory.types[ty].is_slotted());
        let is_unary_slotted_fd = rel.columns.len() == 2
            && key_columns.len() == 1
            && key_columns.contains(&ColumnId(0))
            && theory.types[rel.columns[ColumnId(0)]].is_slotted()
            && !out_ty_data.is_slotted();

        let snake = {
            use heck::ToSnakeCase as _;
            rel.name.to_snake_case()
        };
        if !RESERVED_GET_NAMES.contains(&snake.as_str()) {
            let get_fn = ident::rel_get_api(rel);
            let iter_call = if rel_has_slotted && !is_unary_slotted_fd {
                quote! { self.#rel_var.#iter_all_ident((#(#key_args,)*), &mut self.uf) }
            } else {
                quote! { self.#rel_var.#iter_all_ident((#(#key_args,)*)) }
            };
            methods.extend(quote! {
                #[allow(clippy::too_many_arguments)]
                pub fn #get_fn(&mut self #(, #key_args: #key_tys)*) -> Option<#out_ty> {
                    #(#canon_keys)*
                    #iter_call
                        .next()
                        .map(|(out,)| #canon_out)
                }
            });
        }

        match merge_ty {
            MergeTy::Union if out_ty_data.kind == TypeKind::Slotted => {
                let make_fn = ident::rel_make(rel);
                methods.extend(quote! {
                    #[allow(clippy::too_many_arguments)]
                    pub fn #make_fn(&mut self #(, #key_args: #key_tys)*) -> #out_ty {
                        #(#canon_keys)*
                        let (out,) = self.#rel_var.#entry_ident((#(#key_args,)*), &mut self.delta, &mut self.uf);
                        out
                    }
                });
            }
            MergeTy::Union if out_ty_data.kind == TypeKind::Symbolic => {
                let make_fn = ident::rel_make(rel);
                let out_uf = ident::type_uf(out_ty_data);
                let get_raw_call = if rel_has_slotted {
                    quote! { self.#rel_var.get_raw((#(#key_args,)*), &mut self.uf) }
                } else {
                    quote! { self.#rel_var.get_raw((#(#key_args,)*)) }
                };
                methods.extend(quote! {
                    #[allow(clippy::too_many_arguments)]
                    pub fn #make_fn(&mut self #(, #key_args: #key_tys)*) -> #out_ty {
                        #(#canon_keys)*
                        if let Some((out,)) = #get_raw_call {
                            return self.uf.#out_uf.find(out);
                        }
                        let out = self.uf.#out_uf.add_eclass();
                        self.delta.#insert_fn((#(#key_args,)* out,));
                        out
                    }
                });
            }
            MergeTy::Panic | MergeTy::Lattice { .. } => {
                let set_fn = ident::rel_set_api(rel);
                methods.extend(quote! {
                    #[allow(clippy::too_many_arguments)]
                    pub fn #set_fn(&mut self #(, #key_args: #key_tys)*, value: #out_ty) {
                        self.delta.#insert_fn((#(#key_args,)* value,));
                    }
                });
            }
            MergeTy::Union => {}
        }
    }

    methods
}

