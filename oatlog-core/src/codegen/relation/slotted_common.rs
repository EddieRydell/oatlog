//! Shared setup state computed once for all four slotted table layouts.

use crate::{
    codegen::{
        MultiUnzipVec as _, ident,
        relation::{
            CommonAuxFields, TableConfig, codegen_common_aux_fields,
            secondary::codegen_slotted_secondary_index,
        },
        serde_derive, serde_map_attr, serde_skip,
    },
    ids::ColumnId,
    lir::TypeKind,
};
use itertools::Itertools as _;
use proc_macro2::{Ident, TokenStream};
use quote::{format_ident, quote};

pub(crate) struct SlottedShared {
    pub(crate) serde_attr: TokenStream,
    pub(crate) serde_skip: TokenStream,
    pub(crate) serde_map: TokenStream,
    pub(crate) rel_enode_ty: Ident,
    pub(crate) secondary_fields: Vec<TokenStream>,
    pub(crate) secondary_field_idents: Vec<Ident>,
    pub(crate) secondary_deferred_flags: Vec<Ident>,
    pub(crate) secondary_deferred_fns: Vec<Ident>,
    pub(crate) secondary_catchup_fns: Vec<Ident>,
    pub(crate) secondary_apply_diff_fns: Vec<Ident>,
    pub(crate) secondary_query_methods: Vec<TokenStream>,
    pub(crate) secondary_deferred_methods: Vec<TokenStream>,
    pub(crate) uf_num_uprooted_at_latest_retain: Vec<Ident>,
    pub(crate) max_sym_fields: Vec<Ident>,
    pub(crate) max_sym_u32: Vec<TokenStream>,
    pub(crate) no_fresh_uprooted: TokenStream,
    pub(crate) update_num_uprooted: Vec<TokenStream>,
    pub(crate) reset_num_uprooted: Vec<TokenStream>,
    pub(crate) aux: CommonAuxFields,
    pub(crate) agg_src_reset: TokenStream,
    pub(crate) agg_src_mark: TokenStream,
}

impl SlottedShared {
    pub(crate) fn new(cfg: &TableConfig<'_>) -> Self {
        let rel = cfg.rel;
        let theory = cfg.theory;
        let serde_attr = serde_derive();
        let serde_skip = serde_skip();
        let serde_map = serde_map_attr();
        let rel_enode_ty = ident::rel_enode_ty(rel);

        let secondary_non_fds = cfg.secondary_non_fds();
        let mut secondary_fields = Vec::new();
        let mut secondary_field_idents = Vec::new();
        let mut secondary_deferred_flags = Vec::new();
        let mut secondary_deferred_fns = Vec::new();
        let mut secondary_catchup_fns = Vec::new();
        let mut secondary_apply_diff_fns = Vec::new();
        let mut secondary_query_methods = Vec::new();
        let mut secondary_deferred_methods = Vec::new();

        for &(_, key_columns, value_columns, info) in &secondary_non_fds {
            let (field_decl, def_meth, query_meths) = codegen_slotted_secondary_index(
                rel,
                theory,
                key_columns,
                value_columns,
                info,
                cfg.commutative,
            );
            let field_ident = ident::index_field(info);
            let flag_ident = ident::deferred_flag_index(info);
            let def_fn_ident = ident::deferred_update_index(info);
            let catchup_fn = format_ident!("catchup_{def_fn_ident}");
            let apply_diff_fn = format_ident!("apply_diff_{def_fn_ident}");
            secondary_fields.push(field_decl);
            secondary_field_idents.push(field_ident);
            secondary_deferred_flags.push(flag_ident);
            secondary_deferred_fns.push(def_fn_ident);
            secondary_catchup_fns.push(catchup_fn);
            secondary_apply_diff_fns.push(apply_diff_fn);
            secondary_query_methods.push(query_meths);
            secondary_deferred_methods.push(def_meth);
        }

        let (uf_num_uprooted_at_latest_retain, max_sym_fields, reset_num_uprooted): (
            Vec<_>,
            Vec<_>,
            Vec<_>,
        ) = rel
            .columns
            .iter()
            .unique()
            .filter_map(|ty| {
                let type_ = &theory.types[ty];
                type_.is_eclass().then(|| {
                    let latest = ident::type_num_uprooted_at_latest_retain(type_);
                    let max_sym = format_ident!("max_sym_{}_plus1", ident::type_uf(type_));
                    (latest.clone(), max_sym, quote! { self.#latest = 0; })
                })
            })
            .collect_vecs();

        let max_sym_u32: Vec<TokenStream> = max_sym_fields.iter().map(|_| quote! { u32 }).collect();

        let (no_fresh_uprooted_parts, update_num_uprooted): (Vec<_>, Vec<_>) = rel
            .columns
            .iter()
            .unique()
            .filter_map(|ty| {
                let type_ = &theory.types[ty];
                type_.is_eclass().then(|| {
                    let latest = ident::type_num_uprooted_at_latest_retain(type_);
                    let uf = ident::type_uf(type_);
                    let max_sym = format_ident!("max_sym_{}_plus1", uf);
                    let check = match type_.kind {
                        TypeKind::Slotted => quote! {
                            (self.#latest == uf.#uf.num_uprooted() || uf.#uf.min_uprooted() >= self.#max_sym)
                        },
                        TypeKind::Symbolic => quote! {
                            (self.#latest == uf.#uf.num_uprooted() || uf.#uf.min_uprooted() >= self.#max_sym)
                        },
                        TypeKind::Primitive { .. } => unreachable!(),
                    };
                    (check, quote! { self.#latest = uf.#uf.num_uprooted(); })
                })
            })
            .collect();
        let no_fresh_uprooted = no_fresh_uprooted_parts
            .into_iter()
            .reduce(|a, b| quote! { #a && #b })
            .unwrap_or(quote! { true });

        let aux = codegen_common_aux_fields(cfg);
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

        Self {
            serde_attr,
            serde_skip,
            serde_map,
            rel_enode_ty,
            secondary_fields,
            secondary_field_idents,
            secondary_deferred_flags,
            secondary_deferred_fns,
            secondary_catchup_fns,
            secondary_apply_diff_fns,
            secondary_query_methods,
            secondary_deferred_methods,
            uf_num_uprooted_at_latest_retain,
            max_sym_fields,
            max_sym_u32,
            no_fresh_uprooted,
            update_num_uprooted,
            reset_num_uprooted,
            aux,
            agg_src_reset,
            agg_src_mark,
        }
    }

    pub(crate) fn bump_sym(
        cfg: &TableConfig<'_>,
        c: ColumnId,
        expr: TokenStream,
    ) -> TokenStream {
        let type_ = &cfg.theory.types[cfg.rel.columns[c]];
        match type_.kind {
            TypeKind::Slotted => {
                let max_sym = format_ident!("max_sym_{}_plus1", ident::type_uf(type_));
                quote! { self.#max_sym = self.#max_sym.max(#expr.id.0 + 1); }
            }
            TypeKind::Symbolic => {
                let max_sym = format_ident!("max_sym_{}_plus1", ident::type_uf(type_));
                quote! { self.#max_sym = self.#max_sym.max(#expr.0 + 1); }
            }
            TypeKind::Primitive { .. } => quote! {},
        }
    }

    pub(crate) fn bump_raw_sym(
        cfg: &TableConfig<'_>,
        c: ColumnId,
        expr: TokenStream,
    ) -> TokenStream {
        let type_ = &cfg.theory.types[cfg.rel.columns[c]];
        if type_.is_eclass() {
            let max_sym = format_ident!("max_sym_{}_plus1", ident::type_uf(type_));
            quote! { self.#max_sym = self.#max_sym.max(#expr.0 + 1); }
        } else {
            quote! {}
        }
    }
}
