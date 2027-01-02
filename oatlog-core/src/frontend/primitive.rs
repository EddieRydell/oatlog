#![allow(unused, reason = "noise until integrated")]

use std::{collections::BTreeSet, mem::take};

use darling::FromMeta;
use quote::ToTokens as _;
use syn::spanned::Spanned as _;

use crate::{
    MultiMapCollect as _,
    frontend::span::{MError, MResult, QSpan, Spanned, Str, bare_, err_},
    ids::{ColumnId, ImplicitRuleId, TypeId},
    typed_vec::TVec,
};

#[derive(Clone, Debug, FromMeta)]
struct PrimAttrMeta {
    name: String,
    #[darling(default)]
    id: Option<String>,
    #[darling(rename = "index", default)]
    index_to_main: Option<Vec<usize>>,
    #[darling(default)]
    fd: Option<bool>,
}

#[derive(Clone, Debug)]
pub(crate) struct PrimFunc {
    pub(crate) name: Str,
    pub(crate) columns: TVec<ColumnId, TypeId>,
    pub(crate) indexes: TVec<ImplicitRuleId, PrimIndex>,
}

/// Whether a `#[prim_func]` accepts the user's `(extern-context "...")` as its first parameter.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
pub(crate) enum PrimCtxKind {
    #[default]
    None,
    Ref,
    MutRef,
}

/// Return shape of a `#[prim_func]`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
pub(crate) enum PrimReturnKind {
    /// `-> impl Iterator<Item = (T,)>` or `-> impl Iterator<Item = ()>`
    #[default]
    Iter,
    /// `-> bool` (0-output predicate)
    BoolPred,
    /// `-> Option<T>` (0 or 1 output value)
    OptionVal,
    /// `-> T` (1 infallible output value)
    DirectVal,
    /// `-> (T,)` (1 infallible output value in a 1-tuple)
    TupleVal,
}

#[derive(Clone)]
pub(crate) struct PrimIndex {
    // out does not imply fd.
    pub(crate) out: BTreeSet<ColumnId>,
    pub(crate) index_to_main: TVec<ColumnId, ColumnId>,
    pub(crate) fd: bool,
    pub(crate) syn: syn::ItemFn,
    pub(crate) ident: String,
    pub(crate) takes_uf: bool,
    pub(crate) ctx_kind: PrimCtxKind,
    pub(crate) return_kind: PrimReturnKind,
    pub(crate) span: Option<QSpan>,
}
impl std::fmt::Debug for PrimIndex {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> Result<(), std::fmt::Error> {
        let Self {
            out,
            index_to_main,
            fd,
            syn,
            ident,
            takes_uf: _,
            ctx_kind: _,
            return_kind: _,
            span: _,
        } = self;
        f.debug_struct("PrimIndex")
            .field("out", out)
            .field("index_to_main", index_to_main)
            .field("fd", fd)
            .field("ident", ident)
            .finish()
    }
}

pub(crate) fn parse_prim_funcs(
    prim_funcs: proc_macro2::TokenStream,
    mut get_type: impl FnMut(Str) -> MResult<TypeId>,
) -> MResult<Vec<PrimFunc>> {
    let file = syn::parse2::<syn::File>(prim_funcs).map_err(|e| {
        bare_!(
            Some(QSpan::new(e.span(), e.to_string())),
            "failed to parse primitive Rust block: {e}"
        )
    })?;

    let mut parsed_items = Vec::with_capacity(file.items.len());
    for item in file.items {
        let syn::Item::Fn(mut item_fn) = item else {
            let sp = Some(QSpan::new(item.span(), item.to_token_stream().to_string()));
            return err_!(sp, "only `fn` items are allowed in primitive blocks");
        };

        let fn_span = Some(QSpan::new(
            item_fn.span(),
            item_fn.to_token_stream().to_string(),
        ));
        let all_attrs = take(&mut item_fn.attrs);
        let mut prim_attr = None;
        for attr in all_attrs {
            if attr.path().is_ident("prim_func") {
                if prim_attr.is_some() {
                    let sp = Some(QSpan::new(attr.span(), attr.to_token_stream().to_string()));
                    return err_!(sp, "duplicate `#[prim_func(...)]` attribute");
                }
                prim_attr = Some(attr);
            } else {
                item_fn.attrs.push(attr);
            }
        }
        let Some(attr) = prim_attr else {
            let fn_ident = &item_fn.sig.ident;
            return err_!(
                fn_span,
                "missing `#[prim_func(...)]` attribute on function `{fn_ident}`"
            );
        };
        let attr_span = Some(QSpan::new(attr.span(), attr.to_token_stream().to_string()));
        let meta = <PrimAttrMeta as FromMeta>::from_meta(&attr.meta)
            .map_err(|e| bare_!(attr_span, "invalid `#[prim_func(...)]` attribute: {e}"))?;

        let id = meta
            .id
            .clone()
            .unwrap_or_else(|| item_fn.sig.ident.to_string());
        parsed_items.push((id, (meta, item_fn, fn_span)));
    }

    parsed_items
        .into_iter()
        .collect_multimap()
        .into_values()
        .map(|group| {
            let mut expected_types: Option<TVec<ColumnId, Str>> = None;
            let mut expected_name: Option<Str> = None;
            let mut indexes: TVec<ImplicitRuleId, PrimIndex> = TVec::new();

            for (meta, item, span) in group {
                let (ctx_kind, inputs) = parse_input_ty(&item)?;
                let (return_kind, outputs) = parse_output_ty(&item)?;

                let total = inputs.len() + outputs.len();
                let index_to_main: TVec<ColumnId, ColumnId> = match &meta.index_to_main {
                    Some(idx) => {
                        if idx.len() != total {
                            let got = idx.len();
                            return err_!(
                                span,
                                "`#[prim_func]` index list has length {got}, expected {total}"
                            );
                        }
                        let mut seen = vec![false; total];
                        for &col in idx {
                            if col >= total || seen[col] {
                                return err_!(
                                    span,
                                    "`#[prim_func]` index must be a permutation of 0..{total}"
                                );
                            }
                            seen[col] = true;
                        }
                        idx.iter().map(|&x| ColumnId(x)).collect()
                    }
                    None => (0..total).map(ColumnId).collect(),
                };

                let types_index: TVec<ColumnId, Str> = inputs
                    .iter()
                    .copied()
                    .chain(outputs.iter().copied())
                    .collect();

                let types_main: TVec<ColumnId, Str> = TVec::from_iter_unordered(
                    types_index
                        .iter_enumerate()
                        .map(|(i, x)| (index_to_main[i], *x)),
                );

                if let Some(e) = expected_types.as_ref() {
                    if e != &types_main {
                        let prim_name = &meta.name;
                        return err_!(
                            span,
                            "inconsistent parameter/return types across `#[prim_func]` indexes for `{prim_name}`"
                        );
                    }
                }
                expected_types = Some(types_main);

                let name = Spanned::new(&*meta.name.leak(), span);

                if let Some(e) = expected_name {
                    if e != name {
                        return err_!(
                            span,
                            "inconsistent `name` across `#[prim_func]` indexes (`{e}` vs `{name}`)"
                        );
                    }
                }
                expected_name = Some(name);

                let out: BTreeSet<ColumnId> = (0..outputs.len())
                    .map(|x| x + inputs.len())
                    .map(ColumnId)
                    .map(|x| index_to_main[x])
                    .collect();

                let ident = item.sig.ident.to_string();

                let _: ImplicitRuleId = indexes.push(PrimIndex {
                    out,
                    index_to_main,
                    fd: meta.fd.unwrap_or(!outputs.is_empty()),
                    syn: item,
                    ident,
                    takes_uf: false,
                    ctx_kind,
                    return_kind,
                    span,
                });
            }

            let columns: TVec<ColumnId, TypeId> = expected_types
                .expect("collect_multimap groups are non-empty")
                .iter()
                .map(|x| get_type(*x))
                .collect::<MResult<Vec<_>>>()?
                .into_iter()
                .collect();
            Ok(PrimFunc {
                name: expected_name.expect("collect_multimap groups are non-empty"),
                columns,
                indexes,
            })
        })
        .collect()
}

fn parse_output_ty(item: &syn::ItemFn) -> MResult<(PrimReturnKind, Vec<Str>)> {
    let syn::ReturnType::Type(_, ret_ty) = &item.sig.output else {
        let sp = Some(QSpan::new(
            item.sig.span(),
            item.sig.to_token_stream().to_string(),
        ));
        return err_!(sp, "`#[prim_func]` must declare a return type");
    };
    let ret_span = Some(QSpan::new(
        ret_ty.span(),
        ret_ty.to_token_stream().to_string(),
    ));
    match &**ret_ty {
        syn::Type::ImplTrait(it) => {
            let Some(syn::TypeParamBound::Trait(syn::TraitBound { path, .. })) = it.bounds.first()
            else {
                return err_!(
                    ret_span,
                    "expected `impl Iterator<Item = (...)>` return type in `#[prim_func]`"
                );
            };
            let Some(syn::PathSegment {
                arguments: syn::PathArguments::AngleBracketed(angle),
                ..
            }) = path.segments.last()
            else {
                return err_!(
                    ret_span,
                    "expected `impl Iterator<Item = (...)>` return type in `#[prim_func]`"
                );
            };
            let Some(syn::GenericArgument::AssocType(syn::AssocType { ty, .. })) =
                angle.args.first()
            else {
                return err_!(
                    ret_span,
                    "expected `impl Iterator<Item = (...)>` return type in `#[prim_func]`"
                );
            };
            let syn::Type::Tuple(syn::TypeTuple { elems, .. }) = ty else {
                return err_!(
                    ret_span,
                    "expected tuple `Item = (...)` in `impl Iterator` return type of `#[prim_func]`"
                );
            };
            let outputs = elems.iter().map(parse_ty).collect::<MResult<Vec<_>>>()?;
            Ok((PrimReturnKind::Iter, outputs))
        }
        syn::Type::Tuple(syn::TypeTuple { elems, .. }) => {
            if elems.len() != 1 {
                return err_!(
                    ret_span,
                    "tuple `#[prim_func]` return type must have exactly 1 element"
                );
            }
            let outputs = elems.iter().map(parse_ty).collect::<MResult<Vec<_>>>()?;
            Ok((PrimReturnKind::TupleVal, outputs))
        }
        syn::Type::Path(syn::TypePath { path, qself: None }) => {
            let Some(seg) = path.segments.last() else {
                return err_!(ret_span, "empty return type path in `#[prim_func]`");
            };
            if seg.ident == "bool" && matches!(seg.arguments, syn::PathArguments::None) {
                return Ok((PrimReturnKind::BoolPred, vec![]));
            }
            if seg.ident == "Option" {
                if let syn::PathArguments::AngleBracketed(args) = &seg.arguments
                    && args.args.len() == 1
                    && let Some(syn::GenericArgument::Type(inner)) = args.args.first()
                {
                    return Ok((PrimReturnKind::OptionVal, vec![parse_ty(inner)?]));
                }
                return err_!(
                    ret_span,
                    "`Option` return type in `#[prim_func]` must have a single type argument"
                );
            }
            Ok((PrimReturnKind::DirectVal, vec![parse_ty(ret_ty)?]))
        }
        _ => err_!(ret_span, "unsupported `#[prim_func]` return type"),
    }
}

fn parse_input_ty(item: &syn::ItemFn) -> MResult<(PrimCtxKind, Vec<Str>)> {
    let mut ctx_kind = PrimCtxKind::None;
    let mut inputs = Vec::new();
    for (idx, arg) in item.sig.inputs.iter().enumerate() {
        let syn::FnArg::Typed(pat_ty) = arg else {
            let sp = Some(QSpan::new(arg.span(), arg.to_token_stream().to_string()));
            return err_!(sp, "`#[prim_func]` cannot take a `self` receiver");
        };
        if idx == 0 {
            if let syn::Type::Reference(ty_ref) = &*pat_ty.ty {
                ctx_kind = if ty_ref.mutability.is_some() {
                    PrimCtxKind::MutRef
                } else {
                    PrimCtxKind::Ref
                };
                continue;
            }
        }
        inputs.push(parse_ty(&pat_ty.ty)?);
    }
    Ok((ctx_kind, inputs))
}

fn parse_ty(x: &syn::Type) -> MResult<Str> {
    let ty_span = Some(QSpan::new(x.span(), x.to_token_stream().to_string()));
    let syn::Type::Path(syn::TypePath { path: x, qself: _ }) = x else {
        let ty_str = x.to_token_stream();
        return err_!(
            ty_span,
            "unsupported type `{ty_str}` in `#[prim_func]`; expected a sort type path"
        );
    };
    let Some(seg) = x.segments.last() else {
        return err_!(ty_span, "empty type path in `#[prim_func]`");
    };
    if seg.ident == "Applied" {
        if let syn::PathArguments::AngleBracketed(args) = &seg.arguments
            && args.args.len() == 1
            && let Some(syn::GenericArgument::Type(inner)) = args.args.first()
        {
            return parse_ty(inner);
        }
        return err_!(
            ty_span,
            "`Applied` type in `#[prim_func]` must have a single sort type argument"
        );
    }
    let ident = &seg.ident;

    let span = QSpan::from_tree(ident);
    let name: &'static str = match ident.to_string().as_str() {
        "OrdF64" => "f64",
        "IString" => "String",
        other => other.to_owned().leak(),
    };

    Ok(Spanned::new(name, Some(span)))
}

pub(crate) fn runtime_primitive_functions() -> proc_macro2::TokenStream {
    use quote::quote;
    quote! {
        // TODO: unclear if checked_add is potentially useful to avoid panics other than for premise.
        // In other words, panic free constant propagation must be done within premise itself.
        // Entry will just panic, but I guess that is fine.

        // TODO: add alias annotations between these relations when that is supported in the
        // backend.

        #[prim_func(name = "+", id = "i64_add", index = [0, 1, 2], fd = true)]
        fn i64_add012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { a.checked_add(b).map(|x| (x,)).into_iter() }

        #[prim_func(name = "-", id = "i64_sub", index = [0, 1, 2], fd = true)]
        fn i64_sub012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { a.checked_sub(b).map(|x| (x,)).into_iter() }

        #[prim_func(name = "*", id = "i64_mul", index = [0, 1, 2], fd = true)]
        fn i64_mul012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { a.checked_mul(b).map(|x| (x,)).into_iter() }

        #[prim_func(name = "/", id = "i64_div", index = [0, 1, 2], fd = true)]
        fn i64_div012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { a.checked_div(b).map(|x| (x,)).into_iter() }

        #[prim_func(name = "%", id = "i64_rem", index = [0, 1, 2], fd = true)]
        fn i64_rem012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { a.checked_rem(b).map(|x| (x,)).into_iter() }

        #[prim_func(name = "&", id = "i64_bitand", index = [0, 1, 2], fd = true)]
        fn i64_bitand012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { std::iter::once((a & b,)) }

        #[prim_func(name = "|", id = "i64_bitor", index = [0, 1, 2], fd = true)]
        fn i64_bitor012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { std::iter::once((a | b,)) }

        #[prim_func(name = "^", id = "i64_bitxor", index = [0, 1, 2], fd = true)]
        fn i64_bitxor012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { std::iter::once((a ^ b,)) }

        #[prim_func(name = "<<", id = "i64_bitshl", index = [0, 1, 2], fd = true)]
        fn i64_bitshl012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { a.checked_shl(b.try_into().unwrap()).map(|x| (x,)).into_iter() }

        #[prim_func(name = ">>", id = "i64_bitshr", index = [0, 1, 2], fd = true)]
        fn i64_bitshr012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { a.checked_shr(b.try_into().unwrap()).map(|x| (x,)).into_iter() }

        #[prim_func(name = "not-i64", id = "i64_bitnot", index = [0, 1], fd = true)]
        fn i64_bitnot01(a: i64) -> impl Iterator<Item = (i64,)> { std::iter::once((!a,)) }

        #[prim_func(name = "log2", id = "i64_log2", index = [0, 1], fd = true)]
        fn i64_log01(a: i64) -> impl Iterator<Item = (i64,)> { std::iter::once((a.ilog2() as i64,)) }

        #[prim_func(name = "min", id = "i64_min", index = [0, 1, 2], fd = true)]
        fn i64_min012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { std::iter::once((a.min(b),)) }

        #[prim_func(name = "max", id = "i64_max", index = [0, 1, 2], fd = true)]
        fn i64_max012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { std::iter::once((a.max(b),)) }

        #[prim_func(name = ">", id = "i64_gt", index = [0, 1], fd = true)]
        fn i64_gt01(a: i64, b: i64) -> impl Iterator<Item = ()> { (a > b).then_some(()).into_iter() }

        #[prim_func(name = "<", id = "i64_lt", index = [0, 1], fd = true)]
        fn i64_lt01(a: i64, b: i64) -> impl Iterator<Item = ()> { (a < b).then_some(()).into_iter() }

        #[prim_func(name = ">=", id = "i64_gte", index = [0, 1], fd = true)]
        fn i64_gte01(a: i64, b: i64) -> impl Iterator<Item = ()> { (a >= b).then_some(()).into_iter() }

        #[prim_func(name = "<=", id = "i64_lte", index = [0, 1], fd = true)]
        fn i64_lte01(a: i64, b: i64) -> impl Iterator<Item = ()> { (a <= b).then_some(()).into_iter() }

        #[prim_func(name = "!=", id = "i64_ne", index = [0, 1], fd = true)]
        fn i64_ne01(a: i64, b: i64) -> impl Iterator<Item = ()> { (a != b).then_some(()).into_iter() }

        #[prim_func(name = "not", id = "bool_not", index = [0, 1], fd = true)]
        fn bool_not01(a: bool) -> impl Iterator<Item = (bool,)> { once((!a,)) }

        #[prim_func(name = "and", id = "bool_and", index = [0, 1, 2], fd = true)]
        fn bool_and01(a: bool, b: bool) -> impl Iterator<Item = (bool,)> { once((a && b,)) }

        #[prim_func(name = "or", id = "bool_or", index = [0, 1, 2], fd = true)]
        fn bool_or01(a: bool, b: bool) -> impl Iterator<Item = (bool,)> { once((a || b,)) }

        #[prim_func(name = "xor", id = "bool_xor", index = [0, 1, 2], fd = true)]
        fn bool_xor01(a: bool, b: bool) -> impl Iterator<Item = (bool,)> { once((a ^ b,)) }

        #[prim_func(name = "=>", id = "bool_implies", index = [0, 1, 2], fd = true)]
        fn bool_implies01(a: bool, b: bool) -> impl Iterator<Item = (bool,)> { once((!a || b,)) }

        #[prim_func(name = "bool-=", id = "i64_bool_eq", index = [0, 1, 2], fd = true)]
        fn i64_bool_eq012(a: i64, b: i64) -> impl Iterator<Item = (bool,)> { once((a == b,)) }

        #[prim_func(name = "+", id = "f64_add", index = [0, 1, 2], fd = true)]
        fn f64_add012(a: OrdF64, b: OrdF64) -> impl Iterator<Item = (OrdF64,)> { once((OrdF64(a.0 + b.0),)) }

        #[prim_func(name = "-", id = "f64_sub", index = [0, 1, 2], fd = true)]
        fn f64_sub012(a: OrdF64, b: OrdF64) -> impl Iterator<Item = (OrdF64,)> { once((OrdF64(a.0 - b.0),)) }

        #[prim_func(name = "*", id = "f64_mul", index = [0, 1, 2], fd = true)]
        fn f64_mul012(a: OrdF64, b: OrdF64) -> impl Iterator<Item = (OrdF64,)> { once((OrdF64(a.0 * b.0),)) }

        #[prim_func(name = "/", id = "f64_div", index = [0, 1, 2], fd = true)]
        fn f64_div012(a: OrdF64, b: OrdF64) -> impl Iterator<Item = (OrdF64,)> { (b.0 != 0.0).then(|| (OrdF64(a.0 / b.0),)).into_iter() }

        #[prim_func(name = "to-i64", id = "f64_to_i64", index = [0, 1], fd = true)]
        fn f64_to_i6401(a: OrdF64) -> impl Iterator<Item = (i64,)> { once((a.0 as i64,)) }

        #[prim_func(name = "to-f64", id = "i64_to_f64", index = [0, 1], fd = true)]
        fn i64_to_f6401(a: i64) -> impl Iterator<Item = (OrdF64,)> { once((OrdF64(a as f64),)) }

        #[prim_func(name = "<", id = "f64_lt", index = [0, 1], fd = true)]
        fn f64_lt01(a: OrdF64, b: OrdF64) -> impl Iterator<Item = ()> { (a.0 < b.0).then_some(()).into_iter() }

        #[prim_func(name = ">", id = "f64_gt", index = [0, 1], fd = true)]
        fn f64_gt01(a: OrdF64, b: OrdF64) -> impl Iterator<Item = ()> { (a.0 > b.0).then_some(()).into_iter() }

        #[prim_func(name = "<=", id = "f64_lte", index = [0, 1], fd = true)]
        fn f64_lte01(a: OrdF64, b: OrdF64) -> impl Iterator<Item = ()> { (a.0 <= b.0).then_some(()).into_iter() }

        #[prim_func(name = ">=", id = "f64_gte", index = [0, 1], fd = true)]
        fn f64_gte01(a: OrdF64, b: OrdF64) -> impl Iterator<Item = ()> { (a.0 >= b.0).then_some(()).into_iter() }

        #[prim_func(name = "min", id = "f64_min", index = [0, 1, 2], fd = true)]
        fn f64_min012(a: OrdF64, b: OrdF64) -> impl Iterator<Item = (OrdF64,)> { once((OrdF64(a.0.min(b.0)),)) }

        #[prim_func(name = "max", id = "f64_max", index = [0, 1, 2], fd = true)]
        fn f64_max012(a: OrdF64, b: OrdF64) -> impl Iterator<Item = (OrdF64,)> { once((OrdF64(a.0.max(b.0)),)) }

        #[prim_func(name = "neg", id = "f64_neg", index = [0, 1], fd = true)]
        fn f64_neg01(a: OrdF64) -> impl Iterator<Item = (OrdF64,)> { once((OrdF64(-a.0),)) }

        #[prim_func(name = "abs", id = "f64_abs", index = [0, 1], fd = true)]
        fn f64_abs01(a: OrdF64) -> impl Iterator<Item = (OrdF64,)> { once((OrdF64(a.0.abs()),)) }

        #[prim_func(name = "bool-=", id = "f64_bool_eq", index = [0, 1, 2], fd = true)]
        fn f64_bool_eq012(a: OrdF64, b: OrdF64) -> impl Iterator<Item = (bool,)> { once((a == b,)) }

        #[prim_func(name = "abs", id = "i64_abs", index = [0, 1], fd = true)]
        fn i64_abs01(a: i64) -> impl Iterator<Item = (i64,)> { a.checked_abs().map(|x| (x,)).into_iter() }

        #[prim_func(name = "neg", id = "i64_neg", index = [0, 1], fd = true)]
        fn i64_neg01(a: i64) -> impl Iterator<Item = (i64,)> { a.checked_neg().map(|x| (x,)).into_iter() }

        // --- u32 primitives ---
        #[prim_func(name = "+", id = "u32_add", index = [0, 1, 2], fd = true)]
        fn u32_add012(a: u32, b: u32) -> impl Iterator<Item = (u32,)> { a.checked_add(b).map(|x| (x,)).into_iter() }

        #[prim_func(name = "-", id = "u32_sub", index = [0, 1, 2], fd = true)]
        fn u32_sub012(a: u32, b: u32) -> impl Iterator<Item = (u32,)> { a.checked_sub(b).map(|x| (x,)).into_iter() }

        #[prim_func(name = "*", id = "u32_mul", index = [0, 1, 2], fd = true)]
        fn u32_mul012(a: u32, b: u32) -> impl Iterator<Item = (u32,)> { a.checked_mul(b).map(|x| (x,)).into_iter() }

        #[prim_func(name = "min", id = "u32_min", index = [0, 1, 2], fd = true)]
        fn u32_min012(a: u32, b: u32) -> impl Iterator<Item = (u32,)> { std::iter::once((a.min(b),)) }

        #[prim_func(name = "max", id = "u32_max", index = [0, 1, 2], fd = true)]
        fn u32_max012(a: u32, b: u32) -> impl Iterator<Item = (u32,)> { std::iter::once((a.max(b),)) }

        #[prim_func(name = "<", id = "u32_lt", index = [0, 1], fd = true)]
        fn u32_lt01(a: u32, b: u32) -> impl Iterator<Item = ()> { (a < b).then_some(()).into_iter() }

        #[prim_func(name = ">", id = "u32_gt", index = [0, 1], fd = true)]
        fn u32_gt01(a: u32, b: u32) -> impl Iterator<Item = ()> { (a > b).then_some(()).into_iter() }

        #[prim_func(name = "<=", id = "u32_lte", index = [0, 1], fd = true)]
        fn u32_lte01(a: u32, b: u32) -> impl Iterator<Item = ()> { (a <= b).then_some(()).into_iter() }

        #[prim_func(name = ">=", id = "u32_gte", index = [0, 1], fd = true)]
        fn u32_gte01(a: u32, b: u32) -> impl Iterator<Item = ()> { (a >= b).then_some(()).into_iter() }

        #[prim_func(name = "to-u32", id = "i64_to_u32", index = [0, 1], fd = true)]
        fn i64_to_u3201(a: i64) -> impl Iterator<Item = (u32,)> { u32::try_from(a).ok().map(|x| (x,)).into_iter() }

        #[prim_func(name = "to-i64", id = "u32_to_i64", index = [0, 1], fd = true)]
        fn u32_to_i6401(a: u32) -> impl Iterator<Item = (i64,)> { std::iter::once((i64::from(a),)) }

    }
}

#[cfg(test)]
mod tests {
    use super::parse_prim_funcs;
    use crate::ids::TypeId;
    #[test]
    fn test_mvp() {
        use expect_test::expect;
        use quote::quote;
        let prim_funcs = quote! {

            #[prim_func(name = "testpermute", id = "testpermute", index = [0, 1, 2, 3], fd = false)]
            fn testpermute0(a: T0, b: T1, c: T2, d: T3) -> impl Iterator<Item = ()> { }

            #[prim_func(name = "testpermute", id = "testpermute", index = [3, 2, 0, 1], fd = false)]
            fn testpermute1(a: T3, b: T2, c: T0, d: T1) -> impl Iterator<Item = ()> { }

            #[prim_func(name = "testpermute", id = "testpermute", index = [2, 3, 0, 1], fd = false)]
            fn testpermute2(a: T2, b: T3, c: T0, d: T1) -> impl Iterator<Item = ()> { }

            #[prim_func(name = "max", id = "i64_max", index = [0, 1, 2], fd = true)]
            fn i64_max012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { once(a.max(&b)) }

            #[prim_func(name = "min", id = "i64_min", index = [0, 1, 2], fd = true)]
            fn i64_min012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { once(a.min(&b)) }

            #[prim_func(name = "+", id = "i64_add", index = [0, 1, 2], fd = true)]
            fn i64_add012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { a.checked_add(b).into_iter() }

            #[prim_func(name = "-", id = "i64_sub", index = [0, 1, 2], fd = true)]
            fn i64_sub012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { a.checked_sub(b).into_iter() }

            #[prim_func(name = "/", id = "i64_div", index = [0, 1, 2], fd = true)]
            fn i64_div012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { a.checked_div(b).into_iter() }

            #[prim_func(name = "%", id = "i64_rem", index = [0, 1, 2], fd = true)]
            fn i64_rem012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { a.checked_rem(b).into_iter() }

            #[prim_func(name = "*", id = "i64_mul", index = [0, 1, 2], fd = true)]
            fn i64_mul012(a: i64, b: i64) -> impl Iterator<Item = (i64,)> { a.checked_mul(b).into_iter() }

            #[prim_func(name = ">", id = "i64_gt", index = [0, 1], fd = false)]
            fn i64_gt01(a: i64, b: i64) -> impl Iterator<Item = ()> { (a > b).then_some(()).into_iter() }

            #[prim_func(name = "<", id = "i64_lt", index = [0, 1], fd = false)]
            fn i64_lt01(a: i64, b: i64) -> impl Iterator<Item = ()> { (a < b).then_some(()).into_iter() }

            #[prim_func(name = ">=", id = "i64_gte", index = [0, 1], fd = false)]
            fn i64_gt01(a: i64, b: i64) -> impl Iterator<Item = ()> { (a >= b).then_some(()).into_iter() }

            #[prim_func(name = "<=", id = "i64_lte", index = [0, 1], fd = false)]
            fn i64_lt01(a: i64, b: i64) -> impl Iterator<Item = ()> { (a <= b).then_some(()).into_iter() }

            #[prim_func(name = "!=", id = "i64_ne", index = [0, 1], fd = false)]
            fn i64_ne01(a: i64, b: i64) -> impl Iterator<Item = ()> { (a != b).then_some(()).into_iter() }

            // mostly to demo multiple indexes:
            #[prim_func(name = "==", id = "i64_eq", index = [0, 1], fd = false)]
            fn i64_eq01(a: i64, b: i64) -> impl Iterator<Item = ()> { (a == b).then_some(()).into_iter() }

            #[prim_func(name = "==", id = "i64_eq", index = [0, 1], fd = true)]
            fn i64_eq01(a: i64) -> impl Iterator<Item = (i64,)> { once((a,)) }

            #[prim_func(name = "==", id = "i64_eq", index = [1, 0], fd = true)]
            fn i64_eq10(b: i64) -> impl Iterator<Item = (i64,)> { once((b,)) }



        };

        let parsed = parse_prim_funcs(prim_funcs, |x| {
            // just to get different types for different strings
            use std::hash::{DefaultHasher, Hash as _, Hasher as _};
            let mut hasher = DefaultHasher::new();
            x.hash(&mut hasher);
            Ok(TypeId(hasher.finish() as usize))
        })
        .unwrap();

        expect![[r#"
            [
                PrimFunc {
                    name: "+",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                        c2: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {
                                c2,
                            },
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                                c2: c2,
                            },
                            fd: true,
                            ident: "i64_add012",
                        },
                    },
                },
                PrimFunc {
                    name: "/",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                        c2: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {
                                c2,
                            },
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                                c2: c2,
                            },
                            fd: true,
                            ident: "i64_div012",
                        },
                    },
                },
                PrimFunc {
                    name: "==",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {},
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                            },
                            fd: false,
                            ident: "i64_eq01",
                        },
                        n1: PrimIndex {
                            out: {
                                c1,
                            },
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                            },
                            fd: true,
                            ident: "i64_eq01",
                        },
                        n2: PrimIndex {
                            out: {
                                c0,
                            },
                            index_to_main: {
                                c0: c1,
                                c1: c0,
                            },
                            fd: true,
                            ident: "i64_eq10",
                        },
                    },
                },
                PrimFunc {
                    name: ">",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {},
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                            },
                            fd: false,
                            ident: "i64_gt01",
                        },
                    },
                },
                PrimFunc {
                    name: ">=",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {},
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                            },
                            fd: false,
                            ident: "i64_gt01",
                        },
                    },
                },
                PrimFunc {
                    name: "<",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {},
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                            },
                            fd: false,
                            ident: "i64_lt01",
                        },
                    },
                },
                PrimFunc {
                    name: "<=",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {},
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                            },
                            fd: false,
                            ident: "i64_lt01",
                        },
                    },
                },
                PrimFunc {
                    name: "max",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                        c2: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {
                                c2,
                            },
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                                c2: c2,
                            },
                            fd: true,
                            ident: "i64_max012",
                        },
                    },
                },
                PrimFunc {
                    name: "min",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                        c2: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {
                                c2,
                            },
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                                c2: c2,
                            },
                            fd: true,
                            ident: "i64_min012",
                        },
                    },
                },
                PrimFunc {
                    name: "*",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                        c2: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {
                                c2,
                            },
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                                c2: c2,
                            },
                            fd: true,
                            ident: "i64_mul012",
                        },
                    },
                },
                PrimFunc {
                    name: "!=",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {},
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                            },
                            fd: false,
                            ident: "i64_ne01",
                        },
                    },
                },
                PrimFunc {
                    name: "%",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                        c2: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {
                                c2,
                            },
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                                c2: c2,
                            },
                            fd: true,
                            ident: "i64_rem012",
                        },
                    },
                },
                PrimFunc {
                    name: "-",
                    columns: {
                        c0: t13418197873283780248,
                        c1: t13418197873283780248,
                        c2: t13418197873283780248,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {
                                c2,
                            },
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                                c2: c2,
                            },
                            fd: true,
                            ident: "i64_sub012",
                        },
                    },
                },
                PrimFunc {
                    name: "testpermute",
                    columns: {
                        c0: t11409672443047321071,
                        c1: t790789792961050318,
                        c2: t18371784268052844544,
                        c3: t15554961186418532602,
                    },
                    indexes: {
                        n0: PrimIndex {
                            out: {},
                            index_to_main: {
                                c0: c0,
                                c1: c1,
                                c2: c2,
                                c3: c3,
                            },
                            fd: false,
                            ident: "testpermute0",
                        },
                        n1: PrimIndex {
                            out: {},
                            index_to_main: {
                                c0: c3,
                                c1: c2,
                                c2: c0,
                                c3: c1,
                            },
                            fd: false,
                            ident: "testpermute1",
                        },
                        n2: PrimIndex {
                            out: {},
                            index_to_main: {
                                c0: c2,
                                c1: c3,
                                c2: c0,
                                c3: c1,
                            },
                            fd: false,
                            ident: "testpermute2",
                        },
                    },
                },
            ]
        "#]]
        .assert_debug_eq(&parsed);
    }
}
