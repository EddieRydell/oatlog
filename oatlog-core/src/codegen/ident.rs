use crate::{
    ids::ColumnId,
    lir::{IndexInfo, RelationData, Theory, TypeData, TypeKind, VariableData},
};
use heck::{ToPascalCase as _, ToShoutySnakeCase as _, ToSnakeCase as _};
use itertools::Itertools as _;
use proc_macro2::{Ident, TokenStream};
use quote::{format_ident, quote};
use std::collections::BTreeSet;

pub(crate) enum Q {
    Entry,
    IterAll,
    IterOld,
}

pub(crate) fn extern_const(rel: &RelationData) -> Ident {
    format_ident!(
        "EXTERN_CONST_{}",
        rel.name.trim_start_matches('$').to_shouty_snake_case()
    )
}
pub(crate) fn global_accessor(name: &str) -> Ident {
    format_ident!("global_{}", name.trim_start_matches('$').to_snake_case())
}
pub(crate) fn schedule_run(name: &str) -> Ident {
    format_ident!("run_{}", name.to_snake_case())
}
pub(crate) fn sort_enode_ty(ty: &TypeData) -> Ident {
    format_ident!("{}Enode", ty.name.to_pascal_case())
}
pub(crate) fn sort_for_each_enode(ty: &TypeData) -> Ident {
    format_ident!("for_each_{}_enode", ty.name.to_snake_case())
}
pub(crate) fn sort_enode_count(ty: &TypeData) -> Ident {
    format_ident!("{}_enode_count", ty.name.to_snake_case())
}

/// `a`
pub(crate) fn var_var(var: &VariableData) -> Ident {
    format_ident!("{}", var.name.to_snake_case())
}
/// `Math`, `runtime::Applied<Expr>`, `std::primitive::i64`
pub(crate) fn type_ty(ty: &TypeData) -> TokenStream {
    match ty.kind {
        TypeKind::Symbolic => {
            let x = format_ident!("{}", ty.name.to_pascal_case());
            quote! { #x }
        }
        TypeKind::Slotted => {
            let x = format_ident!("{}", ty.name.to_pascal_case());
            quote! { runtime::Applied<#x> }
        }
        TypeKind::Primitive { type_path, .. } => type_path.parse().unwrap(),
    }
}
/// Underlying `u32` e-class wrapper type (`Math`, `Expr`) for both Symbolic and Slotted sorts.
pub(crate) fn type_raw_ty(ty: &TypeData) -> TokenStream {
    match ty.kind {
        TypeKind::Symbolic | TypeKind::Slotted => {
            let x = format_ident!("{}", ty.name.to_pascal_case());
            quote! { #x }
        }
        TypeKind::Primitive { type_path, .. } => type_path.parse().unwrap(),
    }
}
pub(crate) fn type_global(ty: &TypeData) -> Ident {
    format_ident!("global_{}", ty.name.to_snake_case())
}
/// `math_`
pub(crate) fn type_uf(ty: &TypeData) -> Ident {
    format_ident!("{}_", ty.name.to_snake_case())
}
/// `union_math_rule`
pub(crate) fn type_union_rule(ty: &TypeData) -> Ident {
    format_ident!("union_{}_rule", ty.name.to_snake_case())
}
/// `union_math_explicit`
pub(crate) fn type_union_explicit(ty: &TypeData) -> Ident {
    format_ident!("union_{}_explicit", ty.name.to_snake_case())
}
/// `math_num_uprooted_at_latest_retain`
pub(crate) fn type_num_uprooted_at_latest_retain(ty: &TypeData) -> Ident {
    format_ident!("{}_num_uprooted_at_latest_retain", ty.name.to_snake_case())
}
/// `MathRelation`, `AddRelation`
pub(crate) fn rel_ty(rel: &RelationData) -> Ident {
    format_ident!("{}Relation", rel.name.to_pascal_case())
}
/// `Add`, `Const`
pub(crate) fn rel_enode_ty(rel: &RelationData) -> Ident {
    format_ident!("{}", rel.name.to_pascal_case())
}
/// `add_`
pub(crate) fn rel_var(rel: &RelationData) -> Ident {
    format_ident!("{}_", rel.name.to_snake_case())
}
/// `add`, `mul`
pub(crate) fn rel_get(rel: &RelationData) -> Ident {
    format_ident!("{}", rel.name.to_snake_case())
}
pub(crate) fn cgu_shard(theory: &Theory, idx: usize) -> Ident {
    if let Some(name) = theory.name {
        format_ident!("__oatlog_{}_cgu_{idx}", name.to_snake_case())
    } else {
        format_ident!("__oatlog_cgu_{idx}")
    }
}
/// `SemilatticeTheory`
pub(crate) fn theory_ty(theory: &Theory) -> Ident {
    if let Some(name) = theory.name {
        format_ident!("{}Theory", name.to_pascal_case())
    } else {
        format_ident!("Theory")
    }
}
/// `SemilatticeDelta`
pub(crate) fn theory_delta_ty(theory: &Theory) -> Ident {
    if let Some(name) = theory.name {
        format_ident!("{}Delta", name.to_pascal_case())
    } else {
        format_ident!("Delta")
    }
}
/// `fd_index_0_1`/`nofd_index_0_1`
pub(crate) fn index_field(index: &IndexInfo) -> Ident {
    let fmt = |key_columns: &BTreeSet<ColumnId>| {
        key_columns
            .iter()
            .map(|ColumnId(x)| format!("{x}"))
            .join("_")
    };
    match index {
        IndexInfo::Fd {
            key_columns,
            value_columns: _,
            generate_check_value_subsets: _,
        } => format_ident!("fd_index_{}", fmt(key_columns)),
        IndexInfo::NonFd {
            key_columns,
            value_columns: _,
        } => format_ident!("nofd_index_{}", fmt(key_columns)),
    }
}
/// `check_0_1`
pub(crate) fn index_check(key_columns: &BTreeSet<ColumnId>) -> Ident {
    format_ident!(
        "check_{}",
        key_columns
            .iter()
            .map(|ColumnId(x)| format!("{x}"))
            .join("_")
    )
}
/// `check_old_0_1`
pub(crate) fn index_check_old(key_columns: &BTreeSet<ColumnId>) -> Ident {
    format_ident!(
        "check_old_{}",
        key_columns
            .iter()
            .map(|ColumnId(x)| format!("{x}"))
            .join("_")
    )
}
/// `deferred_nofd_0_1`
pub(crate) fn deferred_flag_index(index: &IndexInfo) -> Ident {
    let IndexInfo::NonFd { key_columns, .. } = index else {
        panic!("expected NonFd index for deferred flag");
    };
    format_ident!(
        "deferred_nofd_{}",
        key_columns
            .iter()
            .map(|ColumnId(x)| format!("{x}"))
            .join("_")
    )
}
/// `deferred_update_nofd_0_1`
pub(crate) fn deferred_update_index(index: &IndexInfo) -> Ident {
    let IndexInfo::NonFd { key_columns, .. } = index else {
        panic!("expected NonFd index for deferred update");
    };
    format_ident!(
        "deferred_update_nofd_{}",
        key_columns
            .iter()
            .map(|ColumnId(x)| format!("{x}"))
            .join("_")
    )
}
/// `iter_all_0_1_to_2`/`iter_old_0_1_to_2`/`entry_0_1_to_2`
pub(crate) fn index(i: Q, index: &IndexInfo) -> Ident {
    let prefix = match i {
        Q::Entry => "entry",
        Q::IterAll => "iter_all",
        Q::IterOld => "iter_old",
    };
    let (key_columns, value_columns) = match index {
        IndexInfo::Fd {
            key_columns,
            value_columns,
            ..
        } => (key_columns, value_columns.iter().map(|(&k, _)| k).collect()),
        IndexInfo::NonFd {
            key_columns,
            value_columns,
        } => (key_columns, value_columns.clone()),
    };
    format_ident!(
        "{prefix}_{}_to_{}",
        key_columns
            .iter()
            .map(|ColumnId(c)| format!("{c}"))
            .join("_"),
        value_columns
            .iter()
            .map(|ColumnId(c)| format!("{c}"))
            .join("_")
    )
}
/// `x2`
pub(crate) fn column(c: ColumnId) -> Ident {
    format_ident!("x{}", c.0)
}
/// `y2`
pub(crate) fn column_alt(c: ColumnId) -> Ident {
    format_ident!("y{}", c.0)
}
/// `add_`
pub(crate) fn delta_row(rel: &RelationData) -> Ident {
    let x = rel.name.to_snake_case();
    format_ident!("{x}_")
}
/// `insert_add`
pub(crate) fn delta_insert_row(rel: &RelationData) -> Ident {
    let x = rel.name.to_snake_case();
    format_ident!("insert_{x}")
}
/// `subsume_add_`
pub(crate) fn delta_subsume_field(rel: &RelationData) -> Ident {
    let x = rel.name.to_snake_case();
    format_ident!("subsume_{x}_")
}
/// `subsume_add`
pub(crate) fn delta_subsume_row(rel: &RelationData) -> Ident {
    let x = rel.name.to_snake_case();
    format_ident!("subsume_{x}")
}
/// `delete_add_`
pub(crate) fn delta_delete_field(rel: &RelationData) -> Ident {
    let x = rel.name.to_snake_case();
    format_ident!("delete_{x}_")
}
/// `delete_add`
pub(crate) fn delta_delete_row(rel: &RelationData) -> Ident {
    let x = rel.name.to_snake_case();
    format_ident!("delete_{x}")
}
/// `check_0`
pub(crate) fn check_fn(id: usize) -> Ident {
    format_ident!("check_{id}")
}
/// `last_run_simplify`
pub(crate) fn ruleset_last_run(name: &str) -> Ident {
    format_ident!("last_run_{}", name.to_snake_case())
}
/// `step_simplify`
pub(crate) fn ruleset_step(name: &str) -> Ident {
    format_ident!("step_{}", name.to_snake_case())
}
/// `sync_simplify`
pub(crate) fn ruleset_sync(name: &str) -> Ident {
    format_ident!("sync_{}", name.to_snake_case())
}
/// `step_simplify_with_stats`
pub(crate) fn ruleset_step_stats(name: &str) -> Ident {
    format_ident!("step_{}_with_stats", name.to_snake_case())
}
/// `run_simplify_with_budget`
pub(crate) fn ruleset_run_budget(name: &str) -> Ident {
    format_ident!("run_{}_with_budget", name.to_snake_case())
}
/// `apply_simplify`
pub(crate) fn ruleset_apply(name: &str) -> Ident {
    format_ident!("apply_{}", name.to_snake_case())
}
/// `apply_simplify_budgeted`
pub(crate) fn ruleset_apply_budgeted(name: &str) -> Ident {
    format_ident!("apply_{}_budgeted", name.to_snake_case())
}
/// `make_add`
pub(crate) fn rel_make(rel: &RelationData) -> Ident {
    format_ident!("make_{}", rel.name.to_snake_case())
}
/// `get_add`
pub(crate) fn rel_get_api(rel: &RelationData) -> Ident {
    format_ident!("get_{}", rel.name.to_snake_case())
}
/// `set_bounds`
pub(crate) fn rel_set_api(rel: &RelationData) -> Ident {
    format_ident!("set_{}", rel.name.to_snake_case())
}
/// `iter_add`
pub(crate) fn rel_iter_api(rel: &RelationData) -> Ident {
    format_ident!("iter_{}", rel.name.to_snake_case())
}
