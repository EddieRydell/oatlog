use crate::{
    frontend::primitive::PrimReturnKind,
    ids::{ColumnId, GlobalId, TypeId},
    lir::{
        GlobalCompute, IndexInfo, Initial, Literal, RelationData, RelationKind, Theory, TypeKind,
    },
    typed_vec::TVec,
};
use itertools::Itertools as _;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};

use std::collections::{BTreeMap, BTreeSet};

mod query;
mod slotted_relation;
mod table_relation;

macro_rules! impl_unzip_iter {
    () => { pub(crate) trait MultiUnzipVec<FromI>: Iterator { fn collect_vecs(self) -> FromI; } };
    ($T:ident $(, $TS:ident)*) => (
        impl_unzip_iter!($($TS),*);
        impl<IT: Iterator<Item = ($T, $($TS,)*)>, $T, $($TS),* > MultiUnzipVec<(Vec<$T>, $(Vec<$TS>,)*)> for IT {
            fn collect_vecs(self) -> (Vec<$T>, $(Vec<$TS>,)*) {
                self.collect()
            }
        }
    );
}
impl_unzip_iter!(A, B, C, D, E, F, G, H, I, J, K, L);

// TODO: emit identifiers with correct spans.

pub(crate) fn serde_derive() -> TokenStream {
    if cfg!(feature = "serde") {
        quote! {
            #[derive(runtime::serde::Serialize, runtime::serde::Deserialize)]
            #[serde(crate = "oatlog::runtime::serde")]
        }
    } else {
        quote! {}
    }
}

pub(crate) fn serde_skip() -> TokenStream {
    if cfg!(feature = "serde") {
        quote! { #[serde(skip)] }
    } else {
        quote! {}
    }
}

pub(crate) fn serde_map_attr() -> TokenStream {
    if cfg!(feature = "serde") {
        quote! { #[serde(with = "oatlog::runtime::serde_map")] }
    } else {
        quote! {}
    }
}

const MAX_BRANCH_TRIE_SIZE: usize = 48;
const NUM_CGU_SHARDS: usize = 16;

fn replace_self_ident(ts: TokenStream, replacement: &syn::Ident) -> TokenStream {
    use proc_macro2::{Group, TokenTree};
    ts.into_iter()
        .map(|tt| match tt {
            TokenTree::Ident(id) if id == "self" => {
                let mut rep = replacement.clone();
                rep.set_span(id.span());
                TokenTree::Ident(rep)
            }
            TokenTree::Group(g) => {
                let mut new_g =
                    Group::new(g.delimiter(), replace_self_ident(g.stream(), replacement));
                new_g.set_span(g.span());
                TokenTree::Group(new_g)
            }
            other => other,
        })
        .collect()
}

fn trie_size(trie: &crate::lir::RuleTrie) -> usize {
    1 + trie.actions.len() + trie.then.iter().map(trie_size).sum::<usize>()
}

fn split_large_tries(tries: &[crate::lir::RuleTrie], max_size: usize) -> Vec<crate::lir::RuleTrie> {
    let mut out = Vec::new();
    for trie in tries {
        split_trie_rec(trie, max_size, &mut out);
    }
    out
}

fn split_trie_rec(
    trie: &crate::lir::RuleTrie,
    max_size: usize,
    out: &mut Vec<crate::lir::RuleTrie>,
) {
    // Never duplicate a `Forall` node because `take_new()` drains on first pass.
    if matches!(trie.premise, crate::lir::Premise::Forall { .. })
        || !trie.actions.is_empty()
        || trie.then.is_empty()
        || trie_size(trie) <= max_size
    {
        out.push(trie.clone());
        return;
    }

    if trie.then.len() == 1 {
        let mut child_parts = Vec::new();
        split_trie_rec(
            &trie.then[0],
            max_size.saturating_sub(1).max(1),
            &mut child_parts,
        );
        for part in child_parts {
            out.push(crate::lir::RuleTrie {
                premise: trie.premise.clone(),
                meta: trie.meta,
                actions: Vec::new(),
                then: vec![part],
            });
        }
        return;
    }

    let mut chunk: Vec<crate::lir::RuleTrie> = Vec::new();
    let mut chunk_size = 1usize;
    let flush = |chunk: &mut Vec<crate::lir::RuleTrie>, out: &mut Vec<crate::lir::RuleTrie>| {
        if chunk.is_empty() {
            return;
        }
        if chunk.len() == 1 && trie_size(&chunk[0]) > max_size {
            let mut sub_parts = Vec::new();
            split_trie_rec(&chunk[0], max_size.saturating_sub(1).max(1), &mut sub_parts);
            for part in sub_parts {
                out.push(crate::lir::RuleTrie {
                    premise: trie.premise.clone(),
                    meta: trie.meta,
                    actions: Vec::new(),
                    then: vec![part],
                });
            }
            chunk.clear();
        } else {
            out.push(crate::lir::RuleTrie {
                premise: trie.premise.clone(),
                meta: trie.meta,
                actions: Vec::new(),
                then: std::mem::take(chunk),
            });
        }
    };

    for child in &trie.then {
        let cs = trie_size(child);
        if cs > max_size {
            flush(&mut chunk, out);
            chunk_size = 1;
            let mut sub_parts = Vec::new();
            split_trie_rec(child, max_size.saturating_sub(1).max(1), &mut sub_parts);
            for part in sub_parts {
                out.push(crate::lir::RuleTrie {
                    premise: trie.premise.clone(),
                    meta: trie.meta,
                    actions: Vec::new(),
                    then: vec![part],
                });
            }
            continue;
        }
        if !chunk.is_empty() && chunk_size + cs > max_size {
            flush(&mut chunk, out);
            chunk_size = 1;
        }
        chunk.push(child.clone());
        chunk_size += cs;
    }
    flush(&mut chunk, out);
}

fn build_best_direct_map(
    theory: &Theory,
) -> BTreeMap<crate::ids::RelationId, query::BestRelDirectInfo> {
    use heck::ToSnakeCase as _;
    let mut map = BTreeMap::new();
    for spec in &theory.best_enodes {
        let sort_ty_data = &theory.types[spec.sort];
        let sort_snake = sort_ty_data.name.to_snake_case();
        let best_field = format_ident!("best_{sort_snake}");
        let sort_enode_ty = ident::sort_enode_ty(sort_ty_data);
        let sort_uf = ident::type_uf(sort_ty_data);
        let sort_is_slotted = sort_ty_data.is_slotted();
        for &(ctor_id, best_id) in &spec.best_rels {
            let ctor_rel = theory.relations[ctor_id].as_ref().unwrap();
            let best_rel = theory.relations[best_id].as_ref().unwrap();
            let log_field = format_ident!("best_log_{}", best_rel.name.to_snake_case());
            let RelationKind::Table {
                index_to_info,
                commutative,
                ..
            } = &ctor_rel.kind
            else {
                continue;
            };
            let RelationKind::Table {
                is_analysis_source,
                is_aggregate_source,
                ..
            } = &best_rel.kind
            else {
                continue;
            };
            let Some((key_cols, out_col)) = index_to_info.iter().find_map(|info| match info {
                IndexInfo::Fd {
                    key_columns,
                    value_columns,
                    ..
                } if value_columns.len() == 1 => Some((
                    key_columns.iter().copied().collect_vec(),
                    *value_columns.keys().next().unwrap(),
                )),
                _ => None,
            }) else {
                continue;
            };
            let prim_key_cols: BTreeSet<ColumnId> = key_cols
                .iter()
                .copied()
                .filter(|&c| {
                    let ty = &theory.types[ctor_rel.columns[c]];
                    !ty.is_slotted() && ty.name != "Slot"
                })
                .collect();
            map.insert(
                best_id,
                query::BestRelDirectInfo {
                    best_field: best_field.clone(),
                    log_field,
                    sort_enode_ty: sort_enode_ty.clone(),
                    ctor_variant: ident::rel_enode_ty(ctor_rel),
                    out_col,
                    key_cols,
                    prim_key_cols,
                    sort_is_slotted,
                    sort_uf: sort_uf.clone(),
                    commutative: *commutative,
                    materialized: *is_analysis_source || *is_aggregate_source,
                },
            );
        }
    }

    fn scan_tries(
        tries: &[crate::lir::RuleTrie],
        bound_vars: &mut BTreeSet<crate::ids::VariableId>,
        map: &mut BTreeMap<crate::ids::RelationId, query::BestRelDirectInfo>,
    ) {
        use crate::lir::{Premise, PremiseKind};
        for trie in tries {
            let mut added = Vec::new();
            match &trie.premise {
                Premise::Relation {
                    relation,
                    args,
                    kind: PremiseKind::Join { .. } | PremiseKind::SemiJoin { .. },
                } => {
                    if let Some(binfo) = map.get_mut(relation) {
                        let bound_cols: BTreeSet<ColumnId> = args
                            .iter_enumerate()
                            .filter(|(_, v)| bound_vars.contains(*v))
                            .map(|(c, _)| c)
                            .collect();
                        if !binfo.can_direct(&bound_cols) {
                            binfo.materialized = true;
                        }
                    }
                    for &v in args.iter() {
                        if bound_vars.insert(v) {
                            added.push(v);
                        }
                    }
                }
                Premise::Relation { args, .. } => {
                    for &v in args.iter() {
                        if bound_vars.insert(v) {
                            added.push(v);
                        }
                    }
                }
                Premise::Forall { variable, .. } => {
                    if bound_vars.insert(*variable) {
                        added.push(*variable);
                    }
                }
                Premise::IfEq(..) => {}
            }
            scan_tries(&trie.then, bound_vars, map);
            for v in added {
                bound_vars.remove(&v);
            }
        }
    }

    if !map.is_empty() {
        let mut bound = BTreeSet::new();
        scan_tries(&theory.rule_tries, &mut bound, &mut map);
        for plan in &theory.named_rulesets {
            bound.clear();
            scan_tries(&plan.rule_tries, &mut bound, &mut map);
        }
        for plan in &theory.check_plans {
            bound.clear();
            scan_tries(&plan.rule_tries, &mut bound, &mut map);
        }
    }

    map
}

fn collect_non_fd_indexes(
    tries: &[crate::lir::RuleTrie],
    relations: &crate::typed_vec::TVec<crate::ids::RelationId, Option<RelationData>>,
    best_direct: &BTreeMap<crate::ids::RelationId, query::BestRelDirectInfo>,
    bound_vars: &mut BTreeSet<crate::ids::VariableId>,
    out: &mut BTreeSet<(crate::ids::RelationId, crate::ids::IndexId)>,
) {
    use crate::lir::{IndexInfo, Premise, PremiseKind};
    for trie in tries {
        let mut added = Vec::new();
        match &trie.premise {
            Premise::Relation {
                relation,
                args,
                kind: PremiseKind::Join { index, .. } | PremiseKind::SemiJoin { index, .. },
            } => {
                let handled_direct = best_direct.get(relation).is_some_and(|binfo| {
                    let bound_cols: BTreeSet<ColumnId> = args
                        .iter_enumerate()
                        .filter(|(_, v)| bound_vars.contains(*v))
                        .map(|(c, _)| c)
                        .collect();
                    binfo.can_direct(&bound_cols)
                });
                if !handled_direct
                    && let Some(rel) = relations[*relation].as_ref()
                    && let RelationKind::Table { index_to_info, .. } = &rel.kind
                    && let IndexInfo::NonFd { value_columns, .. } = &index_to_info[*index]
                    && !value_columns.is_empty()
                {
                    out.insert((*relation, *index));
                }
                for &v in args.iter() {
                    if bound_vars.insert(v) {
                        added.push(v);
                    }
                }
            }
            Premise::Relation { args, .. } => {
                for &v in args.iter() {
                    if bound_vars.insert(v) {
                        added.push(v);
                    }
                }
            }
            Premise::Forall { variable, .. } => {
                if bound_vars.insert(*variable) {
                    added.push(*variable);
                }
            }
            Premise::IfEq(..) => {}
        }
        collect_non_fd_indexes(&trie.then, relations, best_direct, bound_vars, out);
        for v in added {
            bound_vars.remove(&v);
        }
    }
}

fn deferred_index_calls(
    tries: &[crate::lir::RuleTrie],
    relations: &crate::typed_vec::TVec<crate::ids::RelationId, Option<RelationData>>,
    best_direct: &BTreeMap<crate::ids::RelationId, query::BestRelDirectInfo>,
) -> Vec<TokenStream> {
    let mut needed_indexes = BTreeSet::new();
    let mut bound_vars = BTreeSet::new();
    collect_non_fd_indexes(
        tries,
        relations,
        best_direct,
        &mut bound_vars,
        &mut needed_indexes,
    );
    needed_indexes
        .into_iter()
        .filter_map(|(rel_id, idx_id)| {
            let rel = relations[rel_id].as_ref()?;
            let RelationKind::Table { index_to_info, .. } = &rel.kind else {
                return None;
            };
            let rel_var = ident::rel_var(rel);
            let update_fn = ident::deferred_update_index(&index_to_info[idx_id]);
            Some(quote! { self.#rel_var.#update_fn(); })
        })
        .collect()
}

#[derive(Default)]
struct TriggerSet {
    relations: BTreeSet<crate::ids::RelationId>,
    uf_types: BTreeSet<TypeId>,
}

fn collect_trie_triggers(
    trie: &crate::lir::RuleTrie,
    variables: &TVec<crate::ids::VariableId, crate::lir::VariableData>,
    out: &mut TriggerSet,
) -> bool {
    use crate::lir::{Premise, PremiseKind};
    match &trie.premise {
        Premise::Relation {
            relation,
            kind: PremiseKind::IterNew,
            ..
        } => {
            out.relations.insert(*relation);
            true
        }
        Premise::Forall {
            variable,
            new: true,
        } => {
            out.uf_types.insert(variables[*variable].type_);
            true
        }
        _ => {
            if !trie.actions.is_empty() {
                return false;
            }
            for child in &trie.then {
                if !collect_trie_triggers(child, variables, out) {
                    return false;
                }
            }
            true
        }
    }
}

fn trigger_condition(
    tries: &[crate::lir::RuleTrie],
    variables: &TVec<crate::ids::VariableId, crate::lir::VariableData>,
    theory: &Theory,
    global_idx: &TVec<GlobalId, usize>,
    best_direct: &BTreeMap<crate::ids::RelationId, query::BestRelDirectInfo>,
) -> Option<TokenStream> {
    let mut set = TriggerSet::default();
    for trie in tries {
        if !collect_trie_triggers(trie, variables, &mut set) {
            return None;
        }
    }
    let mut checks = Vec::new();
    for rel_id in set.relations {
        if let Some(binfo) = best_direct.get(&rel_id)
            && !binfo.materialized
        {
            let log_field = &binfo.log_field;
            checks.push(quote! { self.#log_field.last().is_some_and(|&(ts, _)| ts > since) });
            continue;
        }
        let Some(rel) = theory.relations[rel_id].as_ref() else {
            continue;
        };
        match &rel.kind {
            RelationKind::Table { .. } => {
                let rel_var = ident::rel_var(rel);
                checks.push(quote! { self.#rel_var.last_modified() > since });
            }
            RelationKind::Global { id } => {
                let ty = &theory.types[theory.global_variable_types[*id]];
                let g_field = ident::type_global(ty);
                let idx = global_idx[*id];
                checks.push(quote! { self.#g_field.last_modified(#idx) > since });
            }
            RelationKind::ExternConst { .. }
            | RelationKind::SubstBest { .. }
            | RelationKind::Primitive { .. } => {}
        }
    }
    for ty_id in set.uf_types {
        let uf = ident::type_uf(&theory.types[ty_id]);
        checks.push(quote! { self.uf.#uf.has_new() });
    }
    Some(quote! { false #(|| #checks)* })
}

fn codegen_analysis_propagate(
    theory: &Theory,
    confluent_analysis_rels: &BTreeSet<crate::ids::RelationId>,
) -> TokenStream {
    if theory.analyses.is_empty() {
        return quote! {};
    }
    let best_analysis_sorts: BTreeMap<crate::ids::RelationId, Vec<TypeId>> = {
        let mut m: BTreeMap<crate::ids::RelationId, Vec<TypeId>> = BTreeMap::new();
        for b in &theory.best_enodes {
            if let Some(ar) = b.analysis_rel {
                m.entry(ar).or_default().push(b.sort);
            }
        }
        m
    };
    let multi_analysis = theory.analyses.len() > 1;
    let mut blocks = TokenStream::new();
    let mut all_source_vars = Vec::new();
    let mut seen_sources = BTreeSet::new();

    for (a_idx, analysis) in theory.analyses.iter().enumerate() {
        let analysis_rel = theory.relations[analysis.analysis_rel]
            .as_ref()
            .expect("analysis relation must exist in LIR");
        let analysis_var = ident::rel_var(analysis_rel);
        let sort_type = &theory.types[analysis.sort];
        let sort_uf = ident::type_uf(sort_type);
        let record_tightened = confluent_analysis_rels.contains(&analysis.analysis_rel);
        let tightened_out_var = format_ident!("__confluent_tightened_{}", analysis.analysis_rel.0);
        let best_dirty_fields: Vec<syn::Ident> = best_analysis_sorts
            .get(&analysis.analysis_rel)
            .into_iter()
            .flatten()
            .map(|&s| {
                use heck::ToSnakeCase as _;
                format_ident!(
                    "best_analysis_dirty_{}",
                    theory.types[s].name.to_snake_case()
                )
            })
            .collect();

        let mut pending_inits = Vec::new();
        let mut pass1_hooks = Vec::new();
        let mut pass2_hooks = Vec::new();

        for (h_idx, hook) in analysis.hooks.iter().enumerate() {
            let ctor_rel = theory.relations[hook.ctor_rel]
                .as_ref()
                .expect("analysis hook ctor must exist in LIR");
            let ctor_var = ident::rel_var(ctor_rel);
            if seen_sources.insert(hook.ctor_rel) {
                all_source_vars.push(ctor_var.clone());
            }

            let RelationKind::Table { index_to_info, .. } = &ctor_rel.kind else {
                panic!("analysis hook ctor must be a table");
            };
            let (key_columns, out_col) = index_to_info
                .iter()
                .find_map(|info| match info {
                    IndexInfo::Fd {
                        key_columns,
                        value_columns,
                        ..
                    } if value_columns.len() == 1 => {
                        Some((key_columns, *value_columns.keys().next().unwrap()))
                    }
                    _ => None,
                })
                .expect("analysis hook ctor must have a single-output FD");

            let make_rel = theory.relations[hook.make_rel]
                .as_ref()
                .expect("analysis make primitive must exist in LIR");
            let RelationKind::Primitive {
                takes_uf,
                ctx_kind,
                return_kind,
                ..
            } = make_rel.kind
            else {
                panic!("analysis make_rel must be a primitive");
            };
            let make_fn = format_ident!("{}", make_rel.name);
            let uf_arg = takes_uf.then(|| quote!(&mut self.uf));

            let all_cols = ctor_rel
                .columns
                .enumerate()
                .map(ident::column)
                .collect_vec();
            let out_ident = ident::column(out_col);

            let sort_is_slotted = theory.types[analysis.sort].is_slotted();
            let sort_raw_ty = ident::type_raw_ty(&theory.types[analysis.sort]);
            let canon_cols: Vec<TokenStream> = ctor_rel
                .columns
                .iter_enumerate()
                .filter_map(|(c, ty_id)| {
                    let ty = &theory.types[ty_id];
                    let col_ident = ident::column(c);
                    match ty.kind {
                        TypeKind::Symbolic => {
                            let col_uf = ident::type_uf(ty);
                            Some(quote! { let #col_ident = self.uf.#col_uf.find(#col_ident); })
                        }
                        TypeKind::Slotted => {
                            let col_uf = ident::type_uf(ty);
                            Some(quote! { let #col_ident = self.uf.#col_uf.find_applied(&mut self.uf.slots, #col_ident); })
                        }
                        TypeKind::Primitive { .. } => None,
                    }
                })
                .collect();

            let mut pass1_fetch_metas = Vec::new();
            let mut pass2_fetch_metas = Vec::new();
            let mut make_inputs = Vec::new();
            let mut sort_key_exprs = Vec::new();

            for &c in key_columns {
                let col_ident = ident::column(c);
                if ctor_rel.columns[c] == analysis.sort {
                    let meta_ident = format_ident!("__meta_{}", c.0);
                    let raw_expr = if sort_is_slotted {
                        quote! { #col_ident.id }
                    } else {
                        quote! { #col_ident }
                    };
                    sort_key_exprs.push(raw_expr.clone());
                    pass1_fetch_metas.push(quote! {
                        let Some(#meta_ident) = self.#analysis_var.get_analysis(#raw_expr) else {
                            __deferred.push((#(#all_cols,)*));
                            continue;
                        };
                    });
                    pass2_fetch_metas.push(quote! {
                        let Some(#meta_ident) = self.#analysis_var.get_analysis(#raw_expr) else {
                            continue;
                        };
                    });
                    if hook.pass_child_ids {
                        make_inputs.push(quote!(#col_ident));
                    }
                    make_inputs.push(quote!(#meta_ident));
                } else {
                    make_inputs.push(quote!(#col_ident));
                }
            }
            let out_raw_expr = if sort_is_slotted {
                quote! { #out_ident.id }
            } else {
                quote! { #out_ident }
            };

            let call = query::prim_call_expr(&make_fn, uf_arg, ctx_kind, &make_inputs);

            let wrap_call = |apply_body: TokenStream| match return_kind {
                PrimReturnKind::DirectVal => quote! {
                    let __val = #call;
                    #apply_body
                },
                PrimReturnKind::OptionVal => quote! {
                    if let Some(__val) = #call {
                        #apply_body
                    }
                },
                PrimReturnKind::TupleVal => quote! {
                    let (__val,) = #call;
                    #apply_body
                },
                PrimReturnKind::Iter => quote! {
                    if let Some((__val,)) = #call.next() {
                        #apply_body
                    }
                },
                PrimReturnKind::BoolPred => {
                    panic!("predicate primitive cannot be used as analysis make function")
                }
            };

            let pass1_apply = wrap_call(quote! {
                let (__changed, __tightened) = self.#analysis_var.set_analysis(
                    #out_raw_expr,
                    __val,
                    &mut self.uf,
                    ctx,
                    self.latest_timestamp,
                );
                if __changed {
                    __pass1_progress = true;
                    #(self.#best_dirty_fields.push(#out_raw_expr);)*
                }
                if __tightened {
                    self.#analysis_var.tightened_keys.push(#out_raw_expr);
                }
            });

            let pending_var = format_ident!("__analysis_pending_{a_idx}_{h_idx}");
            if multi_analysis {
                pending_inits.push(quote! {
                    let mut #pending_var = self.#ctor_var.analysis_new.clone();
                });
            } else {
                pending_inits.push(quote! {
                    let mut #pending_var = std::mem::take(&mut self.#ctor_var.analysis_new);
                });
            }

            pass1_hooks.push(quote! {
                if !#pending_var.is_empty() {
                    let mut __deferred = Vec::new();
                    for (#(#all_cols,)*) in #pending_var.drain(..) {
                        #(#canon_cols)*
                        #(#pass1_fetch_metas)*
                        #pass1_apply
                    }
                    if !__deferred.is_empty() {
                        __any_deferred = true;
                    }
                    #pending_var = __deferred;
                }
            });

            if !sort_key_exprs.is_empty() {
                let pass2_apply = wrap_call(quote! {
                    let (__changed, __tightened) = self.#analysis_var.set_analysis(
                        #out_raw_expr,
                        __val,
                        &mut self.uf,
                        ctx,
                        self.latest_timestamp,
                    );
                    if __changed {
                        #(self.#best_dirty_fields.push(#out_raw_expr);)*
                    }
                    if __tightened {
                        self.#analysis_var.tightened_keys.push(#out_raw_expr);
                    }
                });
                let ctor_has_parent_index = ctor_rel
                    .columns
                    .iter()
                    .any(|ty| theory.types[ty].is_slotted())
                    && !(ctor_rel.columns.len() == 2
                        && key_columns.len() == 1
                        && key_columns.contains(&ColumnId(0))
                        && theory.types[ctor_rel.columns[ColumnId(0)]].is_slotted()
                        && !theory.types[ctor_rel.columns[ColumnId(1)]].is_slotted());
                let iter_expr = if ctor_has_parent_index {
                    quote! { self.#ctor_var.iter_live_rows_touching(&__tightened) }
                } else {
                    quote! { self.#ctor_var.iter_live_rows() }
                };
                pass2_hooks.push(quote! {
                    for (#(#all_cols,)*) in #iter_expr {
                        let __touches = false #(|| __tightened_contains(&__tightened, #sort_key_exprs))*;
                        if !__touches {
                            continue;
                        }
                        #(#pass2_fetch_metas)*
                        #pass2_apply
                    }
                });
            }
            let _ = &sort_raw_ty;
        }

        let sort_is_slotted = theory.types[analysis.sort].is_slotted();
        let sort_raw_ty = ident::type_raw_ty(&theory.types[analysis.sort]);
        let canon_tightened_k = if sort_is_slotted {
            quote! { self.uf.#sort_uf.find_root_imm(__k) }
        } else {
            quote! { self.uf.#sort_uf.find(__k) }
        };
        let canon_tightened_ref = if sort_is_slotted {
            quote! { *__k = self.uf.#sort_uf.find_root_imm(*__k); }
        } else {
            quote! { *__k = self.uf.#sort_uf.find(*__k); }
        };
        let pass2_block = if pass2_hooks.is_empty() {
            let record_best = if !best_dirty_fields.is_empty() {
                quote! {
                    #(self.#best_dirty_fields.push(#canon_tightened_k);)*
                }
            } else {
                quote! {}
            };
            if record_tightened || !best_dirty_fields.is_empty() {
                let rec_conf = if record_tightened {
                    quote! { #tightened_out_var.push(#canon_tightened_k); }
                } else {
                    quote! {}
                };
                quote! {
                    for __k in self.#analysis_var.tightened_keys.drain(..) {
                        #rec_conf
                        #record_best
                    }
                }
            } else {
                quote! { self.#analysis_var.tightened_keys.clear(); }
            }
        } else {
            let record_stmt = if record_tightened {
                quote! { #tightened_out_var.extend_from_slice(&__tightened); }
            } else {
                quote! {}
            };
            let record_best_stmt = quote! {
                #(self.#best_dirty_fields.extend_from_slice(&__tightened);)*
            };
            quote! {
                let __tightened_contains = |keys: &[#sort_raw_ty], target: #sort_raw_ty| -> bool {
                    if keys.len() <= 8 {
                        keys.contains(&target)
                    } else {
                        keys.binary_search(&target).is_ok()
                    }
                };
                for _ in 0..16 {
                    if self.#analysis_var.tightened_keys.is_empty() {
                        break;
                    }
                    let mut __tightened = std::mem::take(&mut self.#analysis_var.tightened_keys);
                    for __k in &mut __tightened {
                        #canon_tightened_ref
                    }
                    __tightened.sort_unstable();
                    __tightened.dedup();
                    #record_stmt
                    #record_best_stmt
                    #(#pass2_hooks)*
                }
                self.#analysis_var.tightened_keys.clear();
            }
        };

        blocks.extend(quote! {
            {
                #(#pending_inits)*
                loop {
                    let mut __pass1_progress = false;
                    let mut __any_deferred = false;
                    #(#pass1_hooks)*
                    if !__any_deferred || !__pass1_progress {
                        break;
                    }
                }
                #pass2_block
            }
        });
    }

    if multi_analysis {
        blocks.extend(quote! {
            #(self.#all_source_vars.analysis_new.clear();)*
        });
    }

    blocks
}

fn codegen_confluent_propagate(theory: &Theory) -> (TokenStream, TokenStream) {
    if theory.confluents.is_empty() {
        return (quote! {}, quote! {});
    }

    let mut snapshot_stmts = TokenStream::new();
    let mut seen_pending_ctors = BTreeSet::new();
    let mut seen_tightened_analyses = BTreeSet::new();

    for conf in &theory.confluents {
        if seen_tightened_analyses.insert(conf.analysis_rel) {
            let sort_raw_ty = ident::type_raw_ty(&theory.types[conf.sort]);
            let t_var = format_ident!("__confluent_tightened_{}", conf.analysis_rel.0);
            snapshot_stmts.extend(quote! {
                let mut #t_var: Vec<#sort_raw_ty> = Vec::new();
            });
        }
        for hook in &conf.hooks {
            if seen_pending_ctors.insert(hook.ctor_rel) {
                let ctor_rel = theory.relations[hook.ctor_rel]
                    .as_ref()
                    .expect("confluent hook ctor must exist in LIR");
                let ctor_var = ident::rel_var(ctor_rel);
                let p_var = format_ident!("__confluent_pending_{}", hook.ctor_rel.0);
                snapshot_stmts.extend(quote! {
                    let mut #p_var = self.#ctor_var.analysis_new.clone();
                });
            }
        }
    }

    let mut body = TokenStream::new();
    for conf in &theory.confluents {
        let analysis_rel = theory.relations[conf.analysis_rel]
            .as_ref()
            .expect("confluent analysis relation must exist in LIR");
        let analysis_var = ident::rel_var(analysis_rel);
        let sort_type = &theory.types[conf.sort];
        let sort_is_slotted = sort_type.is_slotted();
        let sort_ty = ident::type_raw_ty(sort_type);
        let sort_uf = ident::type_uf(sort_type);
        let sort_union_rule = ident::type_union_rule(sort_type);
        let tightened_var = format_ident!("__confluent_tightened_{}", conf.analysis_rel.0);

        // Group hooks by ctor_rel, preserving declaration order.
        let mut grouped: Vec<(crate::ids::RelationId, Vec<&crate::lir::ConfluentHook>)> =
            Vec::new();
        for hook in &conf.hooks {
            if let Some((_, list)) = grouped.iter_mut().find(|(r, _)| *r == hook.ctor_rel) {
                list.push(hook);
            } else {
                grouped.push((hook.ctor_rel, vec![hook]));
            }
        }

        let mut pass1_blocks = TokenStream::new();
        let mut pass2_blocks = TokenStream::new();

        for (ctor_rel_id, hooks) in grouped {
            let ctor_rel = theory.relations[ctor_rel_id]
                .as_ref()
                .expect("confluent hook ctor must exist in LIR");
            let ctor_var = ident::rel_var(ctor_rel);
            let subsume_fn = ident::delta_subsume_row(ctor_rel);
            let pending_var = format_ident!("__confluent_pending_{}", ctor_rel_id.0);

            let RelationKind::Table { index_to_info, .. } = &ctor_rel.kind else {
                panic!("confluent hook ctor must be a table");
            };
            let (key_columns, out_col) = index_to_info
                .iter()
                .find_map(|info| match info {
                    IndexInfo::Fd {
                        key_columns,
                        value_columns,
                        ..
                    } if value_columns.len() == 1 => {
                        Some((key_columns, *value_columns.keys().next().unwrap()))
                    }
                    _ => None,
                })
                .expect("confluent hook ctor must have a single-output FD");

            let all_cols = ctor_rel
                .columns
                .enumerate()
                .map(ident::column)
                .collect_vec();
            let key_idents = key_columns.iter().copied().map(ident::column).collect_vec();
            let out_ident = ident::column(out_col);

            let canon_cols: Vec<TokenStream> = ctor_rel
                .columns
                .iter_enumerate()
                .filter_map(|(c, ty_id)| {
                    let ty = &theory.types[ty_id];
                    let col_ident = ident::column(c);
                    match ty.kind {
                        TypeKind::Symbolic => {
                            let col_uf = ident::type_uf(ty);
                            Some(quote! { let #col_ident = self.uf.#col_uf.find(#col_ident); })
                        }
                        TypeKind::Slotted => {
                            let col_uf = ident::type_uf(ty);
                            Some(quote! { let #col_ident = self.uf.#col_uf.find_applied(&mut self.uf.slots, #col_ident); })
                        }
                        TypeKind::Primitive { .. } => None,
                    }
                })
                .collect();

            let mut fetch_metas = Vec::new();
            let mut touch_idents = Vec::new();
            for &c in key_columns {
                if ctor_rel.columns[c] == conf.sort {
                    let col_ident = ident::column(c);
                    let meta_ident = format_ident!("__cmeta_{}", c.0);
                    let raw_expr = if sort_is_slotted {
                        quote! { #col_ident.id }
                    } else {
                        quote! { #col_ident }
                    };
                    touch_idents.push(raw_expr.clone());
                    fetch_metas.push(quote! {
                        let Some(#meta_ident) = self.#analysis_var.get_analysis(#raw_expr) else {
                            continue;
                        };
                    });
                }
            }
            let any_out_meta = hooks.iter().any(|h| h.pass_out_meta);
            if any_out_meta {
                let raw_out = if sort_is_slotted {
                    quote! { #out_ident.id }
                } else {
                    quote! { #out_ident }
                };
                touch_idents.push(raw_out.clone());
                fetch_metas.push(quote! {
                    let Some(__cmeta_out) = self.#analysis_var.get_analysis(#raw_out) else {
                        continue;
                    };
                });
            }

            let mut hook_attempts = TokenStream::new();
            for hook in hooks {
                let fn_rel = theory.relations[hook.fn_rel]
                    .as_ref()
                    .expect("confluent hook primitive must exist in LIR");
                let RelationKind::Primitive {
                    takes_uf,
                    ctx_kind,
                    return_kind,
                    ..
                } = fn_rel.kind
                else {
                    panic!("confluent hook fn_rel must be a primitive");
                };
                let fn_ident = format_ident!("{}", fn_rel.name);
                let uf_arg = takes_uf.then(|| quote!(&mut self.uf));

                let mut inputs = Vec::new();
                for &c in key_columns {
                    let col_ident = ident::column(c);
                    if ctor_rel.columns[c] == conf.sort {
                        let meta_ident = format_ident!("__cmeta_{}", c.0);
                        if hook.pass_child_ids {
                            inputs.push(quote!(#col_ident));
                        }
                        inputs.push(quote!(#meta_ident));
                    } else {
                        inputs.push(quote!(#col_ident));
                    }
                }
                if hook.pass_out_meta {
                    inputs.push(quote!(__cmeta_out));
                }

                let call = query::prim_call_expr(&fn_ident, uf_arg, ctx_kind, &inputs);
                let apply_action = match hook.target {
                    crate::lir::ConfluentTarget::Id => {
                        if sort_is_slotted {
                            quote! {
                                let __rhs = self.uf.#sort_uf.find_applied(&mut self.uf.slots, __res);
                                let __lhs = self.uf.#sort_uf.find_applied(&mut self.uf.slots, #out_ident);
                                if __lhs != __rhs {
                                    self.uf.#sort_union_rule(__lhs, __rhs, "confluent");
                                }
                                self.delta.#subsume_fn((#(#key_idents,)*));
                                __confluent_hook_fired = true;
                                continue;
                            }
                        } else {
                            quote! {
                                let __rhs = self.uf.#sort_uf.find(__res);
                                let __lhs = self.uf.#sort_uf.find(#out_ident);
                                if __lhs != __rhs {
                                    self.uf.#sort_union_rule(__lhs, __rhs, "confluent");
                                }
                                self.delta.#subsume_fn((#(#key_idents,)*));
                                __confluent_hook_fired = true;
                                continue;
                            }
                        }
                    }
                    crate::lir::ConfluentTarget::Ctor(target_rel_id) => {
                        let target_rel = theory.relations[target_rel_id]
                            .as_ref()
                            .expect("confluent target ctor must exist in LIR");
                        let target_var = ident::rel_var(target_rel);
                        let target_insert = ident::delta_insert_row(target_rel);
                        let arg_ty = &theory.types[target_rel.columns[ColumnId(0)]];
                        let canon_arg = match arg_ty.kind {
                            TypeKind::Symbolic => {
                                let arg_uf = ident::type_uf(arg_ty);
                                quote! { self.uf.#arg_uf.find(__res) }
                            }
                            TypeKind::Slotted => {
                                let arg_uf = ident::type_uf(arg_ty);
                                quote! { self.uf.#arg_uf.find_applied(&mut self.uf.slots, __res) }
                            }
                            TypeKind::Primitive { .. } => quote! { __res },
                        };
                        if sort_is_slotted {
                            quote! {
                                let __arg = #canon_arg;
                                let __rhs = if let Some((__existing,)) = self.#target_var.get_raw((__arg,), &mut self.uf) {
                                    self.uf.#sort_uf.find_applied(&mut self.uf.slots, __existing)
                                } else {
                                    let __fresh = runtime::Applied::closed(self.uf.#sort_uf.add_closed());
                                    self.delta.#target_insert((__arg, __fresh));
                                    __fresh
                                };
                                let __lhs = self.uf.#sort_uf.find_applied(&mut self.uf.slots, #out_ident);
                                if __lhs != __rhs {
                                    self.uf.#sort_union_rule(__lhs, __rhs, "confluent");
                                }
                                self.delta.#subsume_fn((#(#key_idents,)*));
                                __confluent_hook_fired = true;
                                continue;
                            }
                        } else {
                            quote! {
                                let __arg = #canon_arg;
                                let __rhs = if let Some((__existing,)) = self.#target_var.get_raw((__arg,)) {
                                    self.uf.#sort_uf.find(__existing)
                                } else {
                                    let __fresh = self.uf.#sort_uf.add_eclass();
                                    self.delta.#target_insert((__arg, __fresh));
                                    __fresh
                                };
                                let __lhs = self.uf.#sort_uf.find(#out_ident);
                                if __lhs != __rhs {
                                    self.uf.#sort_union_rule(__lhs, __rhs, "confluent");
                                }
                                self.delta.#subsume_fn((#(#key_idents,)*));
                                __confluent_hook_fired = true;
                                continue;
                            }
                        }
                    }
                };

                let wrapped = match return_kind {
                    PrimReturnKind::DirectVal => quote! {
                        {
                            let __res = #call;
                            #apply_action
                        }
                    },
                    PrimReturnKind::OptionVal => quote! {
                        if let Some(__res) = #call {
                            #apply_action
                        }
                    },
                    PrimReturnKind::TupleVal => quote! {
                        {
                            let (__res,) = #call;
                            #apply_action
                        }
                    },
                    PrimReturnKind::Iter => quote! {
                        if let Some((__res,)) = #call.next() {
                            #apply_action
                        }
                    },
                    PrimReturnKind::BoolPred => {
                        panic!("predicate primitive cannot be used as confluent hook")
                    }
                };
                hook_attempts.extend(wrapped);
            }

            pass1_blocks.extend(quote! {
                for (#(#all_cols,)*) in #pending_var.drain(..) {
                    #(#canon_cols)*
                    #(#fetch_metas)*
                    #hook_attempts
                }
            });

            if !touch_idents.is_empty() {
                let ctor_has_parent_index = ctor_rel
                    .columns
                    .iter()
                    .any(|ty| theory.types[ty].is_slotted())
                    && !(ctor_rel.columns.len() == 2
                        && key_columns.len() == 1
                        && key_columns.contains(&ColumnId(0))
                        && theory.types[ctor_rel.columns[ColumnId(0)]].is_slotted()
                        && !theory.types[ctor_rel.columns[ColumnId(1)]].is_slotted());
                let iter_expr = if ctor_has_parent_index {
                    quote! { self.#ctor_var.iter_live_rows_touching(&#tightened_var) }
                } else {
                    quote! { self.#ctor_var.iter_live_rows() }
                };
                pass2_blocks.extend(quote! {
                    {
                        let mut __touched = Vec::new();
                        for (#(#all_cols,)*) in #iter_expr {
                            let __touches = false #(|| __ct_contains(&#tightened_var, #touch_idents))*;
                            if __touches {
                                __touched.push((#(#all_cols,)*));
                            }
                        }
                        if __touched.len() > 1 {
                            __touched.sort_unstable();
                            __touched.dedup();
                        }
                        for (#(#all_cols,)*) in __touched {
                            #(#canon_cols)*
                            #(#fetch_metas)*
                            #hook_attempts
                        }
                    }
                });
            }
        }

        body.extend(quote! {
            #pass1_blocks
            if !#tightened_var.is_empty() {
                #tightened_var.sort_unstable();
                #tightened_var.dedup();
                let __ct_contains = |keys: &[#sort_ty], target: #sort_ty| -> bool {
                    if keys.len() <= 8 {
                        keys.contains(&target)
                    } else {
                        keys.binary_search(&target).is_ok()
                    }
                };
                #pass2_blocks
            }
        });
    }

    (snapshot_stmts, body)
}

fn emit_mask_dispatch(mask_ident: &syn::Ident, arms_per_word: &[Vec<TokenStream>]) -> TokenStream {
    let word_loops = arms_per_word.iter().enumerate().filter_map(|(w, arms)| {
        if arms.is_empty() {
            return None;
        }
        Some(quote! {
            {
                let mut __m = #mask_ident[#w];
                while __m != 0 {
                    let __b = __m.trailing_zeros();
                    __m &= __m - 1;
                    match __b {
                        #(#arms)*
                        _ => {}
                    }
                }
            }
        })
    });
    quote! { #(#word_loops)* }
}

fn codegen_best_enode_propagate(
    theory: &Theory,
    best_direct: &BTreeMap<crate::ids::RelationId, query::BestRelDirectInfo>,
    table_bit_index: &BTreeMap<crate::ids::RelationId, usize>,
) -> TokenStream {
    if theory.best_enodes.is_empty() {
        return quote! {};
    }
    use heck::ToSnakeCase as _;
    let has_ctx = theory.context_ty.is_some();
    let mut blocks = TokenStream::new();

    for spec in &theory.best_enodes {
        let sort_ty_data = &theory.types[spec.sort];
        let sort_is_slotted = sort_ty_data.is_slotted();
        let sort_snake = sort_ty_data.name.to_snake_case();
        let sort_ty = ident::type_ty(sort_ty_data);
        let sort_raw_ty = ident::type_raw_ty(sort_ty_data);
        let sort_uf = ident::type_uf(sort_ty_data);
        let sort_enode_ty = ident::sort_enode_ty(sort_ty_data);
        let for_each_since_fn = format_ident!("{}_since", ident::sort_for_each_enode(sort_ty_data));

        let best_field = format_ident!("best_{sort_snake}");
        let skip_best_field = format_ident!("skip_best_{sort_snake}");
        let pause_best_field = format_ident!("pause_best_{sort_snake}");
        let best_needs_sync_field = format_ident!("best_{sort_snake}_needs_sync");
        let prev_ts_field = format_ident!("best_{sort_snake}_prev_ts");
        let uproot_cursor_field = format_ident!("best_{sort_snake}_uproot_cursor");
        let analysis_dirty_field = format_ident!("best_analysis_dirty_{sort_snake}");
        let best_undo_field = format_ident!("best_{sort_snake}_undo");
        let dirty_scratch = format_ident!("best_{sort_snake}_dirty");
        let touched_scratch = format_ident!("best_{sort_snake}_touched");
        let inv_scratch = format_ident!("best_{sort_snake}_inv");
        let child_buf_scratch = format_ident!("best_{sort_snake}_child_buf");
        let wl_gen_scratch = format_ident!("best_{sort_snake}_wl_gen");
        let gen_field = format_ident!("best_{sort_snake}_gen");
        let wl_scratch = format_ident!("best_{sort_snake}_wl");
        let uproots_scratch = format_ident!("best_{sort_snake}_uproots");

        // Collect all extractable single-output constructors producing `spec.sort`.
        let mut ctor_vars: Vec<syn::Ident> = Vec::new();
        let mut branch_ctor_vars: Vec<syn::Ident> = Vec::new();
        let mut dirty_ctor_vars: Vec<syn::Ident> = Vec::new();
        let mut live_match_arms: Vec<TokenStream> = Vec::new();
        let mut default_cost_arms: Vec<TokenStream> = Vec::new();
        for rel in &theory.relations {
            let Some(rel) = rel.as_ref() else { continue };
            let RelationKind::Table {
                index_to_info,
                extract_cost: Some(ec),
                can_subsume,
                can_delete,
                ..
            } = &rel.kind
            else {
                continue;
            };
            let Some((key_columns, out_col)) = index_to_info.iter().find_map(|info| match info {
                IndexInfo::Fd {
                    key_columns,
                    value_columns,
                    ..
                } if value_columns.len() == 1 => {
                    Some((key_columns, *value_columns.keys().next().unwrap()))
                }
                _ => None,
            }) else {
                continue;
            };
            if rel.columns[out_col] != spec.sort {
                continue;
            }
            let ctor_var = ident::rel_var(rel);
            let rel_enode_ty = ident::rel_enode_ty(rel);
            let pat_vars: Vec<syn::Ident> =
                key_columns.iter().copied().map(ident::column).collect();
            ctor_vars.push(ctor_var.clone());
            if key_columns.iter().any(|&c| rel.columns[c] == spec.sort) {
                branch_ctor_vars.push(ctor_var.clone());
            }
            if *can_subsume || *can_delete {
                dirty_ctor_vars.push(ctor_var.clone());
            }
            live_match_arms.push(quote! {
                #sort_enode_ty::#rel_enode_ty(#(#pat_vars,)*) => {
                    self.#ctor_var.is_key_live(&(#(#pat_vars,)*))
                }
            });
            default_cost_arms.push(quote! {
                #sort_enode_ty::#rel_enode_ty(..) => #ec,
            });
        }

        let find_root_raw = |raw_expr: TokenStream| {
            if sort_is_slotted {
                quote! { self.uf.#sort_uf.find_root_imm(#sort_raw_ty(#raw_expr)).0 }
            } else {
                quote! { self.uf.#sort_uf.find_imm(#sort_raw_ty(#raw_expr)).0 }
            }
        };
        let find_raw_root = |raw_id_expr: TokenStream| {
            if sort_is_slotted {
                quote! { self.uf.#sort_uf.find_root_imm(#raw_id_expr).0 }
            } else {
                quote! { self.uf.#sort_uf.find_imm(#raw_id_expr).0 }
            }
        };
        let find_val_root = |val_expr: TokenStream| {
            if sort_is_slotted {
                quote! { self.uf.#sort_uf.find_root_imm(#val_expr.id).0 }
            } else {
                quote! { self.uf.#sort_uf.find_imm(#val_expr).0 }
            }
        };

        let find_root_u = find_root_raw(quote!(__u));
        let find_root_r = find_root_raw(quote!(__r));
        let find_val_r = find_val_root(quote!(__val));
        let find_dr_r = find_raw_root(quote!(__dr));
        let find_ar_r = find_raw_root(quote!(__ar));
        let find_c_r = find_raw_root(quote!(__c));

        let slot_map_valid_check = if sort_is_slotted {
            quote! {
                && __old_val.map == self.uf.#sort_uf.live_slots(#sort_raw_ty(__r))
                && !__old_node.has_dangling_slot(&self.uf.slots, __old_val.map)
            }
        } else {
            quote! {}
        };
        let cand_dangling_skip = if sort_is_slotted {
            quote! {
                if __node.has_dangling_slot(&self.uf.slots, __val.map) {
                    return;
                }
            }
        } else {
            quote! {}
        };

        let node_cost_code = |val_expr: TokenStream,
                              node_expr: TokenStream,
                              root_u32: TokenStream| {
            if let Some(cost_fn_str) = spec.cost_fn {
                let cost_fn_tok: TokenStream =
                    cost_fn_str.parse().expect("valid best-enode cost fn path");
                match (spec.analysis_rel, has_ctx) {
                    (Some(arel), true) => {
                        let a_var = ident::rel_var(theory.relations[arel].as_ref().unwrap());
                        quote! {
                            #cost_fn_tok(#val_expr, #node_expr, self.#a_var.get_analysis(#sort_raw_ty(#root_u32)), &*ctx)
                        }
                    }
                    (Some(arel), false) => {
                        let a_var = ident::rel_var(theory.relations[arel].as_ref().unwrap());
                        quote! {
                            #cost_fn_tok(#val_expr, #node_expr, self.#a_var.get_analysis(#sort_raw_ty(#root_u32)))
                        }
                    }
                    (None, true) => quote! {
                        #cost_fn_tok(#val_expr, #node_expr, &*ctx)
                    },
                    (None, false) => quote! {
                        #cost_fn_tok(#val_expr, #node_expr)
                    },
                }
            } else {
                quote! {
                    match #node_expr {
                        #(#default_cost_arms)*
                    }
                }
            }
        };
        let old_node_cost = node_cost_code(quote!(__old_val), quote!(__old_node), quote!(__r));
        let cand_node_cost = node_cost_code(quote!(__val), quote!(__node), quote!(__r));

        // Companion `:best` relation diff buffers and match arms
        let mut buf_inits: Vec<TokenStream> = Vec::new();
        let mut rem_arms: Vec<TokenStream> = Vec::new();
        let mut add_arms: Vec<TokenStream> = Vec::new();
        let mut apply_calls: Vec<TokenStream> = Vec::new();
        let mut uproot_only_calls: Vec<TokenStream> = Vec::new();

        for (idx, &(ctor_id, best_id)) in spec.best_rels.iter().enumerate() {
            let ctor_rel = theory.relations[ctor_id].as_ref().unwrap();
            let best_rel = theory.relations[best_id].as_ref().unwrap();
            let best_rel_var = ident::rel_var(best_rel);
            let best_rel_ty = ident::rel_ty(best_rel);
            let rel_enode_ty = ident::rel_enode_ty(ctor_rel);
            let binfo = best_direct.get(&best_id);
            let is_materialized = binfo.is_none_or(|b| b.materialized);

            if !is_materialized {
                let log_field = &binfo.unwrap().log_field;
                rem_arms.push(quote! {
                    #sort_enode_ty::#rel_enode_ty(..) => {
                        __best_any_changed = true;
                    }
                });
                add_arms.push(quote! {
                    #sort_enode_ty::#rel_enode_ty(..) => {
                        self.#log_field.push((self.latest_timestamp, __r));
                        __best_any_changed = true;
                    }
                });
                continue;
            }

            let rem_buf = format_ident!("__best_rem_{sort_snake}_{idx}");
            let add_buf = format_ident!("__best_add_{sort_snake}_{idx}");

            let RelationKind::Table { index_to_info, .. } = &ctor_rel.kind else {
                panic!("best ctor must be a table");
            };
            let key_columns = index_to_info
                .iter()
                .find_map(|info| match info {
                    IndexInfo::Fd {
                        key_columns,
                        value_columns,
                        ..
                    } if value_columns.len() == 1 => Some(key_columns),
                    _ => None,
                })
                .expect("best ctor must have single-output FD");
            let pat_vars: Vec<syn::Ident> =
                key_columns.iter().copied().map(ident::column).collect();

            buf_inits.push(quote! {
                let mut #rem_buf: Vec<<#best_rel_ty as Relation>::Row> = Vec::new();
                let mut #add_buf: Vec<<#best_rel_ty as Relation>::Row> = Vec::new();
            });
            rem_arms.push(quote! {
                #sort_enode_ty::#rel_enode_ty(#(#pat_vars,)*) => {
                    #rem_buf.push((#(#pat_vars,)* __ov,));
                }
            });
            add_arms.push(quote! {
                #sort_enode_ty::#rel_enode_ty(#(#pat_vars,)*) => {
                    #add_buf.push((#(#pat_vars,)* __nv,));
                }
            });
            let bit_idx = table_bit_index[&best_id];
            let mask_w = bit_idx / 64;
            let mask_bit = 1u64 << (bit_idx % 64);
            apply_calls.push(quote! {
                if !#rem_buf.is_empty() || !#add_buf.is_empty() || __has_any_uproots {
                    if self.#best_rel_var.apply_best_diff(
                        &#rem_buf,
                        &#add_buf,
                        &mut self.uf,
                        self.latest_timestamp,
                    ) {
                        self.populated_mask[#mask_w] |= #mask_bit;
                        self.needs_clear_mask[#mask_w] |= #mask_bit;
                        __best_any_changed = true;
                    }
                }
            });
            uproot_only_calls.push(quote! {
                if self.#best_rel_var.apply_best_diff(
                    &[],
                    &[],
                    &mut self.uf,
                    self.latest_timestamp,
                ) {
                    self.populated_mask[#mask_w] |= #mask_bit;
                    self.needs_clear_mask[#mask_w] |= #mask_bit;
                    __best_any_changed = true;
                }
            });
        }

        let diff_flush = if spec.best_rels.is_empty() {
            quote! {
                for (&__r, &__old_opt) in &__touched_old {
                    let __new_full = self.#best_field[__r as usize];
                    let __old_vn = __old_opt.map(|(_, v, n)| (v, n));
                    let __new_vn = __new_full.map(|(_, _, v, n)| (v, n));
                    if __old_vn == __new_vn {
                        if let (Some((__old_ts, _, _)), Some((__nc, _, __nv, __nn))) =
                            (__old_opt, __new_full)
                        {
                            self.#best_field[__r as usize] = Some((__nc, __old_ts, __nv, __nn));
                        }
                    } else if let Some((__nc, _, __nv, __nn)) = __new_full {
                        self.#best_field[__r as usize] =
                            Some((__nc, self.latest_timestamp, __nv, __nn));
                    }
                }
            }
        } else {
            let empty_uproot_flush = if uproot_only_calls.is_empty() {
                quote! {}
            } else {
                quote! {
                    else if self.uf.num_uprooted() > 0 {
                        #(#uproot_only_calls)*
                    }
                }
            };
            quote! {
                if !__touched_old.is_empty() {
                    let __has_any_uproots = self.uf.num_uprooted() > 0;
                    #(#buf_inits)*
                    for (&__r, &__old_opt) in &__touched_old {
                        let __new_full = self.#best_field[__r as usize];
                        let __old_vn = __old_opt.map(|(_, v, n)| (v, n));
                        let __new_vn = __new_full.map(|(_, _, v, n)| (v, n));
                        if __old_vn == __new_vn {
                            if let (Some((__old_ts, _, _)), Some((__nc, _, __nv, __nn))) =
                                (__old_opt, __new_full)
                            {
                                self.#best_field[__r as usize] = Some((__nc, __old_ts, __nv, __nn));
                            }
                            continue;
                        }
                        if let Some((_, __ov, __on)) = __old_opt {
                            match __on {
                                #(#rem_arms)*
                                #[allow(unreachable_patterns)]
                                _ => {}
                            }
                        }
                        if let Some((__nc, _, __nv, __nn)) = __new_full {
                            self.#best_field[__r as usize] =
                                Some((__nc, self.latest_timestamp, __nv, __nn));
                            match __nn {
                                #(#add_arms)*
                                #[allow(unreachable_patterns)]
                                _ => {}
                            }
                        }
                    }
                    #(#apply_calls)*
                } #empty_uproot_flush
            }
        };

        blocks.extend(quote! {
            if self.#skip_best_field {
                self.#best_needs_sync_field = false;
                #(
                    self.#dirty_ctor_vars.best_dirty_roots.clear();
                )*
                self.#analysis_dirty_field.clear();
            } else if !self.#pause_best_field {
                self.#best_needs_sync_field = false;
                let __uf_len = self.uf.#sort_uf.len();
                if self.#best_field.len() < __uf_len {
                    self.#best_field.resize(__uf_len, None);
                }
                let __prev_ts = self.#prev_ts_field;
                let __uproot_cursor = self.#uproot_cursor_field;
                let __uprooted_end = self.uf.#sort_uf.total_uprooted();
                let mut __dirty_roots = std::mem::take(&mut self.#dirty_scratch);
                __dirty_roots.clear();
                let mut __touched_old = std::mem::take(&mut self.#touched_scratch);
                __touched_old.clear();

                let mut __uproot_roots = std::mem::take(&mut self.#uproots_scratch);
                __uproot_roots.clear();
                if __uprooted_end > __uproot_cursor {
                    for &__u in self.uf.#sort_uf.uprooted_since(__uproot_cursor) {
                        let __r = #find_root_u;
                        if __r != __u {
                            if let Some(__old) = self.#best_field[__u as usize].take() {
                                if !self.cp_stack.is_empty() {
                                    self.#best_undo_field.push((__u, Some(__old)));
                                }
                                __touched_old
                                    .entry(__u)
                                    .or_insert(Some((__old.1, __old.2, __old.3)));
                            }
                        }
                        __uproot_roots.push(__r);
                        __dirty_roots.push(__r);
                    }
                    __uproot_roots.sort_unstable();
                    __uproot_roots.dedup();
                }

                self.#for_each_since_fn(__prev_ts, |__val, _| {
                    __dirty_roots.push(#find_val_r);
                });

                #(
                    for __dr in self.#dirty_ctor_vars.best_dirty_roots.drain(..) {
                        __dirty_roots.push(#find_dr_r);
                    }
                )*

                for __ar in self.#analysis_dirty_field.drain(..) {
                    __dirty_roots.push(#find_ar_r);
                }

                if !__dirty_roots.is_empty() {
                    for &__r in &__uproot_roots {
                        #(
                            self.#branch_ctor_vars.for_each_parent_root_of(__r, &self.uf, |__pr| {
                                __dirty_roots.push(__pr.0);
                            });
                        )*
                    }
                    __dirty_roots.sort_unstable();
                    __dirty_roots.dedup();

                    let mut __invalidated = std::mem::take(&mut self.#inv_scratch);
                    __invalidated.clear();
                    let mut __child_buf = std::mem::take(&mut self.#child_buf_scratch);
                    __child_buf.clear();

                    for &__r in &__dirty_roots {
                        if let Some((__old_cost, __old_ts, __old_val, __old_node)) =
                            self.#best_field[__r as usize]
                        {
                            let __still_live = (match __old_node {
                                #(#live_match_arms)*
                            }) #slot_map_valid_check;
                            let __needs_inval = if !__still_live {
                                true
                            } else {
                                let __base = #old_node_cost;
                                if __base == u64::MAX {
                                    true
                                } else {
                                    __old_node.same_sort_children(&mut __child_buf);
                                    let mut __sum = __base;
                                    let mut __ok = true;
                                    for &__c in &__child_buf {
                                        let __cr = #find_c_r;
                                        if __cr == __r || __cr != __c.0 {
                                            __ok = false;
                                            break;
                                        }
                                        if let Some((__cc, _, _, _)) = self.#best_field[__cr as usize] {
                                            __sum = __sum.saturating_add(__cc);
                                        } else {
                                            __ok = false;
                                            break;
                                        }
                                    }
                                    !__ok || __sum > __old_cost
                                }
                            };
                            if __needs_inval {
                                if !self.cp_stack.is_empty() {
                                    self.#best_undo_field.push((__r, self.#best_field[__r as usize]));
                                }
                                __touched_old
                                    .entry(__r)
                                    .or_insert(Some((__old_ts, __old_val, __old_node)));
                                self.#best_field[__r as usize] = None;
                                __invalidated.push(__r);
                            }
                        }
                    }

                    let mut __inv_idx = 0usize;
                    while __inv_idx < __invalidated.len() {
                        let __dead = __invalidated[__inv_idx];
                        __inv_idx += 1;
                        #(
                            self.#branch_ctor_vars.for_each_parent_root_of(__dead, &self.uf, |__pr| {
                                let __p = __pr.0;
                                if let Some((_, __pts, __pval, __pnode)) = self.#best_field[__p as usize] {
                                    __pnode.same_sort_children(&mut __child_buf);
                                    if __child_buf.iter().any(|&__c| #find_c_r == __dead) {
                                        if !self.cp_stack.is_empty() {
                                            self.#best_undo_field.push((__p, self.#best_field[__p as usize]));
                                        }
                                        __touched_old
                                            .entry(__p)
                                            .or_insert(Some((__pts, __pval, __pnode)));
                                        self.#best_field[__p as usize] = None;
                                        __invalidated.push(__p);
                                        __dirty_roots.push(__p);
                                    }
                                }
                            });
                        )*
                    }

                    self.#gen_field = self.#gen_field.wrapping_add(1);
                    if self.#gen_field == 0 {
                        self.#wl_gen_scratch.fill(0);
                        self.#gen_field = 1;
                    }
                    let __wl_tag = self.#gen_field;
                    if self.#wl_gen_scratch.len() < __uf_len {
                        self.#wl_gen_scratch.resize(__uf_len, 0);
                    }
                    let mut __wl_gen = std::mem::take(&mut self.#wl_gen_scratch);
                    let mut __worklist = std::mem::take(&mut self.#wl_scratch);
                    __worklist.clear();
                    for &__r in &__dirty_roots {
                        if __wl_gen[__r as usize] != __wl_tag {
                            __wl_gen[__r as usize] = __wl_tag;
                            __worklist.push_back(__r);
                        }
                    }

                    while let Some(__r) = __worklist.pop_front() {
                        __wl_gen[__r as usize] = 0;
                        if #find_root_r != __r {
                            continue;
                        }
                        let __prev = self.#best_field[__r as usize];
                        let mut __cand: Option<(u64, TimeStamp, #sort_ty, #sort_enode_ty)> = __prev;
                        let __root_id = #sort_raw_ty(__r);
                        #(
                            self.#ctor_vars.for_each_live_enode_of_root(__root_id, &self.uf, |__val, __node| {
                                #cand_dangling_skip
                                let __base = #cand_node_cost;
                                if __base == u64::MAX {
                                    return;
                                }
                                __node.same_sort_children(&mut __child_buf);
                                let mut __sum = __base;
                                for &__c in &__child_buf {
                                    let __cr = #find_c_r;
                                    if __cr == __r {
                                        return;
                                    }
                                    let Some((__cc, _, _, _)) = self.#best_field[__cr as usize] else {
                                        return;
                                    };
                                    __sum = __sum.saturating_add(__cc);
                                }
                                let __better = match __cand {
                                    None => true,
                                    Some((__old_c, _, _, __old_n)) => {
                                        __sum < __old_c || (__sum == __old_c && __node < __old_n)
                                    }
                                };
                                if __better {
                                    __cand = Some((__sum, self.latest_timestamp, __val, __node));
                                }
                            });
                        )*
                        if __cand != __prev {
                            if !self.cp_stack.is_empty() {
                                self.#best_undo_field.push((__r, __prev));
                            }
                            __touched_old
                                .entry(__r)
                                .or_insert_with(|| __prev.map(|(_, ts, v, n)| (ts, v, n)));
                            self.#best_field[__r as usize] = __cand;
                            let __improved = match (__prev, __cand) {
                                (None, Some(_)) => true,
                                (Some((__oc, _, _, _)), Some((__nc, _, _, _))) => __nc < __oc,
                                _ => false,
                            };
                            if __improved {
                                #(
                                    self.#branch_ctor_vars.for_each_parent_root_of(__r, &self.uf, |__pr| {
                                        let __p = __pr.0;
                                        if __wl_gen[__p as usize] != __wl_tag {
                                            __wl_gen[__p as usize] = __wl_tag;
                                            __worklist.push_back(__p);
                                        }
                                    });
                                )*
                            }
                        }
                    }

                    self.#inv_scratch = __invalidated;
                    self.#child_buf_scratch = __child_buf;
                    self.#wl_gen_scratch = __wl_gen;
                    self.#wl_scratch = __worklist;
                }

                self.#uproots_scratch = __uproot_roots;
                self.#prev_ts_field = self.latest_timestamp;
                self.#uproot_cursor_field = __uprooted_end;

                #diff_flush

                self.#dirty_scratch = __dirty_roots;
                self.#touched_scratch = __touched_old;
            }
        });
    }

    quote! {
        let mut __best_any_changed = false;
        #blocks
        changed |= __best_any_changed;
    }
}

fn codegen_custom_rule_calls(
    custom_rules: &[crate::lir::CustomRule],
    theory: &Theory,
    ctx_arg_pass: &TokenStream,
) -> Vec<TokenStream> {
    custom_rules
        .iter()
        .map(|cr| {
            let fn_tok: TokenStream = cr
                .fn_path
                .parse()
                .expect("valid custom-rule Rust function path");
            if cr.triggers.is_empty() {
                quote! {
                    #fn_tok(self, since #ctx_arg_pass);
                }
            } else {
                let trig_vars: Vec<syn::Ident> = cr
                    .triggers
                    .iter()
                    .map(|&rid| ident::rel_var(theory.relations[rid].as_ref().unwrap()))
                    .collect();
                quote! {
                    if false #(|| self.#trig_vars.last_modified() > since)* {
                        #fn_tok(self, since #ctx_arg_pass);
                    }
                }
            }
        })
        .collect()
}

fn combine_trigger_with_custom(
    base_cond: Option<TokenStream>,
    rule_tries_empty: bool,
    custom_rules: &[crate::lir::CustomRule],
    theory: &Theory,
) -> Option<TokenStream> {
    if custom_rules.is_empty() {
        return base_cond;
    }
    if custom_rules.iter().any(|cr| cr.triggers.is_empty()) {
        return None;
    }
    let mut trig_set: BTreeSet<crate::ids::RelationId> = BTreeSet::new();
    for cr in custom_rules {
        trig_set.extend(cr.triggers.iter().copied());
    }
    let trig_vars: Vec<syn::Ident> = trig_set
        .iter()
        .map(|&rid| ident::rel_var(theory.relations[rid].as_ref().unwrap()))
        .collect();
    let custom_cond = quote! { (false #(|| self.#trig_vars.last_modified() > since)*) };
    if rule_tries_empty {
        Some(custom_cond)
    } else {
        base_cond.map(|bc| quote! { (#bc) || #custom_cond })
    }
}

fn codegen_subst_best_method(
    theory: &Theory,
    spec: &crate::lir::BestEnodeSpec,
) -> (TokenStream, TokenStream, query::SubstBestCodegenInfo) {
    use heck::{ToPascalCase as _, ToSnakeCase as _};
    let sort_ty_data = &theory.types[spec.sort];
    let sort_is_slotted = sort_ty_data.is_slotted();
    let sort_snake = sort_ty_data.name.to_snake_case();
    let sort_pascal = sort_ty_data.name.to_pascal_case();
    let sort_ty = ident::type_ty(sort_ty_data);
    let sort_uf = ident::type_uf(sort_ty_data);
    let sort_enode_ty = ident::sort_enode_ty(sort_ty_data);
    let theory_ty = ident::theory_ty(theory);
    let theory_delta_ty = ident::theory_delta_ty(theory);
    let best_field = format_ident!("best_{sort_snake}");
    let subst_fn = format_ident!("subst_best_{sort_snake}");
    let subst_fields_fn = format_ident!("subst_best_{sort_snake}_fields");
    let subst_rec_fn = format_ident!("subst_best_{sort_snake}_rec");
    let subst_view_ty = format_ident!("BestSubstView{sort_pascal}");

    let mut view_ctor_vars: Vec<syn::Ident> = Vec::new();
    let mut view_ctor_fields: Vec<TokenStream> = Vec::new();
    let mut match_arms: Vec<TokenStream> = Vec::new();
    for rel in &theory.relations {
        let Some(rel) = rel.as_ref() else { continue };
        let RelationKind::Table {
            index_to_info,
            extract_cost: Some(_),
            ..
        } = &rel.kind
        else {
            continue;
        };
        let Some((fd_info, key_columns, out_col, merge_ty)) =
            index_to_info.iter().find_map(|info| match info {
                IndexInfo::Fd {
                    key_columns,
                    value_columns,
                    ..
                } if value_columns.len() == 1 => {
                    let (&oc, mt) = value_columns.iter().next().unwrap();
                    Some((info, key_columns, oc, mt))
                }
                _ => None,
            })
        else {
            continue;
        };
        if rel.columns[out_col] != spec.sort || !matches!(merge_ty, crate::lir::MergeTy::Union) {
            continue;
        }
        let has_same_sort_child = key_columns.iter().any(|&c| rel.columns[c] == spec.sort);
        if !has_same_sort_child {
            continue;
        }
        let ctor_var = ident::rel_var(rel);
        let ctor_rel_ty = ident::rel_ty(rel);
        let rel_enode_ty = ident::rel_enode_ty(rel);
        let entry_ident = ident::index(ident::Q::Entry, fd_info);
        let pat_vars: Vec<syn::Ident> = key_columns.iter().copied().map(ident::column).collect();
        view_ctor_vars.push(ctor_var.clone());
        view_ctor_fields.push(quote! { #ctor_var: &'a #ctor_rel_ty, });

        if sort_is_slotted {
            let mut transport_stmts: Vec<TokenStream> = Vec::new();
            let mut recurse_stmts: Vec<TokenStream> = Vec::new();
            let mut rebuilt_args: Vec<syn::Ident> = Vec::new();

            for (&c, pat_v) in key_columns.iter().zip(pat_vars.iter()) {
                let col_ty = &theory.types[rel.columns[c]];
                let t_var = format_ident!("__sb_t_{}", c.0);
                if col_ty.name == "Slot" {
                    transport_stmts.push(quote! {
                        let #t_var = runtime::transport_slot(
                            &mut uf.slots,
                            __tmap,
                            &mut __extras,
                            #pat_v,
                        );
                    });
                } else if col_ty.is_slotted() {
                    transport_stmts.push(quote! {
                        let #t_var = runtime::transport_applied(
                            &mut uf.slots,
                            __tmap,
                            &mut __extras,
                            #pat_v,
                        );
                    });
                } else {
                    transport_stmts.push(quote! {
                        let #t_var = #pat_v;
                    });
                }

                if rel.columns[c] == spec.sort {
                    let n_var = format_ident!("__sb_n_{}", c.0);
                    let chg_var = format_ident!("__sb_c_{}", c.0);
                    recurse_stmts.push(quote! {
                        let (#n_var, #chg_var) = Self::#subst_rec_fn(
                            view,
                            delta,
                            uf,
                            #t_var,
                            subs,
                            all_closed,
                            memo,
                            unchanged,
                            visiting,
                        );
                        __any_chg |= #chg_var;
                    });
                    rebuilt_args.push(n_var);
                } else {
                    rebuilt_args.push(t_var);
                }
            }

            match_arms.push(quote! {
                #sort_enode_ty::#rel_enode_ty(#(#pat_vars,)*) => {
                    let __tmap = if __best_val.map == runtime::SlotMapId::EMPTY
                        && __cur.map == runtime::SlotMapId::EMPTY
                    {
                        runtime::SlotMapId::EMPTY
                    } else if uf.slots.is_identity(__best_val.map)
                        && uf.slots.same_domain(__best_val.map, __cur.map)
                    {
                        __cur.map
                    } else {
                        let __inv = uf.slots.invert(__best_val.map);
                        uf.slots.compose(__inv, __cur.map)
                    };
                    let mut __extras = runtime::SlotExtras::new();
                    #(#transport_stmts)*
                    let mut __any_chg = false;
                    #(#recurse_stmts)*
                    if __any_chg {
                        let (__out,) = view.#ctor_var.#entry_ident(
                            (#(#rebuilt_args,)*),
                            delta,
                            uf,
                        );
                        (__out, true)
                    } else {
                        (__cur, false)
                    }
                }
            });
        } else {
            let mut recurse_stmts: Vec<TokenStream> = Vec::new();
            let mut rebuilt_args: Vec<syn::Ident> = Vec::new();

            for (&c, pat_v) in key_columns.iter().zip(pat_vars.iter()) {
                if rel.columns[c] == spec.sort {
                    let n_var = format_ident!("__sb_n_{}", c.0);
                    let chg_var = format_ident!("__sb_c_{}", c.0);
                    recurse_stmts.push(quote! {
                        let (#n_var, #chg_var) = Self::#subst_rec_fn(
                            view,
                            delta,
                            uf,
                            #pat_v,
                            subs,
                            memo,
                            visiting,
                        );
                        __any_chg |= #chg_var;
                    });
                    rebuilt_args.push(n_var);
                } else {
                    rebuilt_args.push(pat_v.clone());
                }
            }

            match_arms.push(quote! {
                #sort_enode_ty::#rel_enode_ty(#(#pat_vars,)*) => {
                    let mut __any_chg = false;
                    #(#recurse_stmts)*
                    if __any_chg {
                        let (__out,) = view.#ctor_var.#entry_ident(
                            (#(#rebuilt_args,)*),
                            delta,
                            uf,
                        );
                        (__out, true)
                    } else {
                        (__cur, false)
                    }
                }
            });
        }
    }

    let view_struct_def = quote! {
        #[allow(dead_code, unreachable_pub, unnameable_types)]
        struct #subst_view_ty<'a> {
            best: &'a [Option<(u64, TimeStamp, #sort_ty, #sort_enode_ty)>],
            #(#view_ctor_fields)*
        }
    };

    let methods = if sort_is_slotted {
        quote! {
            /// Substitute `subs` (`&[(from, to)]`) along the current `:best` DAG of `root`,
            /// alpha-renaming binders cleanly, preserving DAG sharing via memoization, and
            /// reusing unchanged subtrees without allocating new e-nodes.
            #[allow(dead_code, unreachable_pub)]
            pub fn #subst_fn(
                &mut self,
                root: #sort_ty,
                subs: &[(#sort_ty, #sort_ty)],
            ) -> #sort_ty {
                let __sb_view = #subst_view_ty {
                    best: &self.#best_field,
                    #(#view_ctor_vars: &self.#view_ctor_vars,)*
                };
                Self::#subst_fields_fn(&__sb_view, &mut self.delta, &mut self.uf, root, subs)
            }

            #[allow(dead_code)]
            fn #subst_fields_fn(
                view: &#subst_view_ty<'_>,
                delta: &mut #theory_delta_ty,
                uf: &mut Unification,
                root: #sort_ty,
                subs: &[(#sort_ty, #sort_ty)],
            ) -> #sort_ty {
                let root = uf.#sort_uf.find_applied(&mut uf.slots, root);
                if subs.is_empty() {
                    return root;
                }
                let mut canon_subs: Vec<(#sort_ty, #sort_ty)> = Vec::with_capacity(subs.len());
                let mut all_closed = true;
                for &(f, t) in subs {
                    let cf = uf.#sort_uf.find_applied(&mut uf.slots, f);
                    let ct = uf.#sort_uf.find_applied(&mut uf.slots, t);
                    if cf.map != runtime::SlotMapId::EMPTY {
                        all_closed = false;
                    }
                    canon_subs.push((cf, ct));
                }
                let mut memo: runtime::HashMap<#sort_ty, (#sort_ty, bool)> =
                    runtime::HashMap::default();
                let mut unchanged: runtime::HashSet<u32> = runtime::HashSet::default();
                let mut visiting: runtime::HashSet<u32> = runtime::HashSet::default();
                Self::#subst_rec_fn(
                    view,
                    delta,
                    uf,
                    root,
                    &canon_subs,
                    all_closed,
                    &mut memo,
                    &mut unchanged,
                    &mut visiting,
                )
                .0
            }

            #[allow(dead_code, unused_variables, unreachable_patterns, clippy::too_many_arguments)]
            fn #subst_rec_fn(
                view: &#subst_view_ty<'_>,
                delta: &mut #theory_delta_ty,
                uf: &mut Unification,
                cur: #sort_ty,
                subs: &[(#sort_ty, #sort_ty)],
                all_closed: bool,
                memo: &mut runtime::HashMap<#sort_ty, (#sort_ty, bool)>,
                unchanged: &mut runtime::HashSet<u32>,
                visiting: &mut runtime::HashSet<u32>,
            ) -> (#sort_ty, bool) {
                let __cur = uf.#sort_uf.find_applied(&mut uf.slots, cur);
                for &(__from, __to) in subs {
                    if __cur.id == __from.id
                        && uf.#sort_uf.are_equal_applied(&mut uf.slots, __cur, __from)
                    {
                        return (__to, __to != __cur);
                    }
                }
                if all_closed && unchanged.contains(&__cur.id.0) {
                    return (__cur, false);
                }
                if let Some(&__hit) = memo.get(&__cur) {
                    return __hit;
                }
                let Some((_, _, __best_val, __best_node)) =
                    view.best.get(__cur.id.0 as usize).copied().flatten()
                else {
                    return (__cur, false);
                };
                if !visiting.insert(__cur.id.0) {
                    return (__cur, false);
                }
                let __res = match __best_node {
                    #(#match_arms)*
                    _ => (__cur, false),
                };
                visiting.remove(&__cur.id.0);
                if all_closed && !__res.1 {
                    unchanged.insert(__cur.id.0);
                }
                memo.insert(__cur, __res);
                __res
            }
        }
    } else {
        quote! {
            /// Substitute `subs` (`&[(from, to)]`) along the current `:best` DAG of `root`,
            /// preserving DAG sharing via memoization and reusing unchanged subtrees without
            /// allocating new e-nodes.
            #[allow(dead_code, unreachable_pub)]
            pub fn #subst_fn(
                &mut self,
                root: #sort_ty,
                subs: &[(#sort_ty, #sort_ty)],
            ) -> #sort_ty {
                let __sb_view = #subst_view_ty {
                    best: &self.#best_field,
                    #(#view_ctor_vars: &self.#view_ctor_vars,)*
                };
                Self::#subst_fields_fn(&__sb_view, &mut self.delta, &mut self.uf, root, subs)
            }

            #[allow(dead_code)]
            fn #subst_fields_fn(
                view: &#subst_view_ty<'_>,
                delta: &mut #theory_delta_ty,
                uf: &mut Unification,
                root: #sort_ty,
                subs: &[(#sort_ty, #sort_ty)],
            ) -> #sort_ty {
                let root = uf.#sort_uf.find(root);
                if subs.is_empty() {
                    return root;
                }
                let canon_subs: Vec<(#sort_ty, #sort_ty)> = subs
                    .iter()
                    .map(|&(f, t)| (uf.#sort_uf.find(f), uf.#sort_uf.find(t)))
                    .collect();
                let mut memo: runtime::HashMap<#sort_ty, (#sort_ty, bool)> =
                    runtime::HashMap::default();
                let mut visiting: runtime::HashSet<u32> = runtime::HashSet::default();
                Self::#subst_rec_fn(view, delta, uf, root, &canon_subs, &mut memo, &mut visiting).0
            }

            #[allow(dead_code, unused_variables, unreachable_patterns, clippy::too_many_arguments)]
            fn #subst_rec_fn(
                view: &#subst_view_ty<'_>,
                delta: &mut #theory_delta_ty,
                uf: &mut Unification,
                cur: #sort_ty,
                subs: &[(#sort_ty, #sort_ty)],
                memo: &mut runtime::HashMap<#sort_ty, (#sort_ty, bool)>,
                visiting: &mut runtime::HashSet<u32>,
            ) -> (#sort_ty, bool) {
                let __cur = uf.#sort_uf.find(cur);
                for &(__from, __to) in subs {
                    if __cur == __from {
                        return (__to, __to != __cur);
                    }
                }
                if let Some(&__hit) = memo.get(&__cur) {
                    return __hit;
                }
                let Some((_, _, _, __best_node)) =
                    view.best.get(__cur.0 as usize).copied().flatten()
                else {
                    return (__cur, false);
                };
                if !visiting.insert(__cur.0) {
                    return (__cur, false);
                }
                let __res = match __best_node {
                    #(#match_arms)*
                    _ => (__cur, false),
                };
                visiting.remove(&__cur.0);
                memo.insert(__cur, __res);
                __res
            }
        }
    };

    let info = query::SubstBestCodegenInfo {
        theory_ty,
        view_ty: subst_view_ty,
        fields_fn: subst_fields_fn,
        best_field,
        ctor_vars: view_ctor_vars,
    };
    (view_struct_def, methods, info)
}

fn codegen_aggregate_propagate(
    theory: &Theory,
    table_bit_index: &BTreeMap<crate::ids::RelationId, usize>,
) -> TokenStream {
    if theory.aggregates.is_empty() {
        return quote! {};
    }
    let mut blocks = TokenStream::new();
    for agg in &theory.aggregates {
        let src_rel = theory.relations[agg.source_rel]
            .as_ref()
            .expect("aggregate source relation must exist in LIR");
        let dst_rel = theory.relations[agg.target_rel]
            .as_ref()
            .expect("aggregate target relation must exist in LIR");
        let src_var = ident::rel_var(src_rel);
        let dst_var = ident::rel_var(dst_rel);
        let src_cols = src_rel.columns.enumerate().map(ident::column).collect_vec();

        let key_group_tys: Vec<TokenStream> = agg
            .key_cols
            .iter()
            .map(|&c| {
                let ty = &theory.types[src_rel.columns[c]];
                if ty.is_slotted() {
                    ident::type_raw_ty(ty)
                } else {
                    ident::type_ty(ty)
                }
            })
            .collect();
        let key_group_exprs: Vec<TokenStream> = agg
            .key_cols
            .iter()
            .map(|&c| {
                let col = ident::column(c);
                let ty = &theory.types[src_rel.columns[c]];
                if ty.is_slotted() {
                    quote! { #col.id }
                } else {
                    quote! { #col }
                }
            })
            .collect();
        let key_unpacked: Vec<syn::Ident> = (0..agg.key_cols.len())
            .map(|i| format_ident!("__ak_{i}"))
            .collect();
        let key_reconstructed: Vec<TokenStream> = agg
            .key_cols
            .iter()
            .enumerate()
            .map(|(i, &c)| {
                let kv = &key_unpacked[i];
                let ty = &theory.types[src_rel.columns[c]];
                if ty.is_slotted() {
                    let uf = ident::type_uf(ty);
                    quote! { runtime::Applied::new(#kv, self.uf.#uf.live_slots(#kv)) }
                } else {
                    quote! { #kv }
                }
            })
            .collect();

        let build_rows = match &agg.op {
            crate::lir::AggregateOp::Count => quote! {
                let mut __groups: std::collections::BTreeMap<(#(#key_group_tys,)*), i64> =
                    std::collections::BTreeMap::new();
                for (#(#src_cols,)*) in self.#src_var.iter_all() {
                    *__groups.entry((#(#key_group_exprs,)*)).or_insert(0i64) += 1i64;
                }
                let mut __agg_rows = Vec::with_capacity(__groups.len());
                for ((#(#key_unpacked,)*), __val) in __groups {
                    __agg_rows.push((#(#key_reconstructed,)* __val,));
                }
            },
            crate::lir::AggregateOp::Sum(val_col) => {
                let val_ty_data = &theory.types[src_rel.columns[*val_col]];
                let val_ty = ident::type_ty(val_ty_data);
                let val_id = ident::column(*val_col);
                let update_stmt = if val_ty_data.name == "f64" {
                    quote! {
                        __groups
                            .entry((#(#key_group_exprs,)*))
                            .and_modify(|e| *e = OrdF64(e.0 + #val_id.0))
                            .or_insert(#val_id);
                    }
                } else {
                    quote! {
                        *__groups.entry((#(#key_group_exprs,)*)).or_insert(0i64) += #val_id;
                    }
                };
                quote! {
                    let mut __groups: std::collections::BTreeMap<(#(#key_group_tys,)*), #val_ty> =
                        std::collections::BTreeMap::new();
                    for (#(#src_cols,)*) in self.#src_var.iter_all() {
                        #update_stmt
                    }
                    let mut __agg_rows = Vec::with_capacity(__groups.len());
                    for ((#(#key_unpacked,)*), __val) in __groups {
                        __agg_rows.push((#(#key_reconstructed,)* __val,));
                    }
                }
            }
            crate::lir::AggregateOp::Min(val_col) => {
                let val_ty = ident::type_ty(&theory.types[src_rel.columns[*val_col]]);
                let val_id = ident::column(*val_col);
                quote! {
                    let mut __groups: std::collections::BTreeMap<(#(#key_group_tys,)*), #val_ty> =
                        std::collections::BTreeMap::new();
                    for (#(#src_cols,)*) in self.#src_var.iter_all() {
                        __groups
                            .entry((#(#key_group_exprs,)*))
                            .and_modify(|e| { if #val_id < *e { *e = #val_id; } })
                            .or_insert(#val_id);
                    }
                    let mut __agg_rows = Vec::with_capacity(__groups.len());
                    for ((#(#key_unpacked,)*), __val) in __groups {
                        __agg_rows.push((#(#key_reconstructed,)* __val,));
                    }
                }
            }
            crate::lir::AggregateOp::Max(val_col) => {
                let val_ty = ident::type_ty(&theory.types[src_rel.columns[*val_col]]);
                let val_id = ident::column(*val_col);
                quote! {
                    let mut __groups: std::collections::BTreeMap<(#(#key_group_tys,)*), #val_ty> =
                        std::collections::BTreeMap::new();
                    for (#(#src_cols,)*) in self.#src_var.iter_all() {
                        __groups
                            .entry((#(#key_group_exprs,)*))
                            .and_modify(|e| { if #val_id > *e { *e = #val_id; } })
                            .or_insert(#val_id);
                    }
                    let mut __agg_rows = Vec::with_capacity(__groups.len());
                    for ((#(#key_unpacked,)*), __val) in __groups {
                        __agg_rows.push((#(#key_reconstructed,)* __val,));
                    }
                }
            }
            crate::lir::AggregateOp::TopK {
                item_cols,
                score_cols,
                k,
                min_score,
                ascending,
            } => {
                use heck::ToSnakeCase as _;
                let agg_snake = dst_rel.name.to_snake_case();
                let limit_field = format_ident!("agg_limit_{agg_snake}");
                let min_score_field = format_ident!("agg_min_score_{agg_snake}");
                let item_group_tys: Vec<TokenStream> = item_cols
                    .iter()
                    .map(|&c| {
                        let ty = &theory.types[src_rel.columns[c]];
                        if ty.is_slotted() {
                            ident::type_raw_ty(ty)
                        } else {
                            ident::type_ty(ty)
                        }
                    })
                    .collect();
                let item_extracts: Vec<TokenStream> = item_cols
                    .iter()
                    .map(|&c| {
                        let id = ident::column(c);
                        let ty = &theory.types[src_rel.columns[c]];
                        if ty.is_slotted() {
                            quote! { #id.id }
                        } else {
                            quote! { #id }
                        }
                    })
                    .collect();
                let item_unpacked: Vec<syn::Ident> = (0..item_cols.len())
                    .map(|i| format_ident!("__ai_{i}"))
                    .collect();
                let item_reconstructs: Vec<TokenStream> = item_cols
                    .iter()
                    .enumerate()
                    .map(|(i, &c)| {
                        let iv = &item_unpacked[i];
                        let ty = &theory.types[src_rel.columns[c]];
                        if ty.is_slotted() {
                            let uf = ident::type_uf(ty);
                            quote! { runtime::Applied::new(#iv, self.uf.#uf.live_slots(#iv)) }
                        } else {
                            quote! { #iv }
                        }
                    })
                    .collect();
                let score_tys: Vec<TokenStream> = score_cols
                    .iter()
                    .map(|&c| ident::type_ty(&theory.types[src_rel.columns[c]]))
                    .collect();
                let score_ids: Vec<syn::Ident> =
                    score_cols.iter().copied().map(ident::column).collect();
                let first_score_id = &score_ids[0];
                let first_score_is_i64 = theory.types[src_rel.columns[score_cols[0]]].name == "i64";
                let min_filter = if first_score_is_i64 {
                    let default_min = match min_score {
                        Some(m) => quote! { Some(#m) },
                        None => quote! { None },
                    };
                    quote! {
                        if let Some(__min_s) = self.#min_score_field.unwrap_or(#default_min) {
                            if #first_score_id < __min_s {
                                continue;
                            }
                        }
                    }
                } else {
                    quote! {}
                };
                let cmp_expr = if *ascending {
                    quote! { a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)) }
                } else {
                    quote! { b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)) }
                };
                quote! {
                    let __k_limit = self.#limit_field.unwrap_or(#k);
                    let mut __groups: std::collections::BTreeMap<
                        (#(#key_group_tys,)*),
                        Vec<((#(#score_tys,)*), (#(#item_group_tys,)*))>
                    > = std::collections::BTreeMap::new();
                    for (#(#src_cols,)*) in self.#src_var.iter_all() {
                        #min_filter
                        __groups
                            .entry((#(#key_group_exprs,)*))
                            .or_default()
                            .push(((#(#score_ids,)*), (#(#item_extracts,)*)));
                    }
                    let mut __agg_rows = Vec::new();
                    for ((#(#key_unpacked,)*), mut __cands) in __groups {
                        __cands.sort_unstable_by(|a, b| #cmp_expr);
                        let mut __taken: Vec<(#(#item_group_tys,)*)> = Vec::with_capacity(__k_limit);
                        for (_, __item) in __cands {
                            if __taken.len() >= __k_limit {
                                break;
                            }
                            if !__taken.contains(&__item) {
                                __taken.push(__item);
                                let (#(#item_unpacked,)*) = __item;
                                __agg_rows.push((#(#key_reconstructed,)* #(#item_reconstructs,)*));
                            }
                        }
                    }
                }
            }
        };

        let dst_bit_idx = table_bit_index[&agg.target_rel];
        let dst_w = dst_bit_idx / 64;
        let dst_bit = 1u64 << (dst_bit_idx % 64);
        let force_check = if matches!(agg.op, crate::lir::AggregateOp::TopK { .. }) {
            use heck::ToSnakeCase as _;
            let agg_snake = dst_rel.name.to_snake_case();
            let force_field = format_ident!("agg_force_sync_{agg_snake}");
            quote! {
                let __forced = std::mem::take(&mut self.#force_field);
                if self.#src_var.changed_last_tick() || __forced {
                    #build_rows
                    if self.#dst_var.sync_aggregate_rows(__agg_rows, self.latest_timestamp) {
                        self.populated_mask[#dst_w] |= #dst_bit;
                        self.needs_clear_mask[#dst_w] |= #dst_bit;
                        __agg_any_changed = true;
                    }
                }
            }
        } else {
            quote! {
                if self.#src_var.changed_last_tick() {
                    #build_rows
                    if self.#dst_var.sync_aggregate_rows(__agg_rows, self.latest_timestamp) {
                        self.populated_mask[#dst_w] |= #dst_bit;
                        self.needs_clear_mask[#dst_w] |= #dst_bit;
                        __agg_any_changed = true;
                    }
                }
            }
        };

        blocks.extend(force_check);
    }

    quote! {
        let mut __agg_any_changed = false;
        #blocks
        changed |= __agg_any_changed;
    }
}

pub(crate) fn codegen(theory: &Theory) -> TokenStream {
    let has_slotted = theory.types.iter().any(|t| t.is_slotted());
    let (uf_ident, uf_raw_ty, uf_col_ty, uf_ty_names, uf_is_slotted) = theory
        .types
        .iter()
        .filter_map(|type_| match type_.kind {
            TypeKind::Primitive { .. } => None,
            TypeKind::Symbolic => Some((
                ident::type_uf(type_),
                ident::type_raw_ty(type_),
                ident::type_ty(type_),
                type_.name,
                false,
            )),
            TypeKind::Slotted => Some((
                ident::type_uf(type_),
                ident::type_raw_ty(type_),
                ident::type_ty(type_),
                type_.name,
                true,
            )),
        })
        .collect_vecs();

    let has_ctx = theory.context_ty.is_some();
    let ctx_param_decl: TokenStream = match theory.context_ty {
        Some(path) => {
            let ty: TokenStream = path.parse().unwrap();
            quote! { , ctx: &mut #ty }
        }
        None => quote! {},
    };
    let ctx_param_sole: TokenStream = match theory.context_ty {
        Some(path) => {
            let ty: TokenStream = path.parse().unwrap();
            quote! { ctx: &mut #ty }
        }
        None => quote! {},
    };
    let ctx_arg_pass: TokenStream = if has_ctx {
        quote! { , ctx }
    } else {
        quote! {}
    };
    let ctx_arg_sole: TokenStream = if has_ctx {
        quote! { ctx }
    } else {
        quote! {}
    };
    let ctx_local_bind: TokenStream = if has_ctx {
        quote! {}
    } else {
        quote! { let mut _unit_ctx = (); let ctx = &mut _unit_ctx; }
    };

    let (global_variable_fields, global_variables_map, theory_initial) =
        codegen_globals_and_initial(theory, &ctx_arg_sole);

    let relations = theory
        .relations
        .iter()
        .filter_map(|rel| Some(codegen_relation(rel.as_ref()?, theory)))
        .collect_vec();

    let best_direct = build_best_direct_map(theory);
    let mut subst_best_views: Vec<TokenStream> = Vec::new();
    let mut subst_best_methods_by_sort: BTreeMap<TypeId, TokenStream> = BTreeMap::new();
    let mut subst_best_info: BTreeMap<TypeId, query::SubstBestCodegenInfo> = BTreeMap::new();
    for spec in &theory.best_enodes {
        let (view_def, methods_tok, info) = codegen_subst_best_method(theory, spec);
        subst_best_views.push(view_def);
        subst_best_methods_by_sort.insert(spec.sort, methods_tok);
        subst_best_info.insert(spec.sort, info);
    }

    let theory_ty = ident::theory_ty(theory);
    let default_split_tries = split_large_tries(&theory.rule_tries, MAX_BRANCH_TRIE_SIZE);
    let named_split_tries: Vec<Vec<crate::lir::RuleTrie>> = theory
        .named_rulesets
        .iter()
        .map(|plan| split_large_tries(&plan.rule_tries, MAX_BRANCH_TRIE_SIZE))
        .collect();
    let total_branch_helpers =
        default_split_tries.len() + named_split_tries.iter().map(Vec::len).sum::<usize>();
    let shard_cgus = total_branch_helpers >= NUM_CGU_SHARDS;
    let self_ident = format_ident!("__oatlog_self");
    let mut cgu_shard_fns: Vec<Vec<TokenStream>> = vec![Vec::new(); NUM_CGU_SHARDS];
    let mut next_shard: usize = 0;
    let mut inline_theory_methods: Vec<TokenStream> = Vec::new();

    let default_custom_calls =
        codegen_custom_rule_calls(&theory.default_custom_rules, theory, &ctx_arg_pass);
    let default_ruleset_early_skip_cond = combine_trigger_with_custom(
        trigger_condition(
            &theory.rule_tries,
            &theory.rule_variables,
            theory,
            &global_variables_map,
            &best_direct,
        ),
        theory.rule_tries.is_empty(),
        &theory.default_custom_rules,
        theory,
    );
    let default_ruleset_early_skip = default_ruleset_early_skip_cond.as_ref().map_or_else(
        || quote! {},
        |cond| {
            quote! {
                if !(#cond) {
                    self.last_run = self.latest_timestamp;
                    return self.canonicalize(#ctx_arg_sole);
                }
            }
        },
    );
    let default_ruleset_capped_early_skip = default_ruleset_early_skip_cond.as_ref().map_or_else(
        || quote! {},
        |cond| {
            quote! {
                if !(#cond) {
                    self.last_run = self.latest_timestamp;
                    return (self.canonicalize(#ctx_arg_sole), false);
                }
            }
        },
    );

    let rule_helper_calls: Vec<TokenStream> = default_split_tries
        .iter()
        .enumerate()
        .map(|(idx, trie)| {
            let body = query::CodegenRuleTrieCtx {
                types: &theory.types,
                relations: &theory.relations,
                variables: &theory.rule_variables,

                variables_bound: &mut theory.rule_variables.new_same_size(),
                variable_bindings: Vec::new(),
                global_variable_types: &theory.global_variable_types,
                global_idx: &global_variables_map,
                best_direct: &best_direct,
                subst_best: &subst_best_info,
                budgeted: false,
                check_cap: true,
            }
            .codegen(trie);
            let helper = format_ident!("apply_rules_branch_{idx}");
            let branch_deferred = deferred_index_calls(
                std::slice::from_ref(trie),
                &theory.relations,
                &best_direct,
            );
            let invoke = if shard_cgus {
                let shard = next_shard % NUM_CGU_SHARDS;
                next_shard += 1;
                let shard_mod = ident::cgu_shard(theory, shard);
                let free_body = replace_self_ident(body, &self_ident);
                cgu_shard_fns[shard].push(quote! {
                    #[allow(unused_variables, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)]
                    #[inline(never)]
                    pub(super) fn #helper(#self_ident: &mut #theory_ty, since: TimeStamp #ctx_param_decl) {
                        #free_body
                    }
                });
                quote! { #shard_mod::#helper(self, since #ctx_arg_pass); }
            } else {
                inline_theory_methods.push(quote! {
                    #[allow(unused_variables, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)]
                    #[inline(never)]
                    fn #helper(&mut self, since: TimeStamp #ctx_param_decl) {
                        #body
                    }
                });
                quote! { self.#helper(since #ctx_arg_pass); }
            };
            let cap_guard = quote! {
                if self.match_cap != 0 && self.match_count > self.match_cap {
                    return;
                }
            };
            match trigger_condition(
                std::slice::from_ref(trie),
                &theory.rule_variables,
                theory,
                &global_variables_map,
                &best_direct,
            ) {
                Some(cond) => quote! {
                    #cap_guard
                    if #cond {
                        #(#branch_deferred)*
                        #invoke
                    }
                },
                None => quote! {
                    #cap_guard
                    #(#branch_deferred)*
                    #invoke
                },
            }
        })
        .collect();

    let rule_budgeted_calls: Vec<TokenStream> = if theory.emit_budget {
        default_split_tries
            .iter()
            .enumerate()
            .map(|(idx, trie)| {
                let body = query::CodegenRuleTrieCtx {
                    types: &theory.types,
                    relations: &theory.relations,
                    variables: &theory.rule_variables,

                    variables_bound: &mut theory.rule_variables.new_same_size(),
                    variable_bindings: Vec::new(),
                    global_variable_types: &theory.global_variable_types,
                    global_idx: &global_variables_map,
                    best_direct: &best_direct,
                    subst_best: &subst_best_info,
                    budgeted: true,
                    check_cap: false,
                }
                .codegen(trie);
                let helper = format_ident!("apply_rules_budgeted_branch_{idx}");
                if shard_cgus {
                    let shard = next_shard % NUM_CGU_SHARDS;
                    next_shard += 1;
                    let shard_mod = ident::cgu_shard(theory, shard);
                    let free_body = replace_self_ident(body, &self_ident);
                    cgu_shard_fns[shard].push(quote! {
                        #[allow(unused_variables, unused_labels, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)]
                        #[inline(never)]
                        pub(super) fn #helper(
                            #self_ident: &mut #theory_ty,
                            since: TimeStamp,
                            __budget: &mut MatchBudget,
                            mut __stats: Option<&mut TheoryStats>
                            #ctx_param_decl
                        ) -> bool {
                            'oatlog_apply: {
                                #free_body
                                return true;
                            }
                            false
                        }
                    });
                    quote! {
                        if !#shard_mod::#helper(self, since, __budget, __stats.as_deref_mut() #ctx_arg_pass) {
                            return;
                        }
                    }
                } else {
                    inline_theory_methods.push(quote! {
                        #[allow(unused_variables, unused_labels, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)]
                        #[inline(never)]
                        fn #helper(
                            &mut self,
                            since: TimeStamp,
                            __budget: &mut MatchBudget,
                            mut __stats: Option<&mut TheoryStats>
                            #ctx_param_decl
                        ) -> bool {
                            'oatlog_apply: {
                                #body
                                return true;
                            }
                            false
                        }
                    });
                    quote! {
                        if !self.#helper(since, __budget, __stats.as_deref_mut() #ctx_arg_pass) {
                            return;
                        }
                    }
                }
            })
            .collect()
    } else {
        Vec::new()
    };

    let (named_ruleset_fields, named_ruleset_methods, named_ruleset_last_run_fields): (
        Vec<TokenStream>,
        Vec<TokenStream>,
        Vec<syn::Ident>,
    ) = theory
        .named_rulesets
        .iter()
        .zip(&named_split_tries)
        .map(|(plan, split_tries)| {
            let last_run_field = ident::ruleset_last_run(plan.name);
            let step_fn = ident::ruleset_step(plan.name);
            let step_capped_fn = format_ident!("{step_fn}_capped");
            let sync_fn = ident::ruleset_sync(plan.name);
            let apply_fn = ident::ruleset_apply(plan.name);
            let ruleset_name = plan.name;
            let custom_calls =
                codegen_custom_rule_calls(&plan.custom_rules, theory, &ctx_arg_pass);
            let ruleset_early_skip_cond = combine_trigger_with_custom(
                trigger_condition(
                    &plan.rule_tries,
                    &plan.rule_variables,
                    theory,
                    &global_variables_map,
                    &best_direct,
                ),
                plan.rule_tries.is_empty(),
                &plan.custom_rules,
                theory,
            );
            let ruleset_early_skip = ruleset_early_skip_cond.as_ref().map_or_else(
                || quote! {},
                |cond| {
                    quote! {
                        if !(#cond) {
                            self.#last_run_field = self.latest_timestamp;
                            return self.canonicalize(#ctx_arg_sole);
                        }
                    }
                },
            );
            let ruleset_capped_early_skip = ruleset_early_skip_cond.as_ref().map_or_else(
                || quote! {},
                |cond| {
                    quote! {
                        if !(#cond) {
                            self.#last_run_field = self.latest_timestamp;
                            return (self.canonicalize(#ctx_arg_sole), false);
                        }
                    }
                },
            );
            let branch_calls: Vec<TokenStream> = split_tries
                .iter()
                .enumerate()
                .map(|(idx, trie)| {
                    let body = query::CodegenRuleTrieCtx {
                        types: &theory.types,
                        relations: &theory.relations,
                        variables: &plan.rule_variables,

                        variables_bound: &mut plan.rule_variables.new_same_size(),
                        variable_bindings: Vec::new(),
                        global_variable_types: &theory.global_variable_types,
                        global_idx: &global_variables_map,
                        best_direct: &best_direct,
                        subst_best: &subst_best_info,
                        budgeted: false,
                        check_cap: true,
                    }
                    .codegen(trie);
                    let helper = format_ident!("{apply_fn}_branch_{idx}");
                    let branch_deferred = deferred_index_calls(
                        std::slice::from_ref(trie),
                        &theory.relations,
                        &best_direct,
                    );
                    let invoke = if shard_cgus {
                        let shard = next_shard % NUM_CGU_SHARDS;
                        next_shard += 1;
                        let shard_mod = ident::cgu_shard(theory, shard);
                        let free_body = replace_self_ident(body, &self_ident);
                        cgu_shard_fns[shard].push(quote! {
                            #[allow(unused_variables, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)]
                            #[inline(never)]
                            pub(super) fn #helper(#self_ident: &mut #theory_ty, since: TimeStamp #ctx_param_decl) {
                                #free_body
                            }
                        });
                        quote! { #shard_mod::#helper(self, since #ctx_arg_pass); }
                    } else {
                        inline_theory_methods.push(quote! {
                            #[allow(unused_variables, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)]
                            #[inline(never)]
                            fn #helper(&mut self, since: TimeStamp #ctx_param_decl) {
                                #body
                            }
                        });
                        quote! { self.#helper(since #ctx_arg_pass); }
                    };
                    let cap_guard = quote! {
                        if self.match_cap != 0 && self.match_count > self.match_cap {
                            return;
                        }
                    };
                    match trigger_condition(
                        std::slice::from_ref(trie),
                        &plan.rule_variables,
                        theory,
                        &global_variables_map,
                        &best_direct,
                    ) {
                        Some(cond) => quote! {
                            #cap_guard
                            if #cond {
                                #(#branch_deferred)*
                                #invoke
                            }
                        },
                        None => quote! {
                            #cap_guard
                            #(#branch_deferred)*
                            #invoke
                        },
                    }
                })
                .collect();
            let budgeted_methods_block = if theory.emit_budget {
                let step_stats_fn = ident::ruleset_step_stats(plan.name);
                let run_budget_fn = ident::ruleset_run_budget(plan.name);
                let apply_budgeted_fn = ident::ruleset_apply_budgeted(plan.name);
                let b_calls: Vec<TokenStream> = split_tries
                    .iter()
                    .enumerate()
                    .map(|(idx, trie)| {
                        let body = query::CodegenRuleTrieCtx {
                            types: &theory.types,
                            relations: &theory.relations,
                            variables: &plan.rule_variables,

                            variables_bound: &mut plan.rule_variables.new_same_size(),
                            variable_bindings: Vec::new(),
                            global_variable_types: &theory.global_variable_types,
                            global_idx: &global_variables_map,
                            best_direct: &best_direct,
                            subst_best: &subst_best_info,
                            budgeted: true,
                            check_cap: false,
                        }
                        .codegen(trie);
                        let helper = format_ident!("{apply_budgeted_fn}_branch_{idx}");
                        if shard_cgus {
                            let shard = next_shard % NUM_CGU_SHARDS;
                            next_shard += 1;
                            let shard_mod = ident::cgu_shard(theory, shard);
                            let free_body = replace_self_ident(body, &self_ident);
                            cgu_shard_fns[shard].push(quote! {
                                #[allow(unused_variables, unused_labels, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)]
                                #[inline(never)]
                                pub(super) fn #helper(
                                    #self_ident: &mut #theory_ty,
                                    since: TimeStamp,
                                    __budget: &mut MatchBudget,
                                    mut __stats: Option<&mut TheoryStats>
                                    #ctx_param_decl
                                ) -> bool {
                                    'oatlog_apply: {
                                        #free_body
                                        return true;
                                    }
                                    false
                                }
                            });
                            quote! {
                                if !#shard_mod::#helper(self, since, __budget, __stats.as_deref_mut() #ctx_arg_pass) {
                                    return;
                                }
                            }
                        } else {
                            inline_theory_methods.push(quote! {
                                #[allow(unused_variables, unused_labels, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)]
                                #[inline(never)]
                                fn #helper(
                                    &mut self,
                                    since: TimeStamp,
                                    __budget: &mut MatchBudget,
                                    mut __stats: Option<&mut TheoryStats>
                                    #ctx_param_decl
                                ) -> bool {
                                    'oatlog_apply: {
                                        #body
                                        return true;
                                    }
                                    false
                                }
                            });
                            quote! {
                                if !self.#helper(since, __budget, __stats.as_deref_mut() #ctx_arg_pass) {
                                    return;
                                }
                            }
                        }
                    })
                    .collect();
                let deferred_calls =
                    deferred_index_calls(&plan.rule_tries, &theory.relations, &best_direct);
                quote! {
                    #[allow(unreachable_pub)]
                    #[inline(never)]
                    pub fn #step_stats_fn(&mut self, stats: &mut TheoryStats #ctx_param_decl) -> bool {
                        let since = self.#last_run_field;
                        self.#last_run_field = self.latest_timestamp;
                        #(#deferred_calls)*
                        let mut budget = MatchBudget::unlimited();
                        let t0 = std::time::Instant::now();
                        self.#apply_budgeted_fn(since, &mut budget, Some(stats) #ctx_arg_pass);
                        stats.apply_time += t0.elapsed();
                        let t1 = std::time::Instant::now();
                        let changed = self.canonicalize(#ctx_arg_sole);
                        stats.canonicalize_time += t1.elapsed();
                        stats.steps += 1;
                        changed
                    }
                    #[allow(unreachable_pub)]
                    #[inline(never)]
                    pub fn #run_budget_fn(&mut self, budget: &RunBudget #ctx_param_decl) -> RunReport {
                        let start = std::time::Instant::now();
                        let mut match_budget = MatchBudget::from_budget(budget, start);
                        let mut stats = TheoryStats::new();
                        loop {
                            if let Some(max_steps) = budget.max_steps {
                                if stats.steps >= max_steps {
                                    return RunReport { stop_reason: StopReason::StepLimit, stats };
                                }
                            }
                            if let Some(max_nodes) = budget.max_nodes {
                                if self.get_total_relation_entry_count() >= max_nodes {
                                    return RunReport { stop_reason: StopReason::NodeLimit, stats };
                                }
                            }
                            if let Some(timeout) = budget.timeout {
                                if start.elapsed() >= timeout {
                                    return RunReport { stop_reason: StopReason::Timeout, stats };
                                }
                            }
                            let since = self.#last_run_field;
                            self.#last_run_field = self.latest_timestamp;
                            #(#deferred_calls)*
                            let t0 = std::time::Instant::now();
                            self.#apply_budgeted_fn(since, &mut match_budget, Some(&mut stats) #ctx_arg_pass);
                            stats.apply_time += t0.elapsed();
                            let t1 = std::time::Instant::now();
                            let changed = self.canonicalize(#ctx_arg_sole);
                            stats.canonicalize_time += t1.elapsed();
                            stats.steps += 1;
                            if let Some(reason) = match_budget.stopped {
                                return RunReport { stop_reason: reason, stats };
                            }
                            if !changed {
                                return RunReport { stop_reason: StopReason::Saturated, stats };
                            }
                        }
                    }
                    #[allow(unreachable_pub, unused_variables, unused_mut, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)]
                    #[inline(never)]
                    pub fn #apply_budgeted_fn(
                        &mut self,
                        since: TimeStamp,
                        __budget: &mut MatchBudget,
                        mut __stats: Option<&mut TheoryStats>
                        #ctx_param_decl
                    ) {
                        #(#b_calls)*
                        #(#custom_calls)*
                    }
                }
            } else {
                quote! {}
            };

            let field = quote! { #last_run_field: TimeStamp, };
            let methods = quote! {
                #[allow(unreachable_pub)]
                pub fn #sync_fn(&mut self) {
                    self.#last_run_field = self.latest_timestamp;
                }
                #[allow(unreachable_pub)]
                pub fn #step_fn(&mut self #ctx_param_decl) -> bool {
                    if runtime::STATS_ENABLED {
                        *self.stats.ruleset_steps.entry(#ruleset_name).or_insert(0) += 1;
                    }
                    let since = self.#last_run_field;
                    #ruleset_early_skip
                    self.#last_run_field = self.latest_timestamp;
                    let __t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
                    self.#apply_fn(since #ctx_arg_pass);
                    if let Some(__t0) = __t0 {
                        let __dt = __t0.elapsed();
                        self.stats.apply_time += __dt;
                        *self.stats.ruleset_apply_time.entry(#ruleset_name).or_default() += __dt;
                    }
                    self.canonicalize(#ctx_arg_sole)
                }
                #[allow(unreachable_pub)]
                pub fn #step_capped_fn(&mut self, max_matches: usize #ctx_param_decl) -> (bool, bool) {
                    if runtime::STATS_ENABLED {
                        *self.stats.ruleset_steps.entry(#ruleset_name).or_insert(0) += 1;
                    }
                    let since = self.#last_run_field;
                    #ruleset_capped_early_skip
                    self.#last_run_field = self.latest_timestamp;
                    self.match_cap = max_matches;
                    self.match_count = 0;
                    let __t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
                    self.#apply_fn(since #ctx_arg_pass);
                    if let Some(__t0) = __t0 {
                        let __dt = __t0.elapsed();
                        self.stats.apply_time += __dt;
                        *self.stats.ruleset_apply_time.entry(#ruleset_name).or_default() += __dt;
                    }
                    let hit_cap = max_matches != 0 && self.match_count > max_matches;
                    self.match_cap = 0;
                    self.match_count = 0;
                    let changed = self.canonicalize(#ctx_arg_sole);
                    (changed, hit_cap)
                }
                #[allow(unreachable_pub, unused_variables, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)]
                #[inline(never)]
                pub fn #apply_fn(&mut self, since: TimeStamp #ctx_param_decl) {
                    #(#branch_calls)*
                    #(#custom_calls)*
                }
                #budgeted_methods_block
            };
            (field, methods, last_run_field)
        })
        .collect_vecs();

    let check_methods: Vec<TokenStream> = theory
        .check_plans
        .iter()
        .enumerate()
        .map(|(check_id, plan)| {
            let check_fn = ident::check_fn(check_id);
            if plan.rule_tries.is_empty() {
                return quote! {
                    #[allow(unreachable_pub, unused_variables)]
                    pub fn #check_fn(&mut self #ctx_param_decl) -> bool {
                        true
                    }
                };
            }
            let contents: TokenStream = plan
                .rule_tries
                .iter()
                .map(|trie| {
                    query::CodegenRuleTrieCtx {
                        types: &theory.types,
                        relations: &theory.relations,
                        variables: &plan.rule_variables,
                        variables_bound: &mut plan.rule_variables.new_same_size(),
                        variable_bindings: Vec::new(),
                        global_variable_types: &theory.global_variable_types,
                        global_idx: &global_variables_map,
                        best_direct: &best_direct,
                        subst_best: &subst_best_info,
                        budgeted: false,
                        check_cap: false,
                    }
                    .codegen(trie)
                })
                .collect();
            let deferred_calls =
                deferred_index_calls(&plan.rule_tries, &theory.relations, &best_direct);
            quote! {
                #[allow(unreachable_pub, unused_variables, unused_labels, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)]
                pub fn #check_fn(&mut self #ctx_param_decl) -> bool {
                    #(#deferred_calls)*
                    let since = TimeStamp(0);
                    let mut __matched = false;
                    'oatlog_check: {
                        #contents
                    }
                    __matched
                }
            }
        })
        .collect();

    let table_rels: Vec<(usize, crate::ids::RelationId, &RelationData)> = theory
        .relations
        .iter_enumerate()
        .filter_map(|(rel_id, rel)| {
            let rel = rel.as_ref()?;
            matches!(rel.kind, RelationKind::Table { .. }).then_some((rel_id, rel))
        })
        .enumerate()
        .map(|(bit_idx, (rel_id, rel))| (bit_idx, rel_id, rel))
        .collect();
    let table_bit_index: BTreeMap<crate::ids::RelationId, usize> = table_rels
        .iter()
        .map(|&(bit_idx, rel_id, _)| (rel_id, bit_idx))
        .collect();
    let num_mask_words: usize = table_rels.len().div_ceil(64).max(1);

    let delta = {
        let mut delta_functions = Vec::new();
        let mut delta_fields = Vec::new();
        let mut delta_field_name = Vec::new();

        for &(bit_idx, _, rel) in &table_rels {
            let RelationKind::Table {
                index_to_info,
                can_subsume,
                can_delete,
                ..
            } = &rel.kind
            else {
                continue;
            };
            let mask_w = bit_idx / 64;
            let mask_bit = 1u64 << (bit_idx % 64);
            let field = ident::delta_row(rel);
            let relation_ty = ident::rel_ty(rel);
            let insert_ident = ident::delta_insert_row(rel);
            delta_functions.push(quote! {
                #[inline]
                pub fn #insert_ident(&mut self, x: <#relation_ty as Relation>::Row) {
                    self.#field.push(x);
                    self.insert_mask[#mask_w] |= #mask_bit;
                }
            });
            delta_fields.push(quote! { #field : Vec<<#relation_ty as Relation>::Row>, });
            delta_field_name.push(field);

            if *can_subsume {
                let key_ty = index_to_info
                    .iter()
                    .find_map(|info| match info {
                        IndexInfo::Fd { key_columns, .. } => Some(
                            key_columns
                                .iter()
                                .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]))
                                .collect_vec(),
                        ),
                        IndexInfo::NonFd { .. } => None,
                    })
                    .expect("subsumable table must have an FD index");
                let s_field = ident::delta_subsume_field(rel);
                let s_fn = ident::delta_subsume_row(rel);
                delta_functions.push(quote! {
                    #[inline]
                    pub fn #s_fn(&mut self, x: (#(#key_ty,)*)) {
                        self.#s_field.push(x);
                        self.subsume_mask[#mask_w] |= #mask_bit;
                    }
                });
                delta_fields.push(quote! { #s_field : Vec<(#(#key_ty,)*)>, });
                delta_field_name.push(s_field);
            }

            if *can_delete {
                let key_ty = index_to_info
                    .iter()
                    .find_map(|info| match info {
                        IndexInfo::Fd { key_columns, .. } => Some(
                            key_columns
                                .iter()
                                .map(|&col| ident::type_ty(&theory.types[rel.columns[col]]))
                                .collect_vec(),
                        ),
                        IndexInfo::NonFd { .. } => None,
                    })
                    .unwrap_or_else(|| {
                        rel.columns
                            .iter()
                            .map(|ty| ident::type_ty(&theory.types[ty]))
                            .collect_vec()
                    });
                let d_field = ident::delta_delete_field(rel);
                let d_fn = ident::delta_delete_row(rel);
                delta_functions.push(quote! {
                    #[inline]
                    pub fn #d_fn(&mut self, x: (#(#key_ty,)*)) {
                        self.#d_field.push(x);
                        self.delete_mask[#mask_w] |= #mask_bit;
                    }
                });
                delta_fields.push(quote! { #d_field : Vec<(#(#key_ty,)*)>, });
                delta_field_name.push(d_field);
            }
        }

        let theory_delta_ty = ident::theory_delta_ty(theory);
        let serde_attr = serde_derive();

        quote! {
            #[allow(unreachable_pub, unnameable_types)]
            #[derive(Clone, Debug, Default)]
            #serde_attr
            pub struct #theory_delta_ty {
                insert_mask: [u64; #num_mask_words],
                subsume_mask: [u64; #num_mask_words],
                delete_mask: [u64; #num_mask_words],
                #(#delta_fields)*
            }
            #[allow(unreachable_pub)]
            impl #theory_delta_ty {
                fn new() -> Self { Self::default() }
                pub fn clear(&mut self) {
                    self.insert_mask = [0u64; #num_mask_words];
                    self.subsume_mask = [0u64; #num_mask_words];
                    self.delete_mask = [0u64; #num_mask_words];
                    #(self.#delta_field_name.clear();)*
                }
                #[inline]
                fn has_new_inserts(&self) -> bool {
                    self.insert_mask.iter().any(|&w| w != 0)
                        || self.subsume_mask.iter().any(|&w| w != 0)
                        || self.delete_mask.iter().any(|&w| w != 0)
                }
                #(#delta_functions)*
            }
        }
    };

    let init_strings: Vec<&str> = theory.interner.iter_strings().collect();

    let mut agg_limit_fields: Vec<TokenStream> = Vec::new();
    let mut agg_force_sync_idents: Vec<syn::Ident> = Vec::new();
    let mut agg_limit_resets: Vec<TokenStream> = Vec::new();
    let mut agg_limit_methods: Vec<TokenStream> = Vec::new();
    let mut agg_cp_field_decls: Vec<TokenStream> = Vec::new();
    let mut agg_cp_captures: Vec<TokenStream> = Vec::new();
    let mut agg_cp_restores: Vec<TokenStream> = Vec::new();
    for agg in &theory.aggregates {
        if let crate::lir::AggregateOp::TopK { score_cols, .. } = &agg.op {
            use heck::ToSnakeCase as _;
            let dst_rel = theory.relations[agg.target_rel].as_ref().unwrap();
            let src_rel = theory.relations[agg.source_rel].as_ref().unwrap();
            let agg_snake = dst_rel.name.to_snake_case();
            let limit_field = format_ident!("agg_limit_{agg_snake}");
            let min_score_field = format_ident!("agg_min_score_{agg_snake}");
            let force_field = format_ident!("agg_force_sync_{agg_snake}");
            let set_limit_fn = format_ident!("set_limit_{agg_snake}");
            let set_min_score_fn = format_ident!("set_min_score_{agg_snake}");
            let first_score_is_i64 = theory.types[src_rel.columns[score_cols[0]]].name == "i64";
            let serde_skip_local = serde_skip();
            let serde_default_attr = if cfg!(feature = "serde") {
                quote! { #[serde(default)] }
            } else {
                quote! {}
            };
            agg_limit_fields.push(quote! {
                #serde_default_attr
                #limit_field: Option<usize>,
                #serde_skip_local
                #force_field: bool,
            });
            agg_cp_field_decls.push(quote! {
                #limit_field: Option<usize>,
                #force_field: bool,
            });
            agg_cp_captures.push(quote! {
                #limit_field: self.#limit_field,
                #force_field: self.#force_field,
            });
            agg_cp_restores.push(quote! {
                self.#limit_field = cp.#limit_field;
                self.#force_field = cp.#force_field;
            });
            agg_limit_resets.push(quote! {
                self.#limit_field = None;
                self.#force_field = false;
            });
            agg_limit_methods.push(quote! {
                #[allow(dead_code, unreachable_pub)]
                pub fn #set_limit_fn(&mut self, k: usize) {
                    if self.#limit_field != Some(k) {
                        self.#limit_field = Some(k);
                        self.#force_field = true;
                    }
                }
            });
            if first_score_is_i64 {
                agg_limit_fields.push(quote! {
                    #serde_default_attr
                    #min_score_field: Option<Option<i64>>,
                });
                agg_cp_field_decls.push(quote! {
                    #min_score_field: Option<Option<i64>>,
                });
                agg_cp_captures.push(quote! {
                    #min_score_field: self.#min_score_field,
                });
                agg_cp_restores.push(quote! {
                    self.#min_score_field = cp.#min_score_field;
                });
                agg_limit_resets.push(quote! {
                    self.#min_score_field = None;
                });
                agg_limit_methods.push(quote! {
                    #[allow(dead_code, unreachable_pub)]
                    pub fn #set_min_score_fn(&mut self, min_score: Option<i64>) {
                        if self.#min_score_field != Some(min_score) {
                            self.#min_score_field = Some(min_score);
                            self.#force_field = true;
                        }
                    }
                });
            }
            agg_force_sync_idents.push(force_field);
        }
    }

    let mut best_enode_fields: Vec<TokenStream> = Vec::new();
    let mut best_needs_sync_idents: Vec<syn::Ident> = Vec::new();
    let mut best_enode_resets: Vec<TokenStream> = Vec::new();
    let mut best_enode_methods: Vec<TokenStream> = Vec::new();
    let mut best_cp_field_decls: Vec<TokenStream> = Vec::new();
    let mut best_cp_captures: Vec<TokenStream> = Vec::new();
    let mut best_cp_commits: Vec<TokenStream> = Vec::new();
    let mut best_cp_restores: Vec<TokenStream> = Vec::new();
    for spec in &theory.best_enodes {
        use heck::ToSnakeCase as _;
        let sort_ty_data = &theory.types[spec.sort];
        let sort_snake = sort_ty_data.name.to_snake_case();
        let sort_ty = ident::type_ty(sort_ty_data);
        let sort_raw_ty = ident::type_raw_ty(sort_ty_data);
        let sort_uf = ident::type_uf(sort_ty_data);
        let sort_enode_ty = ident::sort_enode_ty(sort_ty_data);
        let best_field = format_ident!("best_{sort_snake}");
        let skip_best_field = format_ident!("skip_best_{sort_snake}");
        let pause_best_field = format_ident!("pause_best_{sort_snake}");
        let best_needs_sync_field = format_ident!("best_{sort_snake}_needs_sync");
        best_needs_sync_idents.push(best_needs_sync_field.clone());
        let prev_ts_field = format_ident!("best_{sort_snake}_prev_ts");
        let uproot_cursor_field = format_ident!("best_{sort_snake}_uproot_cursor");
        let analysis_dirty_field = format_ident!("best_analysis_dirty_{sort_snake}");
        let best_undo_field = format_ident!("best_{sort_snake}_undo");
        let dirty_scratch = format_ident!("best_{sort_snake}_dirty");
        let touched_scratch = format_ident!("best_{sort_snake}_touched");
        let inv_scratch = format_ident!("best_{sort_snake}_inv");
        let child_buf_scratch = format_ident!("best_{sort_snake}_child_buf");
        let wl_gen_scratch = format_ident!("best_{sort_snake}_wl_gen");
        let gen_field = format_ident!("best_{sort_snake}_gen");
        let wl_scratch = format_ident!("best_{sort_snake}_wl");
        let uproots_scratch = format_ident!("best_{sort_snake}_uproots");
        let cp_len_field = format_ident!("best_{sort_snake}_len");
        let cp_undo_pos_field = format_ident!("best_{sort_snake}_undo_pos");
        let accessor_fn = format_ident!("best_{sort_snake}");
        let set_track_fn = format_ident!("set_track_best_{sort_snake}");
        let pause_fn = format_ident!("pause_best_{sort_snake}");
        let resume_fn = format_ident!("resume_best_{sort_snake}");
        let subst_method = subst_best_methods_by_sort
            .remove(&spec.sort)
            .expect("subst_best method pre-generated");
        let serde_skip_local = serde_skip();
        let find_root = if sort_ty_data.is_slotted() {
            quote! { self.uf.#sort_uf.find_root_imm(raw) }
        } else {
            quote! { self.uf.#sort_uf.find_imm(raw) }
        };
        let mut direct_log_fields = Vec::new();
        let mut direct_log_resets = Vec::new();
        let mut direct_log_cp_decls = Vec::new();
        let mut direct_log_cp_captures = Vec::new();
        let mut direct_log_cp_restores = Vec::new();
        for &(_, best_id) in &spec.best_rels {
            if let Some(binfo) = best_direct.get(&best_id)
                && !binfo.materialized
            {
                let log_field = &binfo.log_field;
                let cp_log_len = format_ident!("{log_field}_len");
                direct_log_fields.push(quote! {
                    #log_field: Vec<(TimeStamp, u32)>,
                });
                direct_log_resets.push(quote! {
                    self.#log_field.clear();
                });
                direct_log_cp_decls.push(quote! {
                    #cp_log_len: usize,
                });
                direct_log_cp_captures.push(quote! {
                    #cp_log_len: self.#log_field.len(),
                });
                direct_log_cp_restores.push(quote! {
                    self.#log_field.truncate(cp.#cp_log_len);
                });
            }
        }
        best_enode_fields.push(quote! {
            #best_field: Vec<Option<(u64, TimeStamp, #sort_ty, #sort_enode_ty)>>,
            #skip_best_field: bool,
            #pause_best_field: bool,
            #serde_skip_local
            #best_needs_sync_field: bool,
            #prev_ts_field: TimeStamp,
            #uproot_cursor_field: usize,
            #(#direct_log_fields)*
            #serde_skip_local
            #analysis_dirty_field: Vec<#sort_raw_ty>,
            #serde_skip_local
            #best_undo_field: Vec<(u32, Option<(u64, TimeStamp, #sort_ty, #sort_enode_ty)>)>,
            #serde_skip_local
            #dirty_scratch: Vec<u32>,
            #serde_skip_local
            #touched_scratch: runtime::HashMap<u32, Option<(TimeStamp, #sort_ty, #sort_enode_ty)>>,
            #serde_skip_local
            #inv_scratch: Vec<u32>,
            #serde_skip_local
            #child_buf_scratch: Vec<#sort_raw_ty>,
            #serde_skip_local
            #wl_gen_scratch: Vec<u32>,
            #serde_skip_local
            #gen_field: u32,
            #serde_skip_local
            #wl_scratch: std::collections::VecDeque<u32>,
            #serde_skip_local
            #uproots_scratch: Vec<u32>,
        });
        best_enode_resets.push(quote! {
            self.#best_field.clear();
            self.#pause_best_field = false;
            self.#best_needs_sync_field = false;
            self.#prev_ts_field = TimeStamp(0);
            self.#uproot_cursor_field = 0;
            #(#direct_log_resets)*
            self.#analysis_dirty_field.clear();
            self.#best_undo_field.clear();
            self.#dirty_scratch.clear();
            self.#touched_scratch.clear();
            self.#inv_scratch.clear();
            self.#child_buf_scratch.clear();
            self.#wl_gen_scratch.clear();
            self.#gen_field = 0;
            self.#wl_scratch.clear();
            self.#uproots_scratch.clear();
        });
        best_cp_field_decls.push(quote! {
            #cp_len_field: usize,
            #prev_ts_field: TimeStamp,
            #uproot_cursor_field: usize,
            #cp_undo_pos_field: usize,
            #(#direct_log_cp_decls)*
        });
        best_cp_captures.push(quote! {
            #cp_len_field: self.#best_field.len(),
            #prev_ts_field: self.#prev_ts_field,
            #uproot_cursor_field: self.#uproot_cursor_field,
            #cp_undo_pos_field: self.#best_undo_field.len(),
            #(#direct_log_cp_captures)*
        });
        best_cp_commits.push(quote! {
            self.#best_undo_field.clear();
        });
        best_cp_restores.push(quote! {
            for (__r, __old) in self.#best_undo_field.drain(cp.#cp_undo_pos_field..).rev() {
                if (__r as usize) < cp.#cp_len_field {
                    self.#best_field[__r as usize] = __old;
                }
            }
            self.#best_field.truncate(cp.#cp_len_field);
            self.#prev_ts_field = cp.#prev_ts_field;
            self.#uproot_cursor_field = cp.#uproot_cursor_field;
            #(#direct_log_cp_restores)*
            self.#analysis_dirty_field.clear();
        });
        best_enode_methods.push(quote! {
            #[allow(dead_code, unreachable_pub)]
            #[inline]
            pub fn #accessor_fn(&self, raw: #sort_raw_ty) -> Option<(u64, #sort_ty, #sort_enode_ty)> {
                let r = #find_root;
                self.#best_field
                    .get(r.0 as usize)
                    .copied()
                    .flatten()
                    .map(|(c, _, v, n)| (c, v, n))
            }
            #[allow(dead_code, unreachable_pub)]
            #[inline]
            pub fn #set_track_fn(&mut self, enabled: bool) {
                if self.#skip_best_field && enabled {
                    self.#prev_ts_field = TimeStamp(0);
                    self.#uproot_cursor_field = 0;
                    self.#best_field.clear();
                    #(#direct_log_resets)*
                    self.#best_needs_sync_field = true;
                }
                self.#skip_best_field = !enabled;
            }
            #[allow(dead_code, unreachable_pub)]
            #[inline]
            pub fn #pause_fn(&mut self) {
                self.#pause_best_field = true;
            }
            #[allow(dead_code, unreachable_pub)]
            #[inline]
            pub fn #resume_fn(&mut self) {
                if self.#pause_best_field {
                    self.#pause_best_field = false;
                    self.#best_needs_sync_field = true;
                }
            }
            #subst_method
        });
    }

    let canonicalize = {
        let relation_ident: Vec<_> = table_rels
            .iter()
            .map(|&(_, _, rel)| ident::rel_var(rel))
            .collect();

        let types_used_in_global_variables = theory
            .global_variable_types
            .iter()
            .copied()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .map(|ty| &theory.types[ty])
            .filter(|ty| ty.name != "unit")
            .collect_vec();
        let global_type_update_stmts: Vec<TokenStream> = types_used_in_global_variables
            .iter()
            .filter_map(|ty| {
                let field = ident::type_global(ty);
                let uf = ident::type_uf(ty);
                match ty.kind {
                    TypeKind::Symbolic => Some(quote! {
                        self.#field.update(&mut self.uf.#uf);
                    }),
                    TypeKind::Slotted => Some(quote! {
                        self.#field.update_with(|x| self.uf.#uf.find_applied(&mut self.uf.slots, x));
                    }),
                    TypeKind::Primitive { .. } => None,
                }
            })
            .collect();
        let global_type = types_used_in_global_variables
            .iter()
            .map(|ty| ident::type_global(ty))
            .collect_vec();

        let mut clear_new_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
        let mut subsume_raw_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
        let mut update_begin_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
        let mut update_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
        let mut fd_clear_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
        let mut subsume_deferred_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
        let mut delete_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
        let mut finalize_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];
        let mut has_new_arms: Vec<Vec<TokenStream>> = vec![Vec::new(); num_mask_words];

        let mut fd_rel_mask = vec![0u64; num_mask_words];
        let mut analysis_target_mask = vec![0u64; num_mask_words];
        let mut agg_src_mask = vec![0u64; num_mask_words];
        let mut sort_rel_masks: BTreeMap<TypeId, Vec<u64>> = BTreeMap::new();

        for &(bit_idx, _, rel) in &table_rels {
            let w = bit_idx / 64;
            let b = (bit_idx % 64) as u32;
            let bit = 1u64 << b;
            let rel_var = ident::rel_var(rel);
            let d_row = ident::delta_row(rel);
            let RelationKind::Table {
                index_to_info,
                can_subsume,
                can_delete,
                is_analysis_target,
                is_aggregate_target,
                is_aggregate_source,
                ..
            } = &rel.kind
            else {
                continue;
            };

            clear_new_arms[w].push(quote! { #b => self.#rel_var.clear_new(), });
            update_begin_arms[w].push(quote! {
                #b => self.#rel_var.update_begin(&mut self.delta.#d_row, &mut self.uf, ctx, self.latest_timestamp),
            });
            update_arms[w].push(quote! {
                #b => {
                    progress |= self.#rel_var.update(&mut self.delta.#d_row, &mut self.uf, ctx, self.latest_timestamp);
                }
            });
            finalize_arms[w].push(quote! {
                #b => self.#rel_var.update_finalize(&mut self.delta.#d_row, &mut self.uf, ctx, self.latest_timestamp),
            });
            has_new_arms[w].push(quote! {
                #b => {
                    changed |= self.#rel_var.has_new();
                }
            });

            if *can_subsume {
                let s_field = ident::delta_subsume_field(rel);
                subsume_raw_arms[w].push(quote! {
                    #b => self.#rel_var.apply_subsumes_raw(&mut self.delta.#s_field),
                });
                subsume_deferred_arms[w].push(quote! {
                    #b => self.#rel_var.apply_subsumes_deferred(&mut self.uf),
                });
            }
            if *can_delete {
                let d_field = ident::delta_delete_field(rel);
                delete_arms[w].push(quote! {
                    #b => {
                        any_deleted |= self.#rel_var.apply_deletes(&mut self.delta.#d_field, &mut self.uf);
                    }
                });
            }
            let has_fd = index_to_info
                .iter()
                .any(|info| matches!(info, IndexInfo::Fd { .. }));
            if has_fd {
                fd_rel_mask[w] |= bit;
                fd_clear_arms[w].push(quote! { #b => self.delta.#d_row.clear(), });
            }
            if *is_analysis_target {
                analysis_target_mask[w] |= bit;
            }
            if *is_aggregate_source {
                agg_src_mask[w] |= bit;
            }
            if !*is_aggregate_target {
                for &col_ty in rel.columns.iter() {
                    if theory.types[col_ty].is_eclass() {
                        sort_rel_masks
                            .entry(col_ty)
                            .or_insert_with(|| vec![0u64; num_mask_words])[w] |= bit;
                    }
                }
            }
        }

        let uf_sorts_with_masks: Vec<(syn::Ident, syn::Ident, Vec<u64>)> = theory
            .types
            .iter_enumerate()
            .filter_map(|(ty_id, ty)| {
                ty.is_eclass().then(|| {
                    let uf = ident::type_uf(ty);
                    let seen_var = format_ident!("__seen_uprooted_{}", ty_id.0);
                    let mask = sort_rel_masks
                        .get(&ty_id)
                        .cloned()
                        .unwrap_or_else(|| vec![0u64; num_mask_words]);
                    (uf, seen_var, mask)
                })
            })
            .collect();
        let seen_uprooted_inits: Vec<TokenStream> = uf_sorts_with_masks
            .iter()
            .map(|(_, seen_var, _)| quote! { let mut #seen_var: usize = 0; })
            .collect();
        let collect_iter_mask_stmts: Vec<TokenStream> = uf_sorts_with_masks
            .iter()
            .map(|(uf, seen_var, mask)| {
                let mask_lits: Vec<u64> = mask.clone();
                let or_words: Vec<TokenStream> = mask_lits
                    .iter()
                    .enumerate()
                    .filter(|&(_, &v)| v != 0)
                    .map(|(wi, &v)| quote! { __iter_mask[#wi] |= #v; })
                    .collect();
                quote! {
                    {
                        let __cur_u = self.uf.#uf.num_uprooted();
                        if __cur_u != #seen_var {
                            #seen_var = __cur_u;
                            #(#or_words)*
                        }
                    }
                }
            })
            .collect();
        let check_more_uproots_stmts: Vec<TokenStream> = uf_sorts_with_masks
            .iter()
            .map(|(uf, seen_var, _)| {
                quote! { __more_uproots |= self.uf.#uf.num_uprooted() != #seen_var; }
            })
            .collect();

        let prev_clear_ident = format_ident!("__prev_clear");
        let sm_ident = format_ident!("__sm");
        let im_ident = format_ident!("__im");
        let iter_mask_ident = format_ident!("__iter_mask");
        let fd_clear_mask_ident = format_ident!("__fd_clear_mask");
        let def_sm_ident = format_ident!("__deferred_subsume_mask");
        let dm_ident = format_ident!("__dm");
        let finalize_mask_ident = format_ident!("__finalize_mask");

        let dispatch_clear_new = emit_mask_dispatch(&prev_clear_ident, &clear_new_arms);
        let dispatch_subsume_raw = emit_mask_dispatch(&sm_ident, &subsume_raw_arms);
        let dispatch_update_begin = emit_mask_dispatch(&im_ident, &update_begin_arms);
        let dispatch_update = emit_mask_dispatch(&iter_mask_ident, &update_arms);
        let dispatch_fd_clear = emit_mask_dispatch(&fd_clear_mask_ident, &fd_clear_arms);
        let dispatch_subsume_deferred = emit_mask_dispatch(&def_sm_ident, &subsume_deferred_arms);
        let dispatch_delete = emit_mask_dispatch(&dm_ident, &delete_arms);
        let dispatch_finalize = emit_mask_dispatch(&finalize_mask_ident, &finalize_arms);
        let dispatch_has_new = emit_mask_dispatch(&finalize_mask_ident, &has_new_arms);

        let mark_analysis_targets: Vec<TokenStream> = analysis_target_mask
            .iter()
            .enumerate()
            .filter(|&(_, &v)| v != 0)
            .map(|(wi, &v)| {
                quote! {
                    self.populated_mask[#wi] |= #v;
                    __touched_mask[#wi] |= #v;
                }
            })
            .collect();
        let fd_mask_words: Vec<u64> = fd_rel_mask;
        let agg_src_mask_words: Vec<u64> = agg_src_mask;

        let confluent_analysis_rels: BTreeSet<_> =
            theory.confluents.iter().map(|c| c.analysis_rel).collect();
        let analysis_propagate = codegen_analysis_propagate(theory, &confluent_analysis_rels);
        let (confluent_snapshots, confluent_propagate) = codegen_confluent_propagate(theory);
        let best_enode_propagate =
            codegen_best_enode_propagate(theory, &best_direct, &table_bit_index);
        let aggregate_propagate = codegen_aggregate_propagate(theory, &table_bit_index);
        let inner_settle_body = if theory.confluents.is_empty() {
            let call_analyses = if theory.analyses.is_empty() {
                quote! {}
            } else if shard_cgus {
                let shard = next_shard % NUM_CGU_SHARDS;
                let shard_mod = ident::cgu_shard(theory, shard);
                let free_body = replace_self_ident(
                    quote! {
                        #ctx_local_bind
                        #analysis_propagate
                    },
                    &self_ident,
                );
                cgu_shard_fns[shard].push(quote! {
                    #[allow(unused_mut, unused_variables)]
                    #[inline(never)]
                    pub(super) fn settle_analyses(#self_ident: &mut #theory_ty #ctx_param_decl) {
                        #free_body
                    }
                });
                quote! { #shard_mod::settle_analyses(self #ctx_arg_pass); }
            } else {
                inline_theory_methods.push(quote! {
                    #[allow(unused_mut, unused_variables)]
                    #[inline(never)]
                    fn settle_analyses(&mut self #ctx_param_decl) {
                        #ctx_local_bind
                        #analysis_propagate
                    }
                });
                quote! { self.settle_analyses(#ctx_arg_sole); }
            };
            quote! {
                let mut __touched_mask = [0u64; #num_mask_words];
                #(#seen_uprooted_inits)*

                // apply explicit subsumes on raw pre-uproot keys so cross-key merges stay live-wins
                let __sm = self.delta.subsume_mask;
                self.delta.subsume_mask = [0u64; #num_mask_words];
                for __wi in 0..#num_mask_words {
                    __touched_mask[__wi] |= __sm[__wi];
                }
                #dispatch_subsume_raw

                // initial
                let __im = self.delta.insert_mask;
                self.delta.insert_mask = [0u64; #num_mask_words];
                for __wi in 0..#num_mask_words {
                    self.populated_mask[__wi] |= __im[__wi];
                    __touched_mask[__wi] |= __im[__wi];
                }
                #dispatch_update_begin

                // fixpoint
                loop {
                    let mut __iter_mask = [0u64; #num_mask_words];
                    #(#collect_iter_mask_stmts)*
                    let mut __any_active = false;
                    for __wi in 0..#num_mask_words {
                        __iter_mask[__wi] &= self.populated_mask[__wi];
                        __any_active |= __iter_mask[__wi] != 0;
                    }
                    let mut progress = false;
                    if __any_active {
                        for __wi in 0..#num_mask_words {
                            __touched_mask[__wi] |= __iter_mask[__wi];
                        }
                        #dispatch_update
                    }
                    progress |= self.uf.canonicalize_containers();
                    let mut __more_uproots = false;
                    #(#check_more_uproots_stmts)*
                    if !progress && !__more_uproots {
                        break;
                    }
                }

                // apply deferred subsumes (for rows inserted+subsumed in this tick) and deletes before finalizing new/all
                let __deferred_subsume_mask = __sm;
                #dispatch_subsume_deferred
                let mut any_deleted = false;
                let __dm = self.delta.delete_mask;
                self.delta.delete_mask = [0u64; #num_mask_words];
                for __wi in 0..#num_mask_words {
                    __touched_mask[__wi] |= __dm[__wi];
                }
                #dispatch_delete

                // eager e-class analyses
                #call_analyses
                #(#mark_analysis_targets)*
            }
        } else {
            let call_settle = if shard_cgus {
                let shard = next_shard % NUM_CGU_SHARDS;
                let shard_mod = ident::cgu_shard(theory, shard);
                let free_body = replace_self_ident(
                    quote! {
                        #ctx_local_bind
                        // snapshot newly inserted/re-canonicalized rows before analysis_propagate drains `analysis_new`
                        #confluent_snapshots

                        // eager e-class analyses
                        #analysis_propagate

                        if !run_confluent {
                            return false;
                        }
                        let mut __confluent_hook_fired = false;
                        #confluent_propagate
                        __confluent_hook_fired
                    },
                    &self_ident,
                );
                cgu_shard_fns[shard].push(quote! {
                    #[allow(unused_mut, unused_variables)]
                    #[inline(never)]
                    pub(super) fn settle_analyses_and_confluents(#self_ident: &mut #theory_ty, run_confluent: bool #ctx_param_decl) -> bool {
                        #free_body
                    }
                });
                quote! { #shard_mod::settle_analyses_and_confluents(self, __hook_iter < 15 #ctx_arg_pass) }
            } else {
                inline_theory_methods.push(quote! {
                    #[allow(unused_mut, unused_variables)]
                    #[inline(never)]
                    fn settle_analyses_and_confluents(&mut self, run_confluent: bool #ctx_param_decl) -> bool {
                        #ctx_local_bind
                        // snapshot newly inserted/re-canonicalized rows before analysis_propagate drains `analysis_new`
                        #confluent_snapshots

                        // eager e-class analyses
                        #analysis_propagate

                        if !run_confluent {
                            return false;
                        }
                        let mut __confluent_hook_fired = false;
                        #confluent_propagate
                        __confluent_hook_fired
                    }
                });
                quote! { self.settle_analyses_and_confluents(__hook_iter < 15 #ctx_arg_pass) }
            };
            quote! {
                let mut __touched_mask = [0u64; #num_mask_words];
                #(#seen_uprooted_inits)*
                let mut any_deleted = false;
                for __hook_iter in 0..16usize {
                    // apply explicit subsumes on raw pre-uproot keys so cross-key merges stay live-wins
                    let __sm = self.delta.subsume_mask;
                    self.delta.subsume_mask = [0u64; #num_mask_words];
                    for __wi in 0..#num_mask_words {
                        __touched_mask[__wi] |= __sm[__wi];
                    }
                    #dispatch_subsume_raw

                    // initial
                    let __im = self.delta.insert_mask;
                    self.delta.insert_mask = [0u64; #num_mask_words];
                    for __wi in 0..#num_mask_words {
                        self.populated_mask[__wi] |= __im[__wi];
                        __touched_mask[__wi] |= __im[__wi];
                    }
                    #dispatch_update_begin

                    // fixpoint
                    let mut __uprooted_in_iter = [0u64; #num_mask_words];
                    loop {
                        let mut __iter_mask = [0u64; #num_mask_words];
                        #(#collect_iter_mask_stmts)*
                        let mut __any_active = false;
                        for __wi in 0..#num_mask_words {
                            __iter_mask[__wi] &= self.populated_mask[__wi];
                            __any_active |= __iter_mask[__wi] != 0;
                        }
                        let mut progress = false;
                        if __any_active {
                            for __wi in 0..#num_mask_words {
                                __touched_mask[__wi] |= __iter_mask[__wi];
                                __uprooted_in_iter[__wi] |= __iter_mask[__wi];
                            }
                            #dispatch_update
                        }
                        progress |= self.uf.canonicalize_containers();
                        let mut __more_uproots = false;
                        #(#check_more_uproots_stmts)*
                        if !progress && !__more_uproots {
                            break;
                        }
                    }

                    // FD tables have already consumed their delta rows; clear them before confluent hooks push new ones.
                    const __FD_REL_MASK: [u64; #num_mask_words] = [#(#fd_mask_words),*];
                    let mut __fd_clear_mask = [0u64; #num_mask_words];
                    for __wi in 0..#num_mask_words {
                        __fd_clear_mask[__wi] = (__im[__wi] | __uprooted_in_iter[__wi]) & __FD_REL_MASK[__wi];
                    }
                    #dispatch_fd_clear

                    // apply deferred subsumes and deletes before analysis/confluent hooks
                    let __deferred_subsume_mask = __sm;
                    #dispatch_subsume_deferred
                    let __dm = self.delta.delete_mask;
                    self.delta.delete_mask = [0u64; #num_mask_words];
                    for __wi in 0..#num_mask_words {
                        __touched_mask[__wi] |= __dm[__wi];
                    }
                    #dispatch_delete

                    let __confluent_hook_fired = #call_settle;
                    #(#mark_analysis_targets)*
                    if !__confluent_hook_fired {
                        break;
                    }
                }
            }
        };
        let confluent_steps: Vec<TokenStream> = theory
            .named_rulesets
            .iter()
            .filter(|plan| {
                plan.confluent && (!plan.rule_tries.is_empty() || !plan.custom_rules.is_empty())
            })
            .map(|plan| {
                let last_run_field = ident::ruleset_last_run(plan.name);
                let apply_fn = ident::ruleset_apply(plan.name);
                let cond = combine_trigger_with_custom(
                    trigger_condition(
                        &plan.rule_tries,
                        &plan.rule_variables,
                        theory,
                        &global_variables_map,
                        &best_direct,
                    ),
                    plan.rule_tries.is_empty(),
                    &plan.custom_rules,
                    theory,
                )
                .unwrap_or_else(|| quote! { true });
                quote! {
                    {
                        let since = self.#last_run_field;
                        if #cond {
                            self.#last_run_field = self.latest_timestamp;
                            let __t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
                            self.#apply_fn(since #ctx_arg_pass);
                            if let Some(__t0) = __t0 {
                                let __dt = __t0.elapsed();
                                self.stats.confluent_time += __dt;
                            }
                            __confluent_fired = true;
                        }
                    }
                }
            })
            .collect();

        let confluent_driver = if confluent_steps.is_empty() {
            quote! {
                #[allow(unused_mut, unused_variables)]
                #[inline(never)]
                pub fn canonicalize(&mut self #ctx_param_decl) -> bool {
                    self.canonicalize_once(#ctx_arg_sole)
                }
            }
        } else {
            quote! {
                #[allow(unused_mut, unused_variables)]
                #[inline(never)]
                pub fn canonicalize(&mut self #ctx_param_decl) -> bool {
                    let mut any_changed = self.canonicalize_once(#ctx_arg_sole);
                    if !any_changed {
                        return false;
                    }
                    for _ in 0..32 {
                        let mut __confluent_fired = false;
                        #(#confluent_steps)*
                        if !__confluent_fired {
                            break;
                        }
                        if !self.canonicalize_once(#ctx_arg_sole) {
                            break;
                        }
                        any_changed = true;
                    }
                    any_changed
                }
            }
        };

        quote! {
            #confluent_driver
            #[allow(unused_mut, unused_variables)]
            #[inline(never)]
            fn canonicalize_once(&mut self #ctx_param_decl) -> bool {
                #ctx_local_bind
                let __canon_t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
                if runtime::STATS_ENABLED {
                    self.stats.canonicalize_calls += 1;
                }
                let has_pending_globals = false #(|| self.#global_type.has_pending())*;
                let has_pending_agg = false #(|| self.#agg_force_sync_idents)*;
                let has_pending_best = false #(|| self.#best_needs_sync_idents)*;
                if !self.delta.has_new_inserts() && self.uf.num_uprooted() == 0 && !has_pending_globals && !has_pending_agg && !has_pending_best {
                    return false;
                }
                self.latest_timestamp.0 += 1;
                let __prev_clear = self.needs_clear_mask;
                self.needs_clear_mask = [0u64; #num_mask_words];
                #dispatch_clear_new

                let __settle_t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
                #inner_settle_body
                if let Some(__t) = __settle_t0 {
                    self.stats.settle_time += __t.elapsed();
                }

                // finalize
                const __AGG_SRC_MASK: [u64; #num_mask_words] = [#(#agg_src_mask_words),*];
                let mut __finalize_mask = [0u64; #num_mask_words];
                for __wi in 0..#num_mask_words {
                    __finalize_mask[__wi] = __touched_mask[__wi] | (__prev_clear[__wi] & __AGG_SRC_MASK[__wi]);
                    self.needs_clear_mask[__wi] |= __finalize_mask[__wi];
                }
                let __fin_t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
                #dispatch_finalize
                if let Some(__t) = __fin_t0 {
                    self.stats.finalize_time += __t.elapsed();
                }

                #(#global_type_update_stmts)*
                let mut changed = self.uf.num_uprooted() > 0 || any_deleted;
                let __best_t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
                #best_enode_propagate
                if let Some(__t) = __best_t0 {
                    self.stats.best_sync_time += __t.elapsed();
                }
                let __agg_t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
                #aggregate_propagate
                if let Some(__t) = __agg_t0 {
                    self.stats.aggregate_time += __t.elapsed();
                }
                #( changed |= self.#global_type.update_finalize(self.latest_timestamp); )*
                #dispatch_has_new
                self.uf.reset_num_uprooted();
                if let Some(__t) = __canon_t0 {
                    self.stats.canonicalize_time += __t.elapsed();
                }
                if runtime::STATS_ENABLED && changed {
                    self.stats.canonicalize_changed += 1;
                }
                changed
            }
            fn deferred_update(&mut self) {
                #(self.#relation_ident.deferred_update();)*
            }
            #[allow(unreachable_pub)]
            pub fn clear_delta(&mut self) {
                self.delta.clear();
            }
            #[allow(dead_code, unreachable_pub)]
            #[inline]
            pub fn latest_timestamp(&self) -> runtime::TimeStamp {
                self.latest_timestamp
            }
            #[allow(unreachable_pub)]
            #[inline(never)]
            pub fn reset(&mut self #ctx_param_decl) {
                self.latest_timestamp = TimeStamp(0);
                self.last_run = TimeStamp(0);
                #(self.#named_ruleset_last_run_fields = TimeStamp(0);)*
                self.delta.clear();
                self.uf.clear();
                self.strings.clear();
                #(let _ = self.strings.intern_str(#init_strings);)*
                #(self.#global_type.clear();)*
                #(self.#relation_ident.clear();)*
                self.populated_mask = [0u64; #num_mask_words];
                self.needs_clear_mask = [0u64; #num_mask_words];
                #(#agg_limit_resets)*
                #(#best_enode_resets)*
                self.match_cap = 0;
                self.match_count = 0;
                self.cp_stack.clear();
                self.snapshots.clear();
                self.init(#ctx_arg_sole);
                if runtime::STATS_ENABLED {
                    self.stats.clear();
                }
            }
            #[allow(unreachable_pub)]
            pub fn sync_all_rulesets(&mut self) {
                self.last_run = self.latest_timestamp;
                #(self.#named_ruleset_last_run_fields = self.latest_timestamp;)*
            }
        }
    };

    let (stored_relations, stored_relation_types, stored_relations_names) = theory
        .relations
        .iter()
        .filter_map(|rel| {
            let rel = rel.as_ref()?;
            match &rel.kind {
                RelationKind::Table { .. } => {
                    Some((ident::rel_var(rel), ident::rel_ty(rel), rel.name))
                }
                RelationKind::Global { .. }
                | RelationKind::ExternConst { .. }
                | RelationKind::SubstBest { .. }
                | RelationKind::Primitive { .. } => None,
            }
        })
        .collect_vecs();

    let theory_ty = ident::theory_ty(theory);
    let theory_delta_ty = ident::theory_delta_ty(theory);

    let (extract_impl, per_sort_enode_methods) = codegen_extract(theory);
    let typed_api_methods = codegen_typed_api(theory);
    let ContainerCodegen {
        prim_wrappers: prim_container_wrappers,
        struct_def: containers_struct_def,
        canonicalize_body: canonicalize_containers_body,
        reset_body: reset_containers_body,
        api_methods: container_api_methods,
    } = codegen_containers(theory);

    let named_global_accessors: Vec<TokenStream> = theory
        .named_globals
        .iter()
        .filter_map(|&(name, global_id)| {
            let ty_id = theory.global_variable_types[global_id];
            let ty_data = &theory.types[ty_id];
            if ty_data.is_zero_sized() {
                return None;
            }
            let fn_ident = ident::global_accessor(name);
            let field = ident::type_global(ty_data);
            let ty_tok = ident::type_ty(ty_data);
            let idx = global_variables_map[global_id];
            Some(quote! {
                #[allow(dead_code, unreachable_pub)]
                #[inline]
                pub fn #fn_ident(&self) -> #ty_tok {
                    self.#field.get(#idx)
                }
            })
        })
        .collect();

    let named_schedule_methods: Vec<TokenStream> = theory
        .named_schedules
        .iter()
        .map(|(name, sched)| {
            let fn_ident = ident::schedule_run(name);
            let body = codegen_schedule(theory, sched, &quote!(self), &ctx_arg_sole);
            quote! {
                #[allow(dead_code, unreachable_pub)]
                pub fn #fn_ident(&mut self #ctx_param_decl) -> bool {
                    #body
                }
            }
        })
        .collect();

    let rel_release_methods: Vec<TokenStream> = table_rels
        .iter()
        .map(|&(bit_idx, _, rel)| {
            use heck::ToSnakeCase as _;
            let snake = rel.name.to_snake_case();
            let fn_ident = format_ident!("release_{snake}");
            let rel_field = ident::rel_var(rel);
            let delta_field = ident::delta_row(rel);
            let mask_w = bit_idx / 64;
            let clear_bit = !(1u64 << (bit_idx % 64));
            let RelationKind::Table {
                can_subsume,
                can_delete,
                ..
            } = &rel.kind
            else {
                unreachable!()
            };
            let clear_subsume = if *can_subsume {
                let sf = ident::delta_subsume_field(rel);
                quote! { self.delta.#sf.clear(); }
            } else {
                quote! {}
            };
            let clear_delete = if *can_delete {
                let df = ident::delta_delete_field(rel);
                quote! { self.delta.#df.clear(); }
            } else {
                quote! {}
            };
            quote! {
                #[allow(dead_code, unreachable_pub)]
                pub fn #fn_ident(&mut self) {
                    self.#rel_field.release();
                    self.delta.#delta_field.clear();
                    #clear_subsume
                    #clear_delete
                    self.delta.insert_mask[#mask_w] &= #clear_bit;
                    self.delta.subsume_mask[#mask_w] &= #clear_bit;
                    self.delta.delete_mask[#mask_w] &= #clear_bit;
                    self.populated_mask[#mask_w] &= #clear_bit;
                    self.needs_clear_mask[#mask_w] &= #clear_bit;
                }
            }
        })
        .collect();

    let (uf_union_rule, uf_union_explicit): (Vec<_>, Vec<_>) = theory
        .types
        .iter()
        .filter_map(|type_| match type_.kind {
            TypeKind::Primitive { .. } => None,
            TypeKind::Symbolic | TypeKind::Slotted => Some((
                ident::type_union_rule(type_),
                ident::type_union_explicit(type_),
            )),
        })
        .unzip();

    let serde_attr = serde_derive();
    let serde_skip_attr = serde_skip();
    let eclass_serde_attr = vec![serde_attr.clone(); uf_raw_ty.len()];

    let uf_fields: Vec<TokenStream> = uf_ident
        .iter()
        .zip(&uf_raw_ty)
        .zip(&uf_is_slotted)
        .map(|((ident, raw_ty), &slotted)| {
            if slotted {
                quote! { pub #ident: runtime::SlottedUnionFind<#raw_ty>, }
            } else {
                quote! { pub #ident: UnionFind<#raw_ty>, }
            }
        })
        .collect();
    let slots_field = if has_slotted {
        quote! { pub slots: runtime::SlotMapArena, }
    } else {
        quote! {}
    };
    let clear_slots = if has_slotted {
        quote! { self.slots.clear(); }
    } else {
        quote! {}
    };
    let cp_slots_field = if has_slotted {
        quote! { slots_cp: (usize, u32), }
    } else {
        quote! {}
    };
    let cp_slots_capture = if has_slotted {
        quote! { slots_cp: self.uf.slots.checkpoint(), }
    } else {
        quote! {}
    };
    let cp_slots_restore = if has_slotted {
        quote! { self.uf.slots.rollback(cp.slots_cp); }
    } else {
        quote! {}
    };
    let cp_global_fields: Vec<syn::Ident> = theory
        .global_variable_types
        .iter()
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|ty| &theory.types[ty])
        .filter(|ty| !ty.is_zero_sized())
        .map(ident::type_global)
        .collect();
    let cp_global_decls: Vec<TokenStream> = theory
        .global_variable_types
        .iter()
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|ty| &theory.types[ty])
        .filter(|ty| !ty.is_zero_sized())
        .map(|ty| {
            let field = ident::type_global(ty);
            let ty_tok = ident::type_ty(ty);
            quote! { #field: GlobalVars<#ty_tok>, }
        })
        .collect();
    let cp_containers_decl = if theory.containers.is_empty() {
        quote! {}
    } else {
        quote! { containers: Containers, }
    };
    let cp_containers_capture = if theory.containers.is_empty() {
        quote! {}
    } else {
        quote! { containers: self.uf.containers.clone(), }
    };
    let cp_containers_restore = if theory.containers.is_empty() {
        quote! {}
    } else {
        quote! { self.uf.containers = cp.containers; }
    };
    let theory_cp_ty = format_ident!("{theory_ty}Checkpoint");
    let uf_union_methods: Vec<TokenStream> = uf_ident
        .iter()
        .zip(&uf_col_ty)
        .zip(&uf_ty_names)
        .zip(&uf_union_rule)
        .zip(&uf_union_explicit)
        .zip(&uf_is_slotted)
        .map(
            |(((((ident, col_ty), ty_name), union_rule), union_explicit), &slotted)| {
                if slotted {
                    quote! {
                        #[inline]
                        pub fn #union_rule(&mut self, a: #col_ty, b: #col_ty, label: &'static str) -> #col_ty {
                            let ra = self.#ident.find_applied(&mut self.slots, a);
                            let rb = self.#ident.find_applied(&mut self.slots, b);
                            if ra != rb {
                                if let Some(ex) = &mut self.explain {
                                    ex.record_union(#ty_name, a.id.inner(), b.id.inner(), RawReason::Rule(label.to_owned()));
                                }
                                self.#ident.union_applied(&mut self.slots, ra, rb)
                            } else {
                                ra
                            }
                        }
                        #[inline]
                        pub fn #union_explicit(&mut self, a: #col_ty, b: #col_ty, label: &'static str) -> #col_ty {
                            let ra = self.#ident.find_applied(&mut self.slots, a);
                            let rb = self.#ident.find_applied(&mut self.slots, b);
                            if ra != rb {
                                if let Some(ex) = &mut self.explain {
                                    ex.record_union(#ty_name, a.id.inner(), b.id.inner(), RawReason::Explicit(label.to_owned()));
                                }
                                self.#ident.union_applied(&mut self.slots, ra, rb)
                            } else {
                                ra
                            }
                        }
                    }
                } else {
                    quote! {
                        #[inline]
                        pub fn #union_rule(&mut self, a: #col_ty, b: #col_ty, label: &'static str) -> #col_ty {
                            let ra = self.#ident.find(a);
                            let rb = self.#ident.find(b);
                            if ra != rb {
                                if let Some(ex) = &mut self.explain {
                                    ex.record_union(#ty_name, a.inner(), b.inner(), RawReason::Rule(label.to_owned()));
                                }
                                self.#ident.union(ra, rb)
                            } else {
                                ra
                            }
                        }
                        #[inline]
                        pub fn #union_explicit(&mut self, a: #col_ty, b: #col_ty, label: &'static str) -> #col_ty {
                            let ra = self.#ident.find(a);
                            let rb = self.#ident.find(b);
                            if ra != rb {
                                if let Some(ex) = &mut self.explain {
                                    ex.record_union(#ty_name, a.inner(), b.inner(), RawReason::Explicit(label.to_owned()));
                                }
                                self.#ident.union(ra, rb)
                            } else {
                                ra
                            }
                        }
                    }
                }
            },
        )
        .collect();
    let explain_match_arms: Vec<TokenStream> = uf_raw_ty
        .iter()
        .zip(&uf_ty_names)
        .zip(&uf_is_slotted)
        .map(|((raw_ty, ty_name), &slotted)| {
            if slotted {
                quote! {
                    (Eclass::#raw_ty(a), Eclass::#raw_ty(b)) => {
                        ex.explain(#ty_name, a.id.inner(), b.id.inner())
                    }
                }
            } else {
                quote! {
                    (Eclass::#raw_ty(a), Eclass::#raw_ty(b)) => {
                        ex.explain(#ty_name, a.inner(), b.inner())
                    }
                }
            }
        })
        .collect();
    let eclass_provider_impls: Vec<TokenStream> = uf_ident
        .iter()
        .zip(&uf_col_ty)
        .zip(&uf_union_explicit)
        .zip(&uf_is_slotted)
        .map(|(((ident, col_ty), union_explicit), &slotted)| {
            if slotted {
                quote! {
                    impl EclassProvider<#col_ty> for #theory_ty {
                        fn make(&mut self) -> #col_ty { runtime::Applied::closed(self.uf.#ident.add_closed()) }
                        fn find(&mut self, t: #col_ty) -> #col_ty { self.uf.#ident.find_applied(&mut self.uf.slots, t) }
                        fn union(&mut self, a: #col_ty, b: #col_ty) { let _ = self.uf.#union_explicit(a, b, "union"); }
                    }
                }
            } else {
                quote! {
                    impl EclassProvider<#col_ty> for #theory_ty {
                        fn make(&mut self) -> #col_ty { self.uf.#ident.add_eclass() }
                        fn find(&mut self, t: #col_ty) -> #col_ty { self.uf.#ident.find(t) }
                        fn union(&mut self, a: #col_ty, b: #col_ty) { let _ = self.uf.#union_explicit(a, b, "union"); }
                    }
                }
            }
        })
        .collect();
    let fresh_slot_method = if has_slotted {
        quote! {
            #[allow(dead_code, unreachable_pub)]
            #[inline]
            pub fn fresh_slot(&mut self) -> runtime::Slot {
                self.uf.slots.fresh_slot()
            }
        }
    } else {
        quote! {}
    };

    let default_budget_methods = if theory.emit_budget {
        quote! {
            #[inline(never)]
            pub fn step_with_stats(&mut self, stats: &mut TheoryStats #ctx_param_decl) -> bool {
                let since = self.last_run;
                self.last_run = self.latest_timestamp;
                self.deferred_update();
                let mut budget = MatchBudget::unlimited();
                let t0 = std::time::Instant::now();
                self.apply_rules_budgeted(since, &mut budget, Some(stats) #ctx_arg_pass);
                stats.apply_time += t0.elapsed();
                let t1 = std::time::Instant::now();
                let changed = self.canonicalize(#ctx_arg_sole);
                stats.canonicalize_time += t1.elapsed();
                stats.steps += 1;
                changed
            }
            #[inline(never)]
            pub fn run_with_budget(&mut self, budget: &RunBudget #ctx_param_decl) -> RunReport {
                let start = std::time::Instant::now();
                let mut match_budget = MatchBudget::from_budget(budget, start);
                let mut stats = TheoryStats::new();
                loop {
                    if let Some(max_steps) = budget.max_steps {
                        if stats.steps >= max_steps {
                            return RunReport { stop_reason: StopReason::StepLimit, stats };
                        }
                    }
                    if let Some(max_nodes) = budget.max_nodes {
                        if self.get_total_relation_entry_count() >= max_nodes {
                            return RunReport { stop_reason: StopReason::NodeLimit, stats };
                        }
                    }
                    if let Some(timeout) = budget.timeout {
                        if start.elapsed() >= timeout {
                            return RunReport { stop_reason: StopReason::Timeout, stats };
                        }
                    }
                    let since = self.last_run;
                    self.last_run = self.latest_timestamp;
                    self.deferred_update();
                    let t0 = std::time::Instant::now();
                    self.apply_rules_budgeted(since, &mut match_budget, Some(&mut stats) #ctx_arg_pass);
                    stats.apply_time += t0.elapsed();
                    let t1 = std::time::Instant::now();
                    let changed = self.canonicalize(#ctx_arg_sole);
                    stats.canonicalize_time += t1.elapsed();
                    stats.steps += 1;
                    if let Some(reason) = match_budget.stopped {
                        return RunReport { stop_reason: reason, stats };
                    }
                    if !changed {
                        return RunReport { stop_reason: StopReason::Saturated, stats };
                    }
                }
            }
            #[allow(unused_variables, unused_mut, irrefutable_let_patterns)]
            #[inline(never)]
            pub fn apply_rules_budgeted(
                &mut self,
                since: TimeStamp,
                __budget: &mut MatchBudget,
                mut __stats: Option<&mut TheoryStats>
                #ctx_param_decl
            ) {
                #(#rule_budgeted_calls)*
                #(#default_custom_calls)*
            }
        }
    } else {
        quote! {}
    };

    let cgu_shard_mods: Vec<TokenStream> = if shard_cgus {
        cgu_shard_fns
            .into_iter()
            .enumerate()
            .filter(|(_, fns)| !fns.is_empty())
            .map(|(idx, fns)| {
                let mod_ident = ident::cgu_shard(theory, idx);
                quote! {
                    #[allow(
                        unreachable_pub,
                        unused_imports,
                        unused_variables,
                        unused_mut,
                        unused_labels,
                        irrefutable_let_patterns,
                        clippy::unwrap_used,
                        clippy::panic,
                        clippy::expect_used
                    )]
                    mod #mod_ident {
                        use super::*;
                        #(#fns)*
                    }
                }
            })
            .collect()
    } else {
        Vec::new()
    };

    quote! {
        use oatlog::runtime::{self, *};

        #(eclass_wrapper_ty!(#eclass_serde_attr #uf_raw_ty);)*
        #(#prim_container_wrappers)*
        #(#relations)*

        #delta

        #extract_impl

        #(#subst_best_views)*

        #containers_struct_def

        #[allow(unreachable_pub, unnameable_types)]
        #[derive(Clone, Debug, Default)]
        #serde_attr
        pub struct Unification {
            #(#uf_fields)*
            #slots_field
            pub containers: Containers,
            #serde_skip_attr
            pub explain: Option<ExplainForest>,
        }
        #[allow(unreachable_pub, dead_code)]
        impl Unification {
            fn clear(&mut self) {
                #(self.#uf_ident.clear();)*
                #clear_slots
                self.containers.clear();
                if let Some(ex) = &mut self.explain {
                    ex.clear();
                }
            }
            fn checkpoint(&mut self) {
                #(self.#uf_ident.checkpoint();)*
            }
            fn commit_checkpoint(&mut self) {
                #(self.#uf_ident.commit_checkpoint();)*
            }
            fn rollback(&mut self) {
                #(self.#uf_ident.rollback();)*
            }
            fn num_uprooted(&mut self) -> usize {
                let mut ret = 0;
                #(ret += self.#uf_ident.num_uprooted();)*
                ret
            }
            fn reset_num_uprooted(&mut self) {
                #(self.#uf_ident.reset_num_uprooted();)*
                #reset_containers_body
            }
            #[allow(unused_mut)]
            fn canonicalize_containers(&mut self) -> bool {
                let mut progress = false;
                #canonicalize_containers_body
                progress
            }
            #(#uf_union_methods)*
        }

        #[allow(dead_code, unreachable_pub, unnameable_types)]
        #[derive(Clone, Debug)]
        struct #theory_cp_ty {
            latest_timestamp: TimeStamp,
            last_run: TimeStamp,
            #(#named_ruleset_last_run_fields: TimeStamp,)*
            strings_len: usize,
            #cp_slots_field
            #cp_containers_decl
            #(#cp_global_decls)*
            #(#agg_cp_field_decls)*
            #(#best_cp_field_decls)*
            populated_mask: [u64; #num_mask_words],
            needs_clear_mask: [u64; #num_mask_words],
        }

        #[allow(unreachable_pub, unnameable_types)]
        #[derive(Clone, Debug, Default)]
        #serde_attr
        pub struct #theory_ty {
            pub latest_timestamp: TimeStamp,
            last_run: TimeStamp,
            #(#named_ruleset_fields)*
            #serde_skip_attr
            pub stats: runtime::TheoryStats,
            pub delta: #theory_delta_ty,
            pub uf: Unification,
            pub strings: StringIntern,
            #(#global_variable_fields)*
            #(pub #stored_relations: #stored_relation_types,)*
            populated_mask: [u64; #num_mask_words],
            needs_clear_mask: [u64; #num_mask_words],
            #(#agg_limit_fields)*
            #(#best_enode_fields)*
            #serde_skip_attr
            match_cap: usize,
            #serde_skip_attr
            match_count: usize,
            #serde_skip_attr
            cp_stack: Vec<#theory_cp_ty>,
            #serde_skip_attr
            snapshots: Vec<Self>,
        }
        #[allow(unreachable_pub, clippy::unwrap_used, clippy::panic, clippy::expect_used)]
        impl #theory_ty {
            #[allow(clippy::let_and_return, unused_mut, unused_variables)]
            #[inline(never)]
            fn init(&mut self #ctx_param_decl) {
                let theory = self;
                #(#theory_initial)*
            }
            #[allow(clippy::let_and_return, unused_mut)]
            pub fn new(#ctx_param_sole) -> Self {
                let mut theory = Self::default();
                #(let _ = theory.strings.intern_str(#init_strings);)*
                theory.init(#ctx_arg_sole);
                if runtime::STATS_ENABLED {
                    theory.stats.clear();
                }
                theory
            }
            #[allow(clippy::let_and_return, unused_mut)]
            pub fn new_with_explanations(#ctx_param_sole) -> Self {
                let mut theory = Self::default();
                theory.uf.explain = Some(ExplainForest::new());
                #(let _ = theory.strings.intern_str(#init_strings);)*
                theory.init(#ctx_arg_sole);
                if runtime::STATS_ENABLED {
                    theory.stats.clear();
                }
                theory
            }
            pub fn stats(&self) -> &runtime::TheoryStats {
                &self.stats
            }
            pub fn intern_str(&mut self, s: &str) -> IString {
                self.strings.intern_str(s)
            }
            #[must_use]
            pub fn resolve_str(&self, id: IString) -> &str {
                self.strings.lookup(id)
            }
            #[must_use]
            pub fn try_resolve_str(&self, id: IString) -> Option<&str> {
                self.strings.try_lookup(id)
            }
            #[inline(never)]
            pub fn push(&mut self) {
                let mut stack = std::mem::take(&mut self.snapshots);
                let snap = self.clone();
                stack.push(snap);
                self.snapshots = stack;
            }
            #[inline(never)]
            pub fn pop(&mut self) -> bool {
                let mut stack = std::mem::take(&mut self.snapshots);
                if let Some(prev) = stack.pop() {
                    *self = prev;
                    self.snapshots = stack;
                    true
                } else {
                    self.snapshots = stack;
                    false
                }
            }
            #[must_use]
            #[inline(never)]
            pub fn snapshot(&self) -> Self {
                let mut snap = self.clone();
                snap.snapshots.clear();
                snap.cp_stack.clear();
                snap
            }
            #[inline(never)]
            pub fn restore(&mut self, mut snapshot: Self) {
                snapshot.snapshots = std::mem::take(&mut self.snapshots);
                snapshot.cp_stack.clear();
                *self = snapshot;
            }
            /// Push an `O(1)` undo-log checkpoint. Subsequent speculative mutations can be
            /// reverted in `O(Δ)` time with [`Self::rollback`] or kept with [`Self::commit_checkpoint`].
            #[allow(dead_code, unreachable_pub)]
            #[inline(never)]
            pub fn checkpoint(&mut self) {
                let cp_ts = self.latest_timestamp;
                self.cp_stack.push(#theory_cp_ty {
                    latest_timestamp: self.latest_timestamp,
                    last_run: self.last_run,
                    #(#named_ruleset_last_run_fields: self.#named_ruleset_last_run_fields,)*
                    strings_len: self.strings.checkpoint(),
                    #cp_slots_capture
                    #cp_containers_capture
                    #(#cp_global_fields: self.#cp_global_fields.clone(),)*
                    #(#agg_cp_captures)*
                    #(#best_cp_captures)*
                    populated_mask: self.populated_mask,
                    needs_clear_mask: self.needs_clear_mask,
                });
                self.uf.checkpoint();
                #(self.#stored_relations.checkpoint(cp_ts);)*
            }
            /// Discard the most recent checkpoint, keeping all changes made since it.
            #[allow(dead_code, unreachable_pub)]
            #[inline(never)]
            pub fn commit_checkpoint(&mut self) {
                if self.cp_stack.pop().is_none() {
                    return;
                }
                if self.cp_stack.is_empty() {
                    #(#best_cp_commits)*
                }
                self.uf.commit_checkpoint();
                #(self.#stored_relations.commit_checkpoint();)*
            }
            /// Roll back all mutations performed since the most recent [`Self::checkpoint`]
            /// in `O(Δ)` time. Returns `false` if no checkpoint is active.
            #[allow(dead_code, unreachable_pub)]
            #[inline(never)]
            pub fn rollback(&mut self) -> bool {
                let Some(cp) = self.cp_stack.pop() else {
                    return false;
                };
                self.delta.clear();
                self.uf.rollback();
                #cp_slots_restore
                #cp_containers_restore
                #(self.#stored_relations.rollback(&self.uf);)*
                self.strings.rollback(cp.strings_len);
                #(self.#cp_global_fields = cp.#cp_global_fields;)*
                self.latest_timestamp = cp.latest_timestamp;
                self.last_run = cp.last_run;
                #(self.#named_ruleset_last_run_fields = cp.#named_ruleset_last_run_fields;)*
                #(#agg_cp_restores)*
                #(#best_cp_restores)*
                self.populated_mask = cp.populated_mask;
                self.needs_clear_mask = cp.needs_clear_mask;
                self.match_cap = 0;
                self.match_count = 0;
                true
            }
            pub fn step(&mut self #ctx_param_decl) -> bool {
                if runtime::STATS_ENABLED {
                    *self.stats.ruleset_steps.entry("").or_insert(0) += 1;
                }
                let since = self.last_run;
                #default_ruleset_early_skip
                self.last_run = self.latest_timestamp;
                self.apply_rules(since #ctx_arg_pass);
                self.canonicalize(#ctx_arg_sole)
            }
            #[allow(dead_code, unreachable_pub)]
            pub fn step_capped(&mut self, max_matches: usize #ctx_param_decl) -> (bool, bool) {
                if runtime::STATS_ENABLED {
                    *self.stats.ruleset_steps.entry("").or_insert(0) += 1;
                }
                let since = self.last_run;
                #default_ruleset_capped_early_skip
                self.last_run = self.latest_timestamp;
                self.match_cap = max_matches;
                self.match_count = 0;
                self.apply_rules(since #ctx_arg_pass);
                let hit_cap = max_matches != 0 && self.match_count > max_matches;
                self.match_cap = 0;
                self.match_count = 0;
                let changed = self.canonicalize(#ctx_arg_sole);
                (changed, hit_cap)
            }
            #[allow(unused_variables, irrefutable_let_patterns)]
            #[inline(never)]
            pub fn apply_rules(&mut self, since: TimeStamp #ctx_param_decl) {
                #(#rule_helper_calls)*
                #(#default_custom_calls)*
            }
            #(#inline_theory_methods)*
            #default_budget_methods
            #(#named_ruleset_methods)*
            #(#named_schedule_methods)*
            #(#rel_release_methods)*
            #(#agg_limit_methods)*
            #(#best_enode_methods)*
            #(#check_methods)*
            #(#named_global_accessors)*
            #per_sort_enode_methods
            #typed_api_methods
            #fresh_slot_method
            #container_api_methods
            pub fn get_total_relation_entry_count(&self) -> usize {
                self.get_relation_entry_count().values().sum()
            }
            pub fn get_relation_entry_count(&self) -> std::collections::BTreeMap<&'static str, usize> {
                [
                    #(
                        (
                            #stored_relations_names,
                            self.#stored_relations.len()
                        ),
                    )*
                ].into_iter().collect()
            }
            pub fn get_total_uf_count(&self) -> (usize, usize) {
                self.get_uf_count().values().fold((0,0), |(at, ar), (t, r)| (at+t, ar+r))
            }
            pub fn get_uf_count(&self) -> std::collections::BTreeMap<&'static str, (usize, usize)> {
                [
                    #(
                        (
                            #uf_ty_names,
                            (self.uf.#uf_ident.len(), self.uf.#uf_ident.num_roots()),
                        ),
                    )*
                ].into_iter().collect()
            }
            #[allow(clippy::let_and_return)]
            #[allow(unused_variables)]
            #[inline(never)]
            pub fn serialize(&self, out: &mut Vec<(Enode, Eclass)>) {
                #(self.#stored_relations.serialize(out);)*
            }
            /// Perform bottom-up tree extraction honoring `:cost` and `:unextractable`.
            pub fn extract(&self, target: impl Into<Eclass>) -> Option<ExtractExpr> {
                #[allow(unreachable_code)]
                #[allow(unused_variables)]
                let target: Eclass = target.into();
                #[allow(unreachable_code)]
                let mut serialized_egraph = Vec::new();
                self.serialize(&mut serialized_egraph);
                runtime::extract(serialized_egraph.into_iter(), target)
            }
            /// Perform bottom-up tree extraction using a custom [`CostFunction`].
            pub fn extract_with_cost<C: CostFunction<Enode, Eclass>>(
                &self,
                target: impl Into<Eclass>,
                cost_fn: &mut C,
            ) -> Option<ExtractExpr> {
                #[allow(unreachable_code)]
                #[allow(unused_variables)]
                let target: Eclass = target.into();
                #[allow(unreachable_code)]
                let mut serialized_egraph = Vec::new();
                self.serialize(&mut serialized_egraph);
                runtime::extract_with_cost(serialized_egraph.into_iter(), target, cost_fn)
            }
            /// Perform deduplicated DAG extraction honoring `:cost` and `:unextractable`.
            pub fn extract_dag(&self, target: impl Into<Eclass>) -> Option<ExtractedDag<Enode>> {
                self.extract_dag_with_cost(target, &mut DefaultCost)
            }
            /// Perform deduplicated DAG extraction using a custom [`CostFunction`].
            pub fn extract_dag_with_cost<C: CostFunction<Enode, Eclass>>(
                &self,
                target: impl Into<Eclass>,
                cost_fn: &mut C,
            ) -> Option<ExtractedDag<Enode>> {
                #[allow(unreachable_code)]
                #[allow(unused_variables)]
                let target: Eclass = target.into();
                #[allow(unreachable_code)]
                let mut serialized_egraph = Vec::new();
                self.serialize(&mut serialized_egraph);
                runtime::extract_dag_with_cost(serialized_egraph.into_iter(), target, cost_fn)
            }
            /// Perform deduplicated DAG extraction for multiple roots using a custom [`CostFunction`].
            pub fn extract_many_dag_with_cost<C: CostFunction<Enode, Eclass>>(
                &self,
                targets: impl IntoIterator<Item = Eclass>,
                cost_fn: &mut C,
            ) -> Option<ExtractedDag<Enode>> {
                #[allow(unreachable_code)]
                let mut serialized_egraph = Vec::new();
                self.serialize(&mut serialized_egraph);
                runtime::extract_many_dag_with_cost(serialized_egraph.into_iter(), targets, cost_fn)
            }
            pub fn enable_explanations(&mut self) {
                if self.uf.explain.is_none() {
                    self.uf.explain = Some(ExplainForest::new());
                }
            }
            #[must_use]
            pub fn explanations_enabled(&self) -> bool {
                self.uf.explain.is_some()
            }
            #[allow(unreachable_code, unused_variables, clippy::match_same_arms)]
            #[must_use]
            pub fn explain(&self, a: impl Into<Eclass>, b: impl Into<Eclass>) -> Option<Explanation> {
                let ex = self.uf.explain.as_ref()?;
                match (a.into(), b.into()) {
                    #(#explain_match_arms)*
                    #[allow(unreachable_patterns)]
                    _ => None,
                }
            }
            pub fn emit_graphviz(&self) -> String {
                let mut serialized_egraph = Vec::new();
                self.serialize(&mut serialized_egraph);
                runtime::emit_graphviz(serialized_egraph.into_iter())
            }
            #canonicalize
        }

        #(#eclass_provider_impls)*

        // make insert functions "for free"
        impl std::ops::Deref for #theory_ty {
            type Target = #theory_delta_ty;
            fn deref(&self) -> &Self::Target { &self.delta }
        }
        impl std::ops::DerefMut for #theory_ty {
            fn deref_mut(&mut self) -> &mut Self::Target { &mut self.delta }
        }
        #(#cgu_shard_mods)*
    }
}

fn codegen_extract(theory: &Theory) -> (TokenStream, TokenStream) {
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

fn codegen_schedule(
    theory: &Theory,
    schedule: &crate::lir::Schedule,
    receiver: &TokenStream,
    ctx_arg_sole: &TokenStream,
) -> TokenStream {
    match schedule {
        crate::lir::Schedule::Run { ruleset, until } => {
            let step_fn = match ruleset {
                None => format_ident!("step"),
                Some(name) => ident::ruleset_step(name),
            };
            match until {
                None => quote! { #receiver.#step_fn(#ctx_arg_sole) },
                Some(check_id) => {
                    let check_fn = ident::check_fn(*check_id);
                    quote! {
                        if #receiver.#check_fn(#ctx_arg_sole) {
                            false
                        } else {
                            #receiver.#step_fn(#ctx_arg_sole)
                        }
                    }
                }
            }
        }
        crate::lir::Schedule::Repeat(count, inner) => {
            let inner_code = codegen_schedule(theory, inner, receiver, ctx_arg_sole);
            quote! {
                {
                    let mut __changed = false;
                    for _ in 0..#count {
                        if !{ #inner_code } {
                            break;
                        }
                        __changed = true;
                    }
                    __changed
                }
            }
        }
        crate::lir::Schedule::Saturate(inner) => {
            let inner_code = codegen_schedule(theory, inner, receiver, ctx_arg_sole);
            quote! {
                {
                    let mut __changed = false;
                    while { #inner_code } {
                        __changed = true;
                    }
                    __changed
                }
            }
        }
        crate::lir::Schedule::Seq(items) => {
            let parts = items
                .iter()
                .map(|s| codegen_schedule(theory, s, receiver, ctx_arg_sole));
            quote! {
                {
                    let mut __changed = false;
                    #(__changed |= { #parts };)*
                    __changed
                }
            }
        }
        crate::lir::Schedule::Clear(rels) => {
            use heck::ToSnakeCase as _;
            let clears = rels.iter().filter_map(|&name| {
                let rel = theory
                    .relations
                    .iter()
                    .flatten()
                    .find(|r| r.name == name && matches!(r.kind, RelationKind::Table { .. }))?;
                let release_fn = format_ident!("release_{}", rel.name.to_snake_case());
                Some(quote! {
                    #receiver.#release_fn();
                })
            });
            quote! {
                {
                    #(#clears)*
                    false
                }
            }
        }
    }
}

fn codegen_globals_and_initial(
    theory: &Theory,
    ctx_arg_sole: &TokenStream,
) -> (Vec<TokenStream>, TVec<GlobalId, usize>, Vec<TokenStream>) {
    fn global_compute_to_expr(
        theory: &Theory,
        global_id: GlobalId,
        compute: &GlobalCompute,
        assigned_indices: &TVec<GlobalId, usize>,
    ) -> TokenStream {
        match compute {
            GlobalCompute::Literal(Literal::F64(crate::frontend::sexp::OrdF64(x))) => {
                quote! { OrdF64(#x) }
            }
            GlobalCompute::Literal(Literal::Bool(x)) => {
                quote! { #x }
            }
            GlobalCompute::Literal(Literal::I64(x)) => {
                quote! { #x }
            }
            GlobalCompute::Literal(Literal::String(x)) => {
                let x = x.0;
                quote! { IString ( #x ) }
            }
            GlobalCompute::Compute { relation, args } => {
                let relation_ = &theory.relations[relation]
                    .as_ref()
                    .expect("only LIR relations (the `Some` case) can be used in `Compute`");
                match &relation_.kind {
                    RelationKind::Global { .. } | RelationKind::SubstBest { .. } => panic!(),
                    RelationKind::ExternConst { .. } => {
                        let const_ident = ident::extern_const(relation_);
                        quote! { #const_ident }
                    }
                    RelationKind::Table { .. } => {
                        let (row, compute_row) = args
                            .iter()
                            .enumerate()
                            .map(|(i, id)| {
                                let ty = theory.global_variable_types[id];
                                let ty_ = &theory.types[ty];
                                let tmp = format_ident!("tmp{i}");
                                let idx = assigned_indices[id];
                                let field = ident::type_global(ty_);
                                (
                                    tmp.clone(),
                                    quote! {
                                        let #tmp = theory.#field.get(#idx);
                                    },
                                )
                            })
                            .collect_vecs();

                        let (last, last_compute) = {
                            let ty = theory.global_variable_types[global_id];
                            let ty_ = &theory.types[ty];
                            if ty_.is_zero_sized() {
                                (vec![], quote! {})
                            } else if ty_.is_slotted() {
                                let tmp = format_ident!("tmp_res");
                                let make_fn = ident::rel_make(relation_);
                                return quote! {
                                    {
                                        #(#compute_row)*
                                        let #tmp = theory.#make_fn(#(#row),*);
                                        #tmp
                                    }
                                };
                            } else {
                                let tmp = format_ident!("tmp_res");
                                let uf = ident::type_uf(ty_);
                                (
                                    vec![quote! { #tmp }],
                                    quote! {
                                        let #tmp = theory.uf.#uf.add_eclass();
                                    },
                                )
                            }
                        };

                        let insert_ident = ident::delta_insert_row(relation_);

                        quote! {
                            {
                                #(#compute_row)*
                                #last_compute
                                theory.delta.#insert_ident((#(#row,)* #(#last,)*));
                                #(#last)*
                            }
                        }
                    }
                    RelationKind::Primitive {
                        codegen: _,
                        out_col: _,
                        takes_uf,
                        ctx_kind,
                        return_kind,
                    } => {
                        let (row, compute_row): (Vec<_>, Vec<_>) = args
                            .iter()
                            .enumerate()
                            .map(|(i, arg)| {
                                let idx = assigned_indices[*arg];
                                let ty = theory.global_variable_types[*arg];
                                let ty_ = &theory.types[ty];
                                let field = ident::type_global(ty_);
                                let tmp = format_ident!("tmp_{i}");
                                (
                                    quote!(#tmp),
                                    quote! {
                                        let #tmp = theory.#field.get(#idx);
                                    },
                                )
                            })
                            .collect_vecs();
                        let rel = ident::rel_get(relation_);
                        let uf_arg = takes_uf.then(|| quote!(&mut theory.uf));
                        let call = query::prim_call_expr(&rel, uf_arg, *ctx_kind, &row);
                        let extract = match return_kind {
                            PrimReturnKind::Iter => quote! { #call.next().unwrap().0 },
                            PrimReturnKind::OptionVal => quote! { #call.unwrap() },
                            PrimReturnKind::DirectVal => quote! { #call },
                            PrimReturnKind::TupleVal => quote! { #call.0 },
                            PrimReturnKind::BoolPred => {
                                panic!("predicate cannot initialize global")
                            }
                        };
                        quote! {
                            {
                                #(#compute_row)*
                                #extract
                            }
                        }
                    }
                }
            }
        }
    }

    let mut map: BTreeMap<TypeId, usize> = BTreeMap::new();
    let mut assigned_indices: TVec<GlobalId, usize> = TVec::new();

    let mut uncanonicalized_globals = false;
    let canonicalization = |uncanonicalized_globals: &mut bool| {
        if *uncanonicalized_globals {
            *uncanonicalized_globals = false;
            quote! {
                theory.canonicalize(#ctx_arg_sole);
            }
        } else {
            quote! {}
        }
    };

    let read_global = |arg: GlobalId, assigned_indices: &TVec<GlobalId, usize>| -> TokenStream {
        let idx = assigned_indices[arg];
        let ty = theory.global_variable_types[arg];
        let ty_ = &theory.types[ty];
        let field = ident::type_global(ty_);
        quote! { theory.#field.get(#idx) }
    };

    let mut theory_initial: Vec<TokenStream> = theory
        .initial
        .iter()
        .map(|initial| match initial {
            Initial::Run { ruleset, steps } => {
                let steps = steps.get();
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let step_fn = match ruleset {
                    None => format_ident!("step"),
                    Some(name) => ident::ruleset_step(name),
                };
                quote! {
                    #canonicalize
                    for _ in 0..#steps { theory.#step_fn(#ctx_arg_sole); }
                }
            }
            Initial::RunSchedule(schedule) => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let code = codegen_schedule(theory, schedule, &quote!(theory), ctx_arg_sole);
                quote! {
                    #canonicalize
                    let _ = { #code };
                }
            }
            Initial::ComputeGlobal { global_id, compute } => {
                let ty = theory.global_variable_types[global_id];
                let ty_data = &theory.types[ty];

                let expr = global_compute_to_expr(theory, *global_id, compute, &assigned_indices);
                let idx = {
                    let entry = map.entry(ty).or_default();
                    let idx = *entry;
                    *entry += 1;
                    idx
                };

                uncanonicalized_globals = true;
                assigned_indices.push_expected(*global_id, idx);
                if ty_data.is_zero_sized() {
                    quote! {
                        let _ = #expr;
                    }
                } else {
                    let field = ident::type_global(ty_data);
                    quote! {
                        {
                            let __global_val = #expr;
                            theory.#field.define(#idx, __global_val);
                        }
                    }
                }
            }
            Initial::Union(lhs, rhs) => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let ty = theory.global_variable_types[*lhs];
                let ty_data = &theory.types[ty];
                let union_explicit_fn = ident::type_union_explicit(ty_data);
                let lhs_expr = read_global(*lhs, &assigned_indices);
                let rhs_expr = read_global(*rhs, &assigned_indices);
                uncanonicalized_globals = true;
                quote! {
                    #canonicalize
                    {
                        let __a = #lhs_expr;
                        let __b = #rhs_expr;
                        let _ = theory.uf.#union_explicit_fn(__a, __b, "toplevel union");
                    }
                }
            }
            Initial::Set { relation, args } => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let rel = theory.relations[*relation].as_ref().unwrap();
                let insert_ident = ident::delta_insert_row(rel);
                let vals: Vec<_> = args
                    .iter()
                    .map(|&g| read_global(g, &assigned_indices))
                    .collect();
                uncanonicalized_globals = true;
                quote! {
                    #canonicalize
                    theory.delta.#insert_ident((#(#vals,)*));
                }
            }
            Initial::Subsume { relation, args } => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let rel = theory.relations[*relation].as_ref().unwrap();
                let subsume_ident = ident::delta_subsume_row(rel);
                let vals: Vec<_> = args
                    .iter()
                    .map(|&g| read_global(g, &assigned_indices))
                    .collect();
                uncanonicalized_globals = true;
                quote! {
                    #canonicalize
                    theory.delta.#subsume_ident((#(#vals,)*));
                }
            }
            Initial::Delete { relation, args } => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let rel = theory.relations[*relation].as_ref().unwrap();
                let delete_ident = ident::delta_delete_row(rel);
                let vals: Vec<_> = args
                    .iter()
                    .map(|&g| read_global(g, &assigned_indices))
                    .collect();
                uncanonicalized_globals = true;
                quote! {
                    #canonicalize
                    theory.delta.#delete_ident((#(#vals,)*));
                }
            }
            Initial::Check {
                check_id,
                expect_fail,
                src,
            } => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let check_fn = ident::check_fn(*check_id);
                if *expect_fail {
                    quote! {
                        #canonicalize
                        assert!(!theory.#check_fn(#ctx_arg_sole), "expected check to fail: {}", #src);
                    }
                } else {
                    quote! {
                        #canonicalize
                        assert!(theory.#check_fn(#ctx_arg_sole), "check failed: {}", #src);
                    }
                }
            }
            Initial::Push(count) => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                quote! {
                    #canonicalize
                    for _ in 0..#count { theory.push(); }
                }
            }
            Initial::Pop(count) => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                quote! {
                    #canonicalize
                    for _ in 0..#count {
                        assert!(theory.pop(), "pop on empty snapshot stack");
                    }
                }
            }
            Initial::Panic(msg) => {
                quote! {
                    panic!("explicit panic: {}", #msg);
                }
            }
        })
        .collect();
    theory_initial.push(canonicalization(&mut uncanonicalized_globals));

    let global_variable_fields = map
        .keys()
        .filter_map(|ty| {
            let ty_data = &theory.types[ty];
            if ty_data.is_zero_sized() {
                None
            } else {
                let field = ident::type_global(ty_data);
                let typ = ident::type_ty(ty_data);
                Some(quote! { #field : GlobalVars<#typ>, })
            }
        })
        .collect_vec();

    (global_variable_fields, assigned_indices, theory_initial)
}

fn codegen_relation(rel: &RelationData, theory: &Theory) -> TokenStream {
    match &rel.kind {
        RelationKind::Global { .. } | RelationKind::SubstBest { .. } => quote! {},
        RelationKind::ExternConst { expr } => {
            let const_ident = ident::extern_const(rel);
            let ty_tok = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
            let expr_tok: TokenStream = expr.parse().expect("valid rust const expression");
            quote! {
                #[allow(dead_code)]
                const #const_ident: #ty_tok = #expr_tok;
            }
        }
        RelationKind::Table {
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
        } => {
            if rel.columns.iter().any(|ty| theory.types[ty].is_slotted()) {
                slotted_relation::codegen_slotted_table_relation(
                    rel,
                    theory,
                    index_to_info,
                    *can_subsume,
                    *can_delete,
                    extract_cost.is_some(),
                    *is_analysis_target,
                    *is_analysis_source,
                    *is_aggregate_target,
                    *is_aggregate_source,
                    *is_best_source,
                    *commutative,
                    bound_slots,
                )
            } else {
                table_relation::codegen_table_relation(
                    rel,
                    theory,
                    index_to_info,
                    *can_subsume,
                    *can_delete,
                    extract_cost.is_some(),
                    *is_analysis_target,
                    *is_analysis_source,
                    *is_aggregate_target,
                    *is_aggregate_source,
                    *is_best_source,
                    *commutative,
                )
            }
        }
        RelationKind::Primitive { codegen, .. } => codegen.clone(),
    }
}

mod ident {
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
}

fn codegen_typed_api(theory: &Theory) -> TokenStream {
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

struct ContainerCodegen {
    prim_wrappers: Vec<TokenStream>,
    struct_def: TokenStream,
    canonicalize_body: TokenStream,
    reset_body: TokenStream,
    api_methods: TokenStream,
}

fn codegen_containers(theory: &Theory) -> ContainerCodegen {
    use crate::lir::ContainerKind;
    use heck::ToSnakeCase as _;

    let serde_attr = serde_derive();
    let mut prim_wrappers = Vec::new();
    let mut struct_fields = Vec::new();
    let mut clear_stmts = Vec::new();
    let mut canonicalize_body = TokenStream::new();
    let mut reset_body = TokenStream::new();
    let mut api_methods = TokenStream::new();

    for spec in &theory.containers {
        let ty_data = &theory.types[spec.ty];
        let is_symbolic = matches!(ty_data.kind, TypeKind::Symbolic);
        let sort_ty = ident::type_ty(ty_data);
        let field = ident::type_uf(ty_data);
        let snake = ty_data.name.to_snake_case();
        let get_fn = format_ident!("get_{snake}");
        let intern_fn = format_ident!("intern_{snake}");

        clear_stmts.push(quote! { self.#field.clear(); });

        if !is_symbolic {
            prim_wrappers.push(quote! {
                eclass_wrapper_ty!(#serde_attr #sort_ty);
            });
        }

        let find_self_const = if is_symbolic {
            quote! { let id = self.uf.#field.find_const(id); }
        } else {
            quote! {}
        };

        match spec.kind {
            ContainerKind::Vec(elem_ty) => {
                let elem_data = &theory.types[elem_ty];
                let elem_rust = ident::type_ty(elem_data);
                let elem_is_sym = matches!(elem_data.kind, TypeKind::Symbolic);
                struct_fields.push(quote! {
                    pub #field: VecArena<#sort_ty, #elem_rust>,
                });

                if is_symbolic {
                    let elem_uf = ident::type_uf(elem_data);
                    canonicalize_body.extend(quote! {
                        progress |= self.containers.#field.canonicalize_sym(
                            &mut self.#field,
                            self.#elem_uf.num_uprooted(),
                            |x| self.#elem_uf.find(x),
                        );
                    });
                    reset_body.extend(quote! {
                        self.containers.#field.reset_uprooted();
                    });
                }

                let map_elem = if elem_is_sym {
                    let elem_uf = ident::type_uf(elem_data);
                    quote! { items.into_iter().map(|x| self.uf.#elem_uf.find(x)).collect() }
                } else {
                    quote! { items.into_iter().collect() }
                };
                let intern_call = if is_symbolic {
                    quote! { self.uf.containers.#field.intern_sym(&mut self.uf.#field, val) }
                } else {
                    quote! { self.uf.containers.#field.intern_prim(val) }
                };
                api_methods.extend(quote! {
                    #[must_use]
                    pub fn #get_fn(&self, id: #sort_ty) -> &[#elem_rust] {
                        #find_self_const
                        self.uf.containers.#field.get(id)
                    }
                    pub fn #intern_fn(&mut self, items: impl IntoIterator<Item = #elem_rust>) -> #sort_ty {
                        let val: Vec<#elem_rust> = #map_elem;
                        #intern_call
                    }
                });
            }
            ContainerKind::Set(elem_ty) => {
                let elem_data = &theory.types[elem_ty];
                let elem_rust = ident::type_ty(elem_data);
                let elem_is_sym = matches!(elem_data.kind, TypeKind::Symbolic);
                struct_fields.push(quote! {
                    pub #field: SetArena<#sort_ty, #elem_rust>,
                });

                if is_symbolic {
                    let elem_uf = ident::type_uf(elem_data);
                    canonicalize_body.extend(quote! {
                        progress |= self.containers.#field.canonicalize_sym(
                            &mut self.#field,
                            self.#elem_uf.num_uprooted(),
                            |x| self.#elem_uf.find(x),
                        );
                    });
                    reset_body.extend(quote! {
                        self.containers.#field.reset_uprooted();
                    });
                }

                let map_elem = if elem_is_sym {
                    let elem_uf = ident::type_uf(elem_data);
                    quote! { items.into_iter().map(|x| self.uf.#elem_uf.find(x)).collect() }
                } else {
                    quote! { items.into_iter().collect() }
                };
                let intern_call = if is_symbolic {
                    quote! { self.uf.containers.#field.intern_sym(&mut self.uf.#field, val) }
                } else {
                    quote! { self.uf.containers.#field.intern_prim(val) }
                };
                api_methods.extend(quote! {
                    #[must_use]
                    pub fn #get_fn(&self, id: #sort_ty) -> &std::collections::BTreeSet<#elem_rust> {
                        #find_self_const
                        self.uf.containers.#field.get(id)
                    }
                    pub fn #intern_fn(&mut self, items: impl IntoIterator<Item = #elem_rust>) -> #sort_ty {
                        let val: std::collections::BTreeSet<#elem_rust> = #map_elem;
                        #intern_call
                    }
                });
            }
            ContainerKind::Map(key_ty, val_ty) => {
                let key_data = &theory.types[key_ty];
                let val_data = &theory.types[val_ty];
                let key_rust = ident::type_ty(key_data);
                let val_rust = ident::type_ty(val_data);
                let key_is_sym = matches!(key_data.kind, TypeKind::Symbolic);
                let val_is_sym = matches!(val_data.kind, TypeKind::Symbolic);
                struct_fields.push(quote! {
                    pub #field: MapArena<#sort_ty, #key_rust, #val_rust>,
                });

                if is_symbolic {
                    let dep_uprooted = match (key_is_sym, val_is_sym) {
                        (true, true) if key_ty == val_ty => {
                            let kuf = ident::type_uf(key_data);
                            quote! { self.#kuf.num_uprooted() }
                        }
                        (true, true) => {
                            let kuf = ident::type_uf(key_data);
                            let vuf = ident::type_uf(val_data);
                            quote! { self.#kuf.num_uprooted() + self.#vuf.num_uprooted() }
                        }
                        (true, false) => {
                            let kuf = ident::type_uf(key_data);
                            quote! { self.#kuf.num_uprooted() }
                        }
                        (false, true) => {
                            let vuf = ident::type_uf(val_data);
                            quote! { self.#vuf.num_uprooted() }
                        }
                        (false, false) => quote! { 0 },
                    };
                    let canon_k = if key_is_sym {
                        let kuf = ident::type_uf(key_data);
                        quote! { MapCanonOut::Key(self.#kuf.find(k)) }
                    } else {
                        quote! { MapCanonOut::Key(k) }
                    };
                    let canon_v = if val_is_sym {
                        let vuf = ident::type_uf(val_data);
                        quote! { MapCanonOut::Val(self.#vuf.find(v)) }
                    } else {
                        quote! { MapCanonOut::Val(v) }
                    };
                    let merge_v = if val_is_sym {
                        let vuf = ident::type_uf(val_data);
                        quote! {
                            let r1 = self.#vuf.find(v1);
                            let r2 = self.#vuf.find(v2);
                            if r1 == r2 {
                                MapCanonOut::Merged(r1, false)
                            } else {
                                MapCanonOut::Merged(self.#vuf.union(r1, r2), true)
                            }
                        }
                    } else {
                        quote! { MapCanonOut::Merged(v2, false) }
                    };
                    canonicalize_body.extend(quote! {
                        progress |= self.containers.#field.canonicalize_sym(
                            &mut self.#field,
                            #dep_uprooted,
                            |op| match op {
                                MapCanonOp::CanonKey(k) => { #canon_k }
                                MapCanonOp::CanonVal(v) => { #canon_v }
                                MapCanonOp::MergeVal(v1, v2) => { #merge_v }
                            },
                        );
                    });
                    reset_body.extend(quote! {
                        self.containers.#field.reset_uprooted();
                    });
                }

                let map_k = if key_is_sym {
                    let kuf = ident::type_uf(key_data);
                    quote! { self.uf.#kuf.find(k) }
                } else {
                    quote! { k }
                };
                let map_v = if val_is_sym {
                    let vuf = ident::type_uf(val_data);
                    quote! { self.uf.#vuf.find(v) }
                } else {
                    quote! { v }
                };
                let intern_call = if is_symbolic {
                    quote! { self.uf.containers.#field.intern_sym(&mut self.uf.#field, val) }
                } else {
                    quote! { self.uf.containers.#field.intern_prim(val) }
                };
                api_methods.extend(quote! {
                    #[must_use]
                    pub fn #get_fn(&self, id: #sort_ty) -> &std::collections::BTreeMap<#key_rust, #val_rust> {
                        #find_self_const
                        self.uf.containers.#field.get(id)
                    }
                    pub fn #intern_fn(&mut self, items: impl IntoIterator<Item = (#key_rust, #val_rust)>) -> #sort_ty {
                        let val: std::collections::BTreeMap<#key_rust, #val_rust> = items
                            .into_iter()
                            .map(|(k, v)| (#map_k, #map_v))
                            .collect();
                        #intern_call
                    }
                });
            }
        }
    }

    let struct_def = quote! {
        #[allow(unreachable_pub, unnameable_types)]
        #[derive(Clone, Debug, Default)]
        #serde_attr
        pub struct Containers {
            #(#struct_fields)*
        }
        #[allow(unreachable_pub, dead_code)]
        impl Containers {
            fn clear(&mut self) {
                #(#clear_stmts)*
            }
        }
    };

    ContainerCodegen {
        prim_wrappers,
        struct_def,
        canonicalize_body,
        reset_body,
        api_methods,
    }
}
