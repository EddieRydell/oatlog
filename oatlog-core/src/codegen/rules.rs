use crate::{
    codegen::{CodegenCtx, ident, query},
    ids::{ColumnId, GlobalId, IndexId, RelationId, TypeId, VariableId},
    lir::{CustomRule, IndexInfo, Premise, PremiseKind, RelationData, RelationKind, RuleTrie, Theory, VariableData},
    typed_vec::TVec,
};
use proc_macro2::{Group, Ident, TokenStream, TokenTree};
use quote::{format_ident, quote};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) const MAX_BRANCH_TRIE_SIZE: usize = 48;
pub(crate) const NUM_CGU_SHARDS: usize = 16;

pub(crate) struct CguShards<'a> {
    theory: &'a Theory,
    theory_ty: Ident,
    self_ident: Ident,
    pub(crate) enabled: bool,
    shards: Vec<Vec<TokenStream>>,
    next_shard: usize,
    pub(crate) inline_methods: Vec<TokenStream>,
}

impl<'a> CguShards<'a> {
    pub(crate) fn new(theory: &'a Theory, total_branch_helpers: usize) -> Self {
        Self {
            theory,
            theory_ty: ident::theory_ty(theory),
            self_ident: format_ident!("__oatlog_self"),
            enabled: total_branch_helpers >= NUM_CGU_SHARDS,
            shards: vec![Vec::new(); NUM_CGU_SHARDS],
            next_shard: 0,
            inline_methods: Vec::new(),
        }
    }

    /// Emit a helper method (either as a `pub(super) fn` in a CGU shard module or as an
    /// inline `fn` on `Theory`) and return the call expression from inside `impl Theory`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn emit_helper(
        &mut self,
        attrs: TokenStream,
        name: &Ident,
        extra_params: TokenStream,
        ret_ty: TokenStream,
        body: TokenStream,
        call_args: TokenStream,
        advance_shard: bool,
    ) -> TokenStream {
        if self.enabled {
            let shard = self.next_shard % NUM_CGU_SHARDS;
            if advance_shard {
                self.next_shard += 1;
            }
            let shard_mod = ident::cgu_shard(self.theory, shard);
            let self_ident = &self.self_ident;
            let theory_ty = &self.theory_ty;
            let free_body = replace_self_ident(body, self_ident);
            self.shards[shard].push(quote! {
                #attrs
                #[inline(never)]
                pub(super) fn #name(#self_ident: &mut #theory_ty #extra_params) #ret_ty {
                    #free_body
                }
            });
            quote! { #shard_mod::#name(self #call_args) }
        } else {
            self.inline_methods.push(quote! {
                #attrs
                #[inline(never)]
                fn #name(&mut self #extra_params) #ret_ty {
                    #body
                }
            });
            quote! { self.#name(#call_args) }
        }
    }

    pub(crate) fn into_shard_mods(self) -> Vec<TokenStream> {
        if !self.enabled {
            return Vec::new();
        }
        self.shards
            .into_iter()
            .enumerate()
            .filter(|(_, fns)| !fns.is_empty())
            .map(|(idx, fns)| {
                let mod_ident = ident::cgu_shard(self.theory, idx);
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
    }
}

pub(crate) fn replace_self_ident(ts: TokenStream, replacement: &Ident) -> TokenStream {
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

fn trie_size(trie: &RuleTrie) -> usize {
    1 + trie.actions.len() + trie.then.iter().map(trie_size).sum::<usize>()
}

pub(crate) fn split_large_tries(tries: &[RuleTrie], max_size: usize) -> Vec<RuleTrie> {
    let mut out = Vec::new();
    for trie in tries {
        split_trie_rec(trie, max_size, &mut out);
    }
    out
}

fn split_trie_rec(trie: &RuleTrie, max_size: usize, out: &mut Vec<RuleTrie>) {
    // Never duplicate a `Forall` node because `take_new()` drains on first pass.
    if matches!(trie.premise, Premise::Forall { .. })
        || !trie.actions.is_empty()
        || trie.then.is_empty()
        || trie_size(trie) <= max_size
    {
        out.push(trie.clone());
        return;
    }

    if trie.then.len() == 1 {
        let mut child_parts = Vec::new();
        split_trie_rec(&trie.then[0], max_size.saturating_sub(1).max(1), &mut child_parts);
        for part in child_parts {
            out.push(RuleTrie {
                premise: trie.premise.clone(),
                meta: trie.meta,
                actions: Vec::new(),
                then: vec![part],
            });
        }
        return;
    }

    let mut chunk: Vec<RuleTrie> = Vec::new();
    let mut chunk_size = 1usize;
    let flush = |chunk: &mut Vec<RuleTrie>, out: &mut Vec<RuleTrie>| {
        if chunk.is_empty() {
            return;
        }
        if chunk.len() == 1 && trie_size(&chunk[0]) > max_size {
            let mut sub_parts = Vec::new();
            split_trie_rec(&chunk[0], max_size.saturating_sub(1).max(1), &mut sub_parts);
            for part in sub_parts {
                out.push(RuleTrie {
                    premise: trie.premise.clone(),
                    meta: trie.meta,
                    actions: Vec::new(),
                    then: vec![part],
                });
            }
            chunk.clear();
        } else {
            out.push(RuleTrie {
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
                out.push(RuleTrie {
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

fn collect_non_fd_indexes(
    tries: &[RuleTrie],
    relations: &TVec<RelationId, Option<RelationData>>,
    best_direct: &BTreeMap<RelationId, query::BestRelDirectInfo>,
    bound_vars: &mut BTreeSet<VariableId>,
    out: &mut BTreeSet<(RelationId, IndexId)>,
) {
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

pub(crate) fn deferred_index_calls(
    tries: &[RuleTrie],
    relations: &TVec<RelationId, Option<RelationData>>,
    best_direct: &BTreeMap<RelationId, query::BestRelDirectInfo>,
) -> Vec<TokenStream> {
    let mut needed_indexes = BTreeSet::new();
    let mut bound_vars = BTreeSet::new();
    collect_non_fd_indexes(tries, relations, best_direct, &mut bound_vars, &mut needed_indexes);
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
    relations: BTreeSet<RelationId>,
    uf_types: BTreeSet<TypeId>,
}

fn collect_trie_triggers(
    trie: &RuleTrie,
    variables: &TVec<VariableId, VariableData>,
    out: &mut TriggerSet,
) -> bool {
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

pub(crate) fn trigger_condition(
    tries: &[RuleTrie],
    variables: &TVec<VariableId, VariableData>,
    theory: &Theory,
    global_idx: &TVec<GlobalId, usize>,
    best_direct: &BTreeMap<RelationId, query::BestRelDirectInfo>,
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

pub(crate) fn codegen_custom_rule_calls(
    custom_rules: &[CustomRule],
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
                quote! { #fn_tok(self, since #ctx_arg_pass); }
            } else {
                let trig_vars: Vec<Ident> = cr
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

pub(crate) fn combine_trigger_with_custom(
    base_cond: Option<TokenStream>,
    rule_tries_empty: bool,
    custom_rules: &[CustomRule],
    theory: &Theory,
) -> Option<TokenStream> {
    if custom_rules.is_empty() {
        return base_cond;
    }
    if custom_rules.iter().any(|cr| cr.triggers.is_empty()) {
        return None;
    }
    let mut trig_set: BTreeSet<RelationId> = BTreeSet::new();
    for cr in custom_rules {
        trig_set.extend(cr.triggers.iter().copied());
    }
    let trig_vars: Vec<Ident> = trig_set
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

/// Emit `step`, `step_capped`, `apply`, optional `sync`, and optional budgeted/stats methods
/// for either the default ruleset (`name: None`) or a named ruleset (`name: Some(...)`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn codegen_ruleset_methods(
    ctx: &CodegenCtx<'_>,
    name: Option<&'static str>,
    rule_tries: &[RuleTrie],
    split_tries: &[RuleTrie],
    rule_variables: &TVec<VariableId, VariableData>,
    custom_rules: &[CustomRule],
    global_idx: &TVec<GlobalId, usize>,
    best_direct: &BTreeMap<RelationId, query::BestRelDirectInfo>,
    subst_best_info: &BTreeMap<TypeId, query::SubstBestCodegenInfo>,
    shards: &mut CguShards<'_>,
) -> TokenStream {
    let theory = ctx.theory;
    let ctx_param_decl = &ctx.ctx_param_decl;
    let ctx_arg_pass = &ctx.ctx_arg_pass;
    let ctx_arg_sole = &ctx.ctx_arg_sole;

    let (last_run_field, step_fn, step_capped_fn, apply_fn, stats_key, sync_method) = match name {
        None => (
            format_ident!("last_run"),
            format_ident!("step"),
            format_ident!("step_capped"),
            format_ident!("apply_rules"),
            "",
            quote! {},
        ),
        Some(n) => {
            let lr = ident::ruleset_last_run(n);
            let step = ident::ruleset_step(n);
            let sync_fn = ident::ruleset_sync(n);
            let sync = quote! {
                #[allow(unreachable_pub)]
                pub fn #sync_fn(&mut self) {
                    self.#lr = self.latest_timestamp;
                }
            };
            (
                lr,
                step.clone(),
                format_ident!("{step}_capped"),
                ident::ruleset_apply(n),
                n,
                sync,
            )
        }
    };

    let custom_calls = codegen_custom_rule_calls(custom_rules, theory, ctx_arg_pass);
    let early_skip_cond = combine_trigger_with_custom(
        trigger_condition(rule_tries, rule_variables, theory, global_idx, best_direct),
        rule_tries.is_empty(),
        custom_rules,
        theory,
    );
    let early_skip = early_skip_cond.as_ref().map_or_else(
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
    let capped_early_skip = early_skip_cond.as_ref().map_or_else(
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
                variables: rule_variables,
                variables_bound: &mut rule_variables.new_same_size(),
                variable_bindings: Vec::new(),
                global_variable_types: &theory.global_variable_types,
                global_idx,
                best_direct,
                subst_best: subst_best_info,
                budgeted: false,
                check_cap: true,
            }
            .codegen(trie);
            let helper = format_ident!("{apply_fn}_branch_{idx}");
            let branch_deferred =
                deferred_index_calls(std::slice::from_ref(trie), &theory.relations, best_direct);
            let invoke = shards.emit_helper(
                quote! { #[allow(unused_variables, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)] },
                &helper,
                quote! { , since: TimeStamp #ctx_param_decl },
                quote! {},
                body,
                quote! { , since #ctx_arg_pass },
                true,
            );
            // `emit_helper` passes leading comma in call_args for free fn vs no leading comma for self.
            let invoke_stmt = if shards.enabled {
                quote! { #invoke; }
            } else {
                quote! { self.#helper(since #ctx_arg_pass); }
            };
            let cap_guard = quote! {
                if self.match_cap != 0 && self.match_count > self.match_cap {
                    return;
                }
            };
            match trigger_condition(
                std::slice::from_ref(trie),
                rule_variables,
                theory,
                global_idx,
                best_direct,
            ) {
                Some(cond) => quote! {
                    #cap_guard
                    if #cond {
                        #(#branch_deferred)*
                        #invoke_stmt
                    }
                },
                None => quote! {
                    #cap_guard
                    #(#branch_deferred)*
                    #invoke_stmt
                },
            }
        })
        .collect();

    let budgeted_methods = if theory.emit_budget {
        let (step_stats_fn, run_budget_fn, apply_budgeted_fn, deferred_stmts) = match name {
            None => (
                format_ident!("step_with_stats"),
                format_ident!("run_with_budget"),
                format_ident!("apply_rules_budgeted"),
                quote! { self.deferred_update(); },
            ),
            Some(n) => {
                let defs = deferred_index_calls(rule_tries, &theory.relations, best_direct);
                (
                    ident::ruleset_step_stats(n),
                    ident::ruleset_run_budget(n),
                    ident::ruleset_apply_budgeted(n),
                    quote! { #(#defs)* },
                )
            }
        };
        let b_calls: Vec<TokenStream> = split_tries
            .iter()
            .enumerate()
            .map(|(idx, trie)| {
                let body = query::CodegenRuleTrieCtx {
                    types: &theory.types,
                    relations: &theory.relations,
                    variables: rule_variables,
                    variables_bound: &mut rule_variables.new_same_size(),
                    variable_bindings: Vec::new(),
                    global_variable_types: &theory.global_variable_types,
                    global_idx,
                    best_direct,
                    subst_best: subst_best_info,
                    budgeted: true,
                    check_cap: false,
                }
                .codegen(trie);
                let helper = format_ident!("{apply_budgeted_fn}_branch_{idx}");
                let wrapped_body = quote! {
                    'oatlog_apply: {
                        #body
                        return true;
                    }
                    false
                };
                let invoke = shards.emit_helper(
                    quote! { #[allow(unused_variables, unused_labels, irrefutable_let_patterns, clippy::unwrap_used, clippy::panic)] },
                    &helper,
                    quote! {
                        , since: TimeStamp,
                        __budget: &mut MatchBudget,
                        mut __stats: Option<&mut TheoryStats>
                        #ctx_param_decl
                    },
                    quote! { -> bool },
                    wrapped_body,
                    quote! { , since, __budget, __stats.as_deref_mut() #ctx_arg_pass },
                    true,
                );
                let call_expr = if shards.enabled {
                    invoke
                } else {
                    quote! { self.#helper(since, __budget, __stats.as_deref_mut() #ctx_arg_pass) }
                };
                quote! {
                    if !#call_expr {
                        return;
                    }
                }
            })
            .collect();
        quote! {
            #[allow(unreachable_pub)]
            #[inline(never)]
            pub fn #step_stats_fn(&mut self, stats: &mut TheoryStats #ctx_param_decl) -> bool {
                let since = self.#last_run_field;
                self.#last_run_field = self.latest_timestamp;
                #deferred_stmts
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
                    #deferred_stmts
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

    let record_apply_stats = if name.is_some() {
        quote! {
            let __t0 = runtime::STATS_ENABLED.then(std::time::Instant::now);
            self.#apply_fn(since #ctx_arg_pass);
            if let Some(__t0) = __t0 {
                let __dt = __t0.elapsed();
                self.stats.apply_time += __dt;
                *self.stats.ruleset_apply_time.entry(#stats_key).or_default() += __dt;
            }
        }
    } else {
        quote! { self.#apply_fn(since #ctx_arg_pass); }
    };

    quote! {
        #sync_method
        #[allow(unreachable_pub)]
        pub fn #step_fn(&mut self #ctx_param_decl) -> bool {
            if runtime::STATS_ENABLED {
                *self.stats.ruleset_steps.entry(#stats_key).or_insert(0) += 1;
            }
            let since = self.#last_run_field;
            #early_skip
            self.#last_run_field = self.latest_timestamp;
            #record_apply_stats
            self.canonicalize(#ctx_arg_sole)
        }
        #[allow(dead_code, unreachable_pub)]
        pub fn #step_capped_fn(&mut self, max_matches: usize #ctx_param_decl) -> (bool, bool) {
            if runtime::STATS_ENABLED {
                *self.stats.ruleset_steps.entry(#stats_key).or_insert(0) += 1;
            }
            let since = self.#last_run_field;
            #capped_early_skip
            self.#last_run_field = self.latest_timestamp;
            self.match_cap = max_matches;
            self.match_count = 0;
            #record_apply_stats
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
        #budgeted_methods
    }
}

pub(crate) fn codegen_check_methods(
    ctx: &CodegenCtx<'_>,
    global_idx: &TVec<GlobalId, usize>,
    best_direct: &BTreeMap<RelationId, query::BestRelDirectInfo>,
    subst_best_info: &BTreeMap<TypeId, query::SubstBestCodegenInfo>,
) -> Vec<TokenStream> {
    let theory = ctx.theory;
    let ctx_param_decl = &ctx.ctx_param_decl;
    theory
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
                        global_idx,
                        best_direct,
                        subst_best: subst_best_info,
                        budgeted: false,
                        check_cap: false,
                    }
                    .codegen(trie)
                })
                .collect();
            let deferred_calls =
                deferred_index_calls(&plan.rule_tries, &theory.relations, best_direct);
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
        .collect()
}
