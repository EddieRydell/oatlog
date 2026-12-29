//! All query plan *choices* occur here.
use crate::{
    hir::{self, RelationTy},
    ids::{ColumnId, ImplicitRuleId, IndexId, RelationId},
    index_selection, lir, tir,
    typed_set::TSet,
    typed_vec::{TVec, tvec},
};
use std::collections::{BTreeMap, BTreeSet};

/// Returns `lir::Theory` and `hir::Theory` since the `hir::Theory` is modified when
/// emitted.
pub(crate) fn emit_lir_theory(theory: hir::Theory) -> (hir::Theory, tir::Trie, lir::Theory) {
    let non_new_relations = theory.relations.len();

    let mut table_uses: TVec<RelationId, TSet<IndexId, BTreeSet<ColumnId>>> =
        tvec![TSet::new(); non_new_relations];

    let default_rules: Vec<_> = theory
        .symbolic_rules
        .iter()
        .filter(|r| r.meta.ruleset.is_none())
        .cloned()
        .collect();

    let (tir, mut lir_variables, mut tries) = if default_rules.is_empty() {
        (tir::Trie::default(), TVec::new(), Vec::new())
    } else {
        let (mut variables, trie) = tir::schedule_rules(default_rules, &theory.relations);
        let (lir_tries, variables) =
            tir::lowering(&trie, &mut variables, &theory.relations, &mut table_uses);
        (trie, variables, lir_tries)
    };

    let mut named_rulesets: Vec<lir::RulesetPlan> = theory
        .rulesets
        .iter()
        .map(|&name| {
            let rules: Vec<_> = theory
                .symbolic_rules
                .iter()
                .filter(|r| r.meta.ruleset == Some(name))
                .cloned()
                .collect();
            let custom_rules: Vec<lir::CustomRule> = theory
                .custom_rules
                .iter()
                .filter(|cr| cr.ruleset == Some(name))
                .map(|cr| lir::CustomRule {
                    fn_path: cr.fn_path,
                    triggers: cr.triggers.clone(),
                })
                .collect();
            let confluent = theory.confluent_rulesets.contains(name);
            if rules.is_empty() {
                lir::RulesetPlan {
                    name,
                    confluent,
                    rule_variables: TVec::new(),
                    rule_tries: Vec::new(),
                    custom_rules,
                }
            } else {
                let (mut variables, trie) = tir::schedule_rules(rules, &theory.relations);
                let (rule_tries, rule_variables) =
                    tir::lowering(&trie, &mut variables, &theory.relations, &mut table_uses);
                lir::RulesetPlan {
                    name,
                    confluent,
                    rule_variables,
                    rule_tries,
                    custom_rules,
                }
            }
        })
        .collect();

    let mut check_plans: Vec<lir::CheckPlan> = theory
        .check_rules
        .iter()
        .map(|rule| {
            if rule.atoms.is_empty() {
                lir::CheckPlan {
                    rule_variables: TVec::new(),
                    rule_tries: Vec::new(),
                }
            } else {
                let (mut variables, trie) =
                    tir::schedule_rules(vec![rule.clone()], &theory.relations);
                let (rule_tries, rule_variables) =
                    tir::lowering(&trie, &mut variables, &theory.relations, &mut table_uses);
                lir::CheckPlan {
                    rule_variables,
                    rule_tries,
                }
            }
        })
        .collect();

    let mut table_index_remap: TVec<RelationId, TVec<IndexId, IndexId>> =
        table_uses.new_same_size();

    let mut table_can_subsume: TVec<RelationId, bool> = tvec![false; non_new_relations];
    let mut table_can_delete: TVec<RelationId, bool> = tvec![false; non_new_relations];
    let mut table_is_analysis_target: TVec<RelationId, bool> = tvec![false; non_new_relations];
    let mut table_is_analysis_source: TVec<RelationId, bool> = tvec![false; non_new_relations];
    let mut table_is_aggregate_target: TVec<RelationId, bool> = tvec![false; non_new_relations];
    let mut table_is_aggregate_source: TVec<RelationId, bool> = tvec![false; non_new_relations];
    let mut table_is_best_source: TVec<RelationId, bool> = tvec![false; non_new_relations];
    for analysis in &theory.analyses {
        table_is_analysis_target[analysis.analysis_rel] = true;
        for hook in &analysis.hooks {
            table_is_analysis_source[hook.ctor_rel] = true;
        }
    }
    for conf in &theory.confluents {
        table_is_analysis_target[conf.analysis_rel] = true;
        for hook in &conf.hooks {
            table_can_subsume[hook.ctor_rel] = true;
            table_is_analysis_source[hook.ctor_rel] = true;
        }
    }
    for agg in &theory.aggregates {
        table_is_aggregate_target[agg.target_rel] = true;
        table_is_aggregate_source[agg.source_rel] = true;
    }
    for best in &theory.best_enodes {
        if let Some(a) = best.analysis_rel {
            table_is_analysis_target[a] = true;
        }
        for &(_, best_rel) in &best.best_rels {
            table_is_aggregate_target[best_rel] = true;
        }
        for (rel_id, rel) in theory.relations.iter_enumerate() {
            if matches!(rel.kind, hir::RelationTy::Table)
                && rel.extract_cost.is_some()
                && rel.implicit_rules.len() == 1
                && let Some(im) = rel.implicit_rules.iter().next()
                && im.out.len() == 1
                && let Some(&out_col) = im.out.keys().next()
                && rel.columns[out_col] == best.sort
            {
                table_is_best_source[rel_id] = true;
            }
        }
    }
    for rule in &theory.symbolic_rules {
        for &(rel, _) in &rule.subsume {
            table_can_subsume[rel] = true;
        }
        for &(rel, _) in &rule.delete {
            table_can_delete[rel] = true;
        }
    }
    for initial in &theory.initial {
        match initial {
            lir::Initial::Subsume { relation, .. } => {
                table_can_subsume[*relation] = true;
            }
            lir::Initial::Delete { relation, .. } => {
                table_can_delete[*relation] = true;
            }
            _ => {}
        }
    }

    // compute indexes for relations.
    let mut lir_relations: TVec<RelationId, Option<lir::RelationData>> = TVec::new();
    for relation_id in theory.relations.enumerate() {
        let relation = &theory.relations[relation_id];
        match &relation.kind {
            RelationTy::Alias { .. } => unimplemented!("alias relations not implemented"),
            RelationTy::Global { id } => {
                let ty = theory.global_types[id];
                let lir_relation = lir::RelationData::new_global(None, ty, *id);
                lir_relations.push_expected(relation_id, Some(lir_relation));
            }
            RelationTy::ExternConst { expr } => {
                let ty = relation.columns[ColumnId(0)];
                let lir_relation = lir::RelationData::new_extern_const(relation.name, ty, expr);
                lir_relations.push_expected(relation_id, Some(lir_relation));
            }
            RelationTy::SubstBest { sort } => {
                let lir_relation = lir::RelationData::new_subst_best(relation.name, *sort);
                lir_relations.push_expected(relation_id, Some(lir_relation));
            }
            RelationTy::Primitive {
                syn,
                ident,
                takes_uf,
                ctx_kind,
                return_kind,
            } => {
                let out_col = relation.implicit_rules[ImplicitRuleId(0)]
                    .out
                    .iter()
                    .next()
                    .map(|(col, _)| *col);
                let lir_relation = lir::RelationData::new_primitive(
                    ident,
                    relation.columns.clone(),
                    syn.clone(),
                    out_col,
                    *takes_uf,
                    *ctx_kind,
                    *return_kind,
                );
                lir_relations.push_expected(relation_id, Some(lir_relation));
            }
            RelationTy::Forall { ty: _ } => {
                // Forall relations are implicitly created as a feature of `runtime::UnionFind`
                lir_relations.push_expected(relation_id, None);
                unreachable!(
                    "After hir-optimization removing unused Forall, it seems to never be emitted as LIR"
                );
            }
            RelationTy::Table => {
                let uses = &mut table_uses[relation_id];

                // If we lack any FD, we require a key on all columns to construct `new` in `update_finalize`.
                // TODO: think about how this can be relaxed.
                if relation.implicit_rules.len() == 0 {
                    let _: IndexId =
                        uses.insert(relation.columns.enumerate().collect::<BTreeSet<ColumnId>>());
                }

                let col_is_eclass: Vec<bool> = relation
                    .columns
                    .iter()
                    .map(|&ty_id| {
                        !matches!(theory.types[ty_id].kind, hir::TypeKind::Primitive { .. })
                    })
                    .collect();
                let col_is_slot: Vec<bool> = relation
                    .columns
                    .iter()
                    .map(|&ty_id| theory.types[ty_id].name == "Slot")
                    .collect();
                let (use_assignment, indexes): (
                    BTreeMap<BTreeSet<ColumnId>, IndexId>,
                    TVec<IndexId, lir::IndexInfo>,
                ) = index_selection::index_selection(
                    relation.columns.len(),
                    uses.to_set(),
                    relation.implicit_rules.inner(),
                    &col_is_eclass,
                    &col_is_slot,
                );

                let lir_relation = lir::RelationData::new_table(
                    relation.name,
                    relation.columns.clone(),
                    indexes,
                    table_can_subsume[relation_id],
                    table_can_delete[relation_id],
                    relation.extract_cost,
                    table_is_analysis_target[relation_id],
                    table_is_analysis_source[relation_id],
                    table_is_aggregate_target[relation_id],
                    table_is_aggregate_source[relation_id],
                    table_is_best_source[relation_id],
                    relation.commutative,
                    relation.bound_slots.clone(),
                );
                lir_relations.push_expected(relation_id, Some(lir_relation));

                table_index_remap[relation_id] = uses
                    .as_tvec()
                    .map(|colset: &BTreeSet<ColumnId>| use_assignment[colset]);
            }
        }
    }
    fn fixup_trie_index_ids(
        tries: &mut [lir::RuleTrie],
        remap: &TVec<RelationId, TVec<IndexId, IndexId>>,
    ) {
        for t in tries {
            match &mut t.premise {
                lir::Premise::Relation {
                    relation,
                    kind:
                        lir::PremiseKind::Join { index, .. } | lir::PremiseKind::SemiJoin { index, .. },
                    ..
                } if *index != IndexId::bogus() => *index = remap[*relation][index.unbase()],
                _ => {}
            }
            for a in &mut t.actions {
                match a {
                    lir::Action::Entry {
                        relation,
                        args: _,
                        index,
                    } if *index != IndexId::bogus() => *index = remap[*relation][index.unbase()],
                    _ => {}
                }
            }
            fixup_trie_index_ids(&mut t.then, remap);
        }
    }
    fixup_trie_index_ids(&mut tries, &table_index_remap);
    for plan in &mut named_rulesets {
        fixup_trie_index_ids(&mut plan.rule_tries, &table_index_remap);
    }
    for plan in &mut check_plans {
        fixup_trie_index_ids(&mut plan.rule_tries, &table_index_remap);
    }

    let types = theory
        .types
        .iter()
        .map(|x| match x.kind {
            hir::TypeKind::Symbolic => lir::TypeData::new_symbolic(x.name),
            hir::TypeKind::Slotted => lir::TypeData::new_slotted(x.name),
            hir::TypeKind::Primitive {
                type_path,
                repr_u32,
            } => lir::TypeData::new_primitive(x.name, type_path, repr_u32),
        })
        .collect();

    remove_variable_collisions(lir_variables.inner_mut().as_mut_slice());
    for plan in &mut named_rulesets {
        remove_variable_collisions(plan.rule_variables.inner_mut().as_mut_slice());
    }
    for plan in &mut check_plans {
        remove_variable_collisions(plan.rule_variables.inner_mut().as_mut_slice());
    }

    let default_custom_rules: Vec<lir::CustomRule> = theory
        .custom_rules
        .iter()
        .filter(|cr| cr.ruleset.is_none())
        .map(|cr| lir::CustomRule {
            fn_path: cr.fn_path,
            triggers: cr.triggers.clone(),
        })
        .collect();

    let lir_theory = lir::Theory {
        name: theory.name,
        types,
        containers: theory.containers.clone(),
        analyses: theory.analyses.clone(),
        confluents: theory.confluents.clone(),
        aggregates: theory.aggregates.clone(),
        best_enodes: theory.best_enodes.clone(),
        relations: lir_relations,
        global_variable_types: theory.global_types.clone(),
        named_globals: theory.named_globals.clone(),
        named_schedules: theory.named_schedules.clone(),
        context_ty: theory.context_ty,
        emit_budget: theory.emit_budget,
        rule_variables: lir_variables,
        rule_tries: tries,
        default_custom_rules,
        named_rulesets,
        check_plans,
        initial: theory.initial.clone(),
        interner: theory.interner.clone(),
    };

    (theory, tir, lir_theory)
}

fn remove_variable_collisions(s: &mut [lir::VariableData]) {
    let mut used: BTreeSet<String> = BTreeSet::new();

    for s in s {
        // to handle variable names like "__42" that would get turned into literals.
        // TODO: do something nicer here.
        let base = format!("q{}", s.name).leak();
        s.name = base;
        if used.insert((*base).to_string()) {
            continue;
        }
        for i in 2.. {
            let candidate = format!("{base}_{i}");
            if used.insert(candidate.to_string()) {
                s.name = candidate.leak();
                break;
            }
        }
    }
}
