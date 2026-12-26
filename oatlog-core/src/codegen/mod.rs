use crate::{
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

fn collect_non_fd_relations(
    tries: &[crate::lir::RuleTrie],
    relations: &crate::typed_vec::TVec<crate::ids::RelationId, Option<RelationData>>,
    out: &mut BTreeSet<crate::ids::RelationId>,
) {
    use crate::lir::{IndexInfo, Premise, PremiseKind};
    for trie in tries {
        if let Premise::Relation {
            relation,
            kind: PremiseKind::Join { index, .. } | PremiseKind::SemiJoin { index },
            ..
        } = &trie.premise
            && let Some(rel) = relations[*relation].as_ref()
            && let RelationKind::Table { index_to_info, .. } = &rel.kind
            && matches!(index_to_info[*index], IndexInfo::NonFd { .. })
        {
            out.insert(*relation);
        }
        collect_non_fd_relations(&trie.then, relations, out);
    }
}

pub(crate) fn codegen(theory: &Theory) -> TokenStream {
    let (uf_ident, uf_ty, uf_ty_names) = theory
        .types
        .iter()
        .filter_map(|type_| match type_.kind {
            TypeKind::Primitive { type_path: _ } => None,
            TypeKind::Symbolic => Some((ident::type_uf(type_), ident::type_ty(type_), type_.name)),
        })
        .collect_vecs();

    let (global_variable_fields, global_variables_map, theory_initial) =
        codegen_globals_and_initial(theory);

    let relations = theory
        .relations
        .iter()
        .filter_map(|rel| Some(codegen_relation(rel.as_ref()?, theory)))
        .collect_vec();

    let rule_contents: TokenStream = theory
        .rule_tries
        .iter()
        .map(|trie| {
            query::CodegenRuleTrieCtx {
                types: &theory.types,
                relations: &theory.relations,
                variables: &theory.rule_variables,

                variables_bound: &mut theory.rule_variables.new_same_size(),
                variable_bindings: Vec::new(),
                global_variable_types: &theory.global_variable_types,
                global_idx: &global_variables_map,
                budgeted: false,
            }
            .codegen(trie)
        })
        .collect();

    let rule_contents_budgeted: TokenStream = theory
        .rule_tries
        .iter()
        .map(|trie| {
            query::CodegenRuleTrieCtx {
                types: &theory.types,
                relations: &theory.relations,
                variables: &theory.rule_variables,

                variables_bound: &mut theory.rule_variables.new_same_size(),
                variable_bindings: Vec::new(),
                global_variable_types: &theory.global_variable_types,
                global_idx: &global_variables_map,
                budgeted: true,
            }
            .codegen(trie)
        })
        .collect();

    let (named_ruleset_fields, named_ruleset_methods): (Vec<TokenStream>, Vec<TokenStream>) =
        theory
            .named_rulesets
            .iter()
            .map(|plan| {
                let last_run_field = ident::ruleset_last_run(plan.name);
                let step_fn = ident::ruleset_step(plan.name);
                let step_stats_fn = ident::ruleset_step_stats(plan.name);
                let run_budget_fn = ident::ruleset_run_budget(plan.name);
                let apply_fn = ident::ruleset_apply(plan.name);
                let apply_budgeted_fn = ident::ruleset_apply_budgeted(plan.name);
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
                            budgeted: false,
                        }
                        .codegen(trie)
                    })
                    .collect();
                let contents_budgeted: TokenStream = plan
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
                            budgeted: true,
                        }
                        .codegen(trie)
                    })
                    .collect();

                let mut needed_rels = BTreeSet::new();
                collect_non_fd_relations(&plan.rule_tries, &theory.relations, &mut needed_rels);
                let needed_rel_idents: Vec<_> = needed_rels
                    .into_iter()
                    .filter_map(|id| theory.relations[id].as_ref())
                    .map(ident::rel_var)
                    .collect();

                let field = quote! { #last_run_field: TimeStamp, };
                let methods = quote! {
                    #[allow(unreachable_pub)]
                    pub fn #step_fn(&mut self) -> bool {
                        let since = self.#last_run_field;
                        self.#last_run_field = self.latest_timestamp;
                        #(self.#needed_rel_idents.deferred_update();)*
                        self.#apply_fn(since);
                        self.canonicalize()
                    }
                    #[allow(unreachable_pub)]
                    pub fn #step_stats_fn(&mut self, stats: &mut TheoryStats) -> bool {
                        let since = self.#last_run_field;
                        self.#last_run_field = self.latest_timestamp;
                        #(self.#needed_rel_idents.deferred_update();)*
                        let mut budget = MatchBudget::unlimited();
                        let t0 = std::time::Instant::now();
                        self.#apply_budgeted_fn(since, &mut budget, Some(stats));
                        stats.apply_time += t0.elapsed();
                        let t1 = std::time::Instant::now();
                        let changed = self.canonicalize();
                        stats.canonicalize_time += t1.elapsed();
                        stats.steps += 1;
                        changed
                    }
                    #[allow(unreachable_pub)]
                    pub fn #run_budget_fn(&mut self, budget: &RunBudget) -> RunReport {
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
                            #(self.#needed_rel_idents.deferred_update();)*
                            let t0 = std::time::Instant::now();
                            self.#apply_budgeted_fn(since, &mut match_budget, Some(&mut stats));
                            stats.apply_time += t0.elapsed();
                            let t1 = std::time::Instant::now();
                            let changed = self.canonicalize();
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
                    #[allow(unreachable_pub, unused_variables, clippy::unwrap_used, clippy::panic)]
                    #[inline(never)]
                    pub fn #apply_fn(&mut self, since: TimeStamp) {
                        #contents
                    }
                    #[allow(unreachable_pub, unused_variables, unused_labels, clippy::unwrap_used, clippy::panic)]
                    #[inline(never)]
                    pub fn #apply_budgeted_fn(
                        &mut self,
                        since: TimeStamp,
                        __budget: &mut MatchBudget,
                        mut __stats: Option<&mut TheoryStats>,
                    ) {
                        'oatlog_apply: {
                            #contents_budgeted
                        }
                    }
                };
                (field, methods)
            })
            .unzip();

    let check_methods: Vec<TokenStream> = theory
        .check_plans
        .iter()
        .enumerate()
        .map(|(check_id, plan)| {
            let check_fn = ident::check_fn(check_id);
            if plan.rule_tries.is_empty() {
                return quote! {
                    #[allow(unreachable_pub)]
                    pub fn #check_fn(&mut self) -> bool {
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
                        budgeted: false,
                    }
                    .codegen(trie)
                })
                .collect();
            let mut needed_rels = BTreeSet::new();
            collect_non_fd_relations(&plan.rule_tries, &theory.relations, &mut needed_rels);
            let needed_rel_idents: Vec<_> = needed_rels
                .into_iter()
                .filter_map(|id| theory.relations[id].as_ref())
                .map(ident::rel_var)
                .collect();
            quote! {
                #[allow(unreachable_pub, unused_variables, unused_labels, clippy::unwrap_used, clippy::panic)]
                pub fn #check_fn(&mut self) -> bool {
                    #(self.#needed_rel_idents.deferred_update();)*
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

    let delta = {
        let mut delta_functions = Vec::new();
        let mut delta_fields = Vec::new();
        let mut delta_field_name = Vec::new();

        for rel in &theory.relations {
            let Some(rel) = rel.as_ref() else { continue };
            match &rel.kind {
                RelationKind::Global { .. } | RelationKind::Primitive { .. } => {}
                RelationKind::Table {
                    index_to_info,
                    can_subsume,
                    can_delete,
                    ..
                } => {
                    let field = ident::delta_row(rel);
                    let relation_ty = ident::rel_ty(rel);
                    let insert_ident = ident::delta_insert_row(rel);
                    delta_functions.push(quote! {
                        pub fn #insert_ident(&mut self, x: <#relation_ty as Relation>::Row) {
                            self.#field.push(x);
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
                            pub fn #s_fn(&mut self, x: (#(#key_ty,)*)) {
                                self.#s_field.push(x);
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
                            pub fn #d_fn(&mut self, x: (#(#key_ty,)*)) {
                                self.#d_field.push(x);
                            }
                        });
                        delta_fields.push(quote! { #d_field : Vec<(#(#key_ty,)*)>, });
                        delta_field_name.push(d_field);
                    }
                }
            }
        }

        let theory_delta_ty = ident::theory_delta_ty(theory);
        let serde_attr = serde_derive();

        quote! {
            #[allow(unreachable_pub, unnameable_types)]
            #[derive(Clone, Debug, Default)]
            #serde_attr
            pub struct #theory_delta_ty {
                #(#delta_fields)*
            }
            #[allow(unreachable_pub)]
            impl #theory_delta_ty {
                fn new() -> Self { Self::default() }
                fn has_new_inserts(&self) -> bool {
                    let mut has_new_inserts = false;
                    #(has_new_inserts |= !self.#delta_field_name.is_empty();)*
                    has_new_inserts
                }
                #(#delta_functions)*
            }
        }
    };

    let canonicalize = {
        let (relation_ident, delta_row) = theory
            .relations
            .iter()
            .filter_map(|rel| {
                let rel = rel.as_ref()?;
                match &rel.kind {
                    RelationKind::Table { .. } => {
                        Some((ident::rel_var(rel), ident::delta_row(rel)))
                    }
                    RelationKind::Primitive { .. } | RelationKind::Global { .. } => None,
                }
            })
            .collect_vecs();

        let (subsumable_rel_ident, subsumable_delta_field) = theory
            .relations
            .iter()
            .filter_map(|rel| {
                let rel = rel.as_ref()?;
                match &rel.kind {
                    RelationKind::Table {
                        can_subsume: true, ..
                    } => Some((ident::rel_var(rel), ident::delta_subsume_field(rel))),
                    _ => None,
                }
            })
            .collect_vecs();

        let (deletable_rel_ident, deletable_delta_field) = theory
            .relations
            .iter()
            .filter_map(|rel| {
                let rel = rel.as_ref()?;
                match &rel.kind {
                    RelationKind::Table {
                        can_delete: true, ..
                    } => Some((ident::rel_var(rel), ident::delta_delete_field(rel))),
                    _ => None,
                }
            })
            .collect_vecs();

        let types_used_in_global_variables = theory
            .global_variable_types
            .iter()
            .copied()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .map(|ty| &theory.types[ty])
            .filter(|ty| ty.name != "unit")
            .collect_vec();
        let (global_type_symbolic, global_type_symbolic_uf) = types_used_in_global_variables
            .iter()
            .filter(|ty| matches!(ty.kind, TypeKind::Symbolic))
            .map(|ty| (ident::type_global(ty), ident::type_uf(ty)))
            .collect_vecs();
        let global_type = types_used_in_global_variables
            .iter()
            .map(|ty| ident::type_global(ty))
            .collect_vec();

        quote! {
            #[allow(unused_mut)]
            #[inline(never)]
            pub fn canonicalize(&mut self) -> bool {
                let has_pending_globals = false #(|| self.#global_type.has_pending())*;
                if !self.delta.has_new_inserts() && self.uf.num_uprooted() == 0 && !has_pending_globals {
                    return false;
                }
                self.latest_timestamp.0 += 1;
                #(self.#relation_ident.clear_new();)*

                // initial
                #(self.#relation_ident.update_begin(&mut self.delta.#delta_row, &mut self.uf, self.latest_timestamp);)*

                // fixpoint
                loop {
                    let mut progress = false;
                    #(progress |= self.#relation_ident.update(&mut self.delta.#delta_row, &mut self.uf, self.latest_timestamp);)*
                    progress |= self.uf.canonicalize_containers();
                    if !progress {
                        break;
                    }
                }

                // apply pending subsumes and deletes before finalizing new/all
                #(self.#subsumable_rel_ident.apply_subsumes(&mut self.delta.#subsumable_delta_field, &mut self.uf);)*
                let mut any_deleted = false;
                #(any_deleted |= self.#deletable_rel_ident.apply_deletes(&mut self.delta.#deletable_delta_field, &mut self.uf);)*

                // finalize
                #(self.#relation_ident.update_finalize(&mut self.delta.#delta_row, &mut self.uf, self.latest_timestamp);)*

                #(
                    self.#global_type_symbolic.update(&mut self.uf.#global_type_symbolic_uf);
                )*
                let mut changed = self.uf.num_uprooted() > 0 || any_deleted;
                #( changed |= self.#global_type.update_finalize(self.latest_timestamp); )*
                #( changed |= self.#relation_ident.has_new(); )*
                self.uf.reset_num_uprooted();
                changed
            }
            fn deferred_update(&mut self) {
                #(self.#relation_ident.deferred_update();)*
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
                RelationKind::Global { .. } | RelationKind::Primitive { .. } => None,
            }
        })
        .collect_vecs();

    let theory_ty = ident::theory_ty(theory);
    let theory_delta_ty = ident::theory_delta_ty(theory);

    let extract_impl = codegen_extract(theory);
    let typed_api_methods = codegen_typed_api(theory);
    let ContainerCodegen {
        prim_wrappers: prim_container_wrappers,
        struct_def: containers_struct_def,
        canonicalize_body: canonicalize_containers_body,
        reset_body: reset_containers_body,
        api_methods: container_api_methods,
    } = codegen_containers(theory);
    let init_strings: Vec<&str> = theory.interner.iter_strings().collect();

    let (uf_union_rule, uf_union_explicit): (Vec<_>, Vec<_>) = theory
        .types
        .iter()
        .filter_map(|type_| match type_.kind {
            TypeKind::Primitive { .. } => None,
            TypeKind::Symbolic => Some((
                ident::type_union_rule(type_),
                ident::type_union_explicit(type_),
            )),
        })
        .unzip();

    let serde_attr = serde_derive();
    let serde_skip_attr = serde_skip();
    let eclass_serde_attr = vec![serde_attr.clone(); uf_ty.len()];

    quote! {
        use oatlog::runtime::{self, *};

        #(eclass_wrapper_ty!(#eclass_serde_attr #uf_ty);)*
        #(#prim_container_wrappers)*
        #(#relations)*

        #delta

        #extract_impl

        #containers_struct_def

        #[allow(unreachable_pub, unnameable_types)]
        #[derive(Clone, Debug, Default)]
        #serde_attr
        pub struct Unification {
            #(pub #uf_ident: UnionFind<#uf_ty>,)*
            pub containers: Containers,
            #serde_skip_attr
            pub explain: Option<ExplainForest>,
        }
        #[allow(unreachable_pub, dead_code)]
        impl Unification {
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
            #(
                #[inline]
                pub fn #uf_union_rule(&mut self, a: #uf_ty, b: #uf_ty, label: &'static str) -> #uf_ty {
                    let ra = self.#uf_ident.find(a);
                    let rb = self.#uf_ident.find(b);
                    if ra != rb {
                        if let Some(ex) = &mut self.explain {
                            ex.record_union(#uf_ty_names, a.inner(), b.inner(), RawReason::Rule(label.to_owned()));
                        }
                        self.#uf_ident.union(ra, rb)
                    } else {
                        ra
                    }
                }
                #[inline]
                pub fn #uf_union_explicit(&mut self, a: #uf_ty, b: #uf_ty, label: &'static str) -> #uf_ty {
                    let ra = self.#uf_ident.find(a);
                    let rb = self.#uf_ident.find(b);
                    if ra != rb {
                        if let Some(ex) = &mut self.explain {
                            ex.record_union(#uf_ty_names, a.inner(), b.inner(), RawReason::Explicit(label.to_owned()));
                        }
                        self.#uf_ident.union(ra, rb)
                    } else {
                        ra
                    }
                }
            )*
        }

        #[allow(unreachable_pub, unnameable_types)]
        #[derive(Clone, Debug, Default)]
        #serde_attr
        pub struct #theory_ty {
            pub latest_timestamp: TimeStamp,
            last_run: TimeStamp,
            #(#named_ruleset_fields)*
            pub delta: #theory_delta_ty,
            pub uf: Unification,
            pub strings: StringIntern,
            #(#global_variable_fields)*
            #(pub #stored_relations: #stored_relation_types,)*
            #serde_skip_attr
            snapshots: Vec<Self>,
        }
        #[allow(unreachable_pub)]
        impl #theory_ty {
            #[allow(clippy::let_and_return, clippy::unwrap_used)]
            #[allow(unused_mut)]
            pub fn new() -> Self {
                let mut theory = Self::default();
                #(let _ = theory.strings.intern_str(#init_strings);)*
                #(#theory_initial)*
                theory
            }
            #[allow(clippy::let_and_return, clippy::unwrap_used)]
            #[allow(unused_mut)]
            pub fn new_with_explanations() -> Self {
                let mut theory = Self::default();
                theory.uf.explain = Some(ExplainForest::new());
                #(let _ = theory.strings.intern_str(#init_strings);)*
                #(#theory_initial)*
                theory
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
            pub fn push(&mut self) {
                let mut stack = std::mem::take(&mut self.snapshots);
                let snap = self.clone();
                stack.push(snap);
                self.snapshots = stack;
            }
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
            pub fn snapshot(&self) -> Self {
                let mut snap = self.clone();
                snap.snapshots.clear();
                snap
            }
            pub fn restore(&mut self, mut snapshot: Self) {
                snapshot.snapshots = std::mem::take(&mut self.snapshots);
                *self = snapshot;
            }
            pub fn step(&mut self) -> bool {
                let since = self.last_run;
                self.last_run = self.latest_timestamp;
                self.deferred_update();
                self.apply_rules(since);
                self.canonicalize()
            }
            pub fn step_with_stats(&mut self, stats: &mut TheoryStats) -> bool {
                let since = self.last_run;
                self.last_run = self.latest_timestamp;
                self.deferred_update();
                let mut budget = MatchBudget::unlimited();
                let t0 = std::time::Instant::now();
                self.apply_rules_budgeted(since, &mut budget, Some(stats));
                stats.apply_time += t0.elapsed();
                let t1 = std::time::Instant::now();
                let changed = self.canonicalize();
                stats.canonicalize_time += t1.elapsed();
                stats.steps += 1;
                changed
            }
            pub fn run_with_budget(&mut self, budget: &RunBudget) -> RunReport {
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
                    self.apply_rules_budgeted(since, &mut match_budget, Some(&mut stats));
                    stats.apply_time += t0.elapsed();
                    let t1 = std::time::Instant::now();
                    let changed = self.canonicalize();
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
            #[allow(unused_variables, clippy::unwrap_used, clippy::panic)]
            #[inline(never)]
            pub fn apply_rules(&mut self, since: TimeStamp) { #rule_contents }
            #[allow(unused_variables, unused_labels, clippy::unwrap_used, clippy::panic)]
            #[inline(never)]
            pub fn apply_rules_budgeted(
                &mut self,
                since: TimeStamp,
                __budget: &mut MatchBudget,
                mut __stats: Option<&mut TheoryStats>,
            ) {
                'oatlog_apply: {
                    #rule_contents_budgeted
                }
            }
            #(#named_ruleset_methods)*
            #(#check_methods)*
            #typed_api_methods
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
                    #(
                        (Eclass::#uf_ty(a), Eclass::#uf_ty(b)) => {
                            ex.explain(#uf_ty_names, a.inner(), b.inner())
                        }
                    )*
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

        #(
            impl EclassProvider<#uf_ty> for #theory_ty {
                fn make(&mut self) -> #uf_ty { self.uf.#uf_ident.add_eclass() }
                fn find(&mut self, t: #uf_ty) -> #uf_ty { self.uf.#uf_ident.find(t) }
                fn union(&mut self, a: #uf_ty, b: #uf_ty) { let _ = self.uf.#uf_union_explicit(a, b, "union"); }
            }
        )*

        // make insert functions "for free"
        impl std::ops::Deref for #theory_ty {
            type Target = #theory_delta_ty;
            fn deref(&self) -> &Self::Target { &self.delta }
        }
        impl std::ops::DerefMut for #theory_ty {
            fn deref_mut(&mut self) -> &mut Self::Target { &mut self.delta }
        }
    }
}

fn codegen_extract(theory: &Theory) -> TokenStream {
    let mut enode_ty = TokenStream::new();
    let mut extract_expr_ty = TokenStream::new();
    let mut enode_inputs = TokenStream::new();
    let mut enode_default_cost = TokenStream::new();
    let mut map_extract = TokenStream::new();

    for rel in &theory.relations {
        let Some(rel) = rel.as_ref() else {
            continue;
        };

        let RelationKind::Table {
            index_to_info,
            extract_cost,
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

            let is_symbolic = |x: ColumnId| theory.types[rel.columns[x]].kind == TypeKind::Symbolic;

            let rel_ty = ident::rel_enode_ty(rel);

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
        let TypeKind::Symbolic = ty.kind else {
            continue;
        };

        let ty_ident = ident::type_ty(ty);
        eclass_ty.extend(quote!(#ty_ident(#ty_ident),));

        eclass_into.extend(quote! {
            impl From<#ty_ident> for Eclass {
                fn from(val: #ty_ident) -> Self {
                    Eclass::#ty_ident(val)
                }
            }
        });
    }

    let serde_attr = serde_derive();
    quote! {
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
    }
}

fn codegen_globals_and_initial(
    theory: &Theory,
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
            // i guess create eclass and do an insert and make implicit functionality fix it
            // later.
            // also make sure delta/uf is available for write
            GlobalCompute::Compute { relation, args } => {
                let relation_ = &theory.relations[relation]
                    .as_ref()
                    .expect("only LIR relations (the `Some` case) can be used in `Compute`");
                match &relation_.kind {
                    RelationKind::Global { .. } => panic!(),
                    RelationKind::Table { .. } => {
                        // TODO: this just assumes that the last type in the relation is the output and also an eqsort.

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
                                // Global inserts on relations are implemented as anonymous
                                // global variables of value unit. These should not receive e-classes.
                                (vec![], quote! {})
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

                        // NOTE: Function outputs are in the last column.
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
                                    tmp.clone(),
                                    quote! {
                                        let #tmp = theory.#field.get(#idx);
                                    },
                                )
                            })
                            .collect_vecs();
                        let rel = ident::rel_get(relation_);
                        let uf_arg = if *takes_uf {
                            quote!(&mut theory.uf,)
                        } else {
                            quote!()
                        };
                        quote! {
                            {
                                #(#compute_row)*
                                #rel(#uf_arg #(#row,)*).next().unwrap().0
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
                theory.canonicalize();
            }
        } else {
            quote! {}
        }
    };

    fn codegen_schedule(schedule: &crate::lir::Schedule) -> TokenStream {
        match schedule {
            crate::lir::Schedule::Run { ruleset, until } => {
                let step_fn = match ruleset {
                    None => format_ident!("step"),
                    Some(name) => ident::ruleset_step(name),
                };
                match until {
                    None => quote! { theory.#step_fn() },
                    Some(check_id) => {
                        let check_fn = ident::check_fn(*check_id);
                        quote! {
                            if theory.#check_fn() {
                                false
                            } else {
                                theory.#step_fn()
                            }
                        }
                    }
                }
            }
            crate::lir::Schedule::Repeat(count, inner) => {
                let inner_code = codegen_schedule(inner);
                quote! {
                    {
                        let mut __changed = false;
                        for _ in 0..#count {
                            let __step = { #inner_code };
                            __changed |= __step;
                        }
                        __changed
                    }
                }
            }
            crate::lir::Schedule::Saturate(inner) => {
                let inner_code = codegen_schedule(inner);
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
                let parts = items.iter().map(codegen_schedule);
                quote! {
                    {
                        let mut __changed = false;
                        #(__changed |= { #parts };)*
                        __changed
                    }
                }
            }
        }
    }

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
                    for _ in 0..#steps { theory.#step_fn(); }
                }
            }
            Initial::RunSchedule(schedule) => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let code = codegen_schedule(schedule);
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
                        theory.#field.define(#idx, #expr);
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
                        assert!(!theory.#check_fn(), "expected check to fail: {}", #src);
                    }
                } else {
                    quote! {
                        #canonicalize
                        assert!(theory.#check_fn(), "check failed: {}", #src);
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
        RelationKind::Global { .. } => {
            // will codegen into a single big struct.
            quote! {}
        }
        RelationKind::Table {
            index_to_info,
            can_subsume,
            can_delete,
            ..
        } => table_relation::codegen_table_relation(
            rel,
            theory,
            index_to_info,
            *can_subsume,
            *can_delete,
        ),
        RelationKind::Primitive {
            codegen,
            out_col: _,
            takes_uf: _,
        } => codegen.clone(),
    }
}

mod ident {
    use crate::{
        ids::ColumnId,
        lir::{IndexInfo, RelationData, Theory, TypeData, TypeKind, VariableData},
    };
    use heck::{ToPascalCase as _, ToSnakeCase as _};
    use itertools::Itertools as _;
    use proc_macro2::{Ident, TokenStream};
    use quote::{format_ident, quote};
    use std::collections::BTreeSet;

    pub(crate) enum Q {
        Entry,
        IterAll,
        IterOld,
    }

    /// `a`
    pub(crate) fn var_var(var: &VariableData) -> Ident {
        format_ident!("{}", var.name.to_snake_case())
    }
    /// `Math`, `std::primitive::i64`
    pub(crate) fn type_ty(ty: &TypeData) -> TokenStream {
        match ty.kind {
            TypeKind::Symbolic => {
                let x = format_ident!("{}", ty.name.to_pascal_case());
                quote! { #x }
            }
            TypeKind::Primitive { type_path } => type_path.parse().unwrap(),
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
    /// `check2_2_0_1`
    pub(crate) fn index_check(key_columns: &BTreeSet<ColumnId>) -> Ident {
        format_ident!(
            "check_{}",
            key_columns
                .iter()
                .map(|ColumnId(x)| format!("{x}"))
                .join("_")
        )
    }
    /// `iter2_2_0_1`/`iter_old2_2_0_1`/`entry2_2_0_1`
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
        let RelationKind::Table {
            index_to_info,
            can_subsume,
            ..
        } = &rel.kind
        else {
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
            TypeKind::Primitive { .. } => quote! { out },
        };
        let fd_field = ident::index_field(fd_info);
        let iter_all_ident = ident::index(ident::Q::IterAll, fd_info);
        let insert_fn = ident::delta_insert_row(rel);

        let snake = {
            use heck::ToSnakeCase as _;
            rel.name.to_snake_case()
        };
        if !RESERVED_GET_NAMES.contains(&snake.as_str()) {
            let get_fn = ident::rel_get_api(rel);
            methods.extend(quote! {
                #[allow(clippy::too_many_arguments)]
                pub fn #get_fn(&mut self #(, #key_args: #key_tys)*) -> Option<#out_ty> {
                    #(#canon_keys)*
                    self.#rel_var.#iter_all_ident((#(#key_args,)*))
                        .next()
                        .map(|(out,)| #canon_out)
                }
            });
        }

        match merge_ty {
            MergeTy::Union if out_ty_data.kind == TypeKind::Symbolic => {
                let make_fn = ident::rel_make(rel);
                let out_uf = ident::type_uf(out_ty_data);
                let fd_lookup = if *can_subsume {
                    quote! {
                        if let Some((out, _ts, _subsumed,)) = self.#rel_var.#fd_field.get(&(#(#key_args,)*)).copied() {
                            return self.uf.#out_uf.find(out);
                        }
                    }
                } else {
                    quote! {
                        if let Some((out, _ts,)) = self.#rel_var.#fd_field.get(&(#(#key_args,)*)).copied() {
                            return self.uf.#out_uf.find(out);
                        }
                    }
                };
                methods.extend(quote! {
                    #[allow(clippy::too_many_arguments)]
                    pub fn #make_fn(&mut self #(, #key_args: #key_tys)*) -> #out_ty {
                        #(#canon_keys)*
                        #fd_lookup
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
    };

    ContainerCodegen {
        prim_wrappers,
        struct_def,
        canonicalize_body,
        reset_body,
        api_methods,
    }
}
