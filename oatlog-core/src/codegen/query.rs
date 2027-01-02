use crate::{
    codegen::ident,
    frontend::primitive::{PrimCtxKind, PrimReturnKind},
    ids::{ColumnId, GlobalId, RelationId, TypeId, VariableId},
    lir::{
        Action, IndexInfo, Premise, PremiseKind, RelationData, RelationKind, RuleTrie, TypeData,
        VariableData,
    },
    typed_vec::TVec,
};
use itertools::Itertools as _;
use proc_macro2::{Ident, TokenStream};
use quote::quote;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn prim_call_expr(
    rel_ident: &Ident,
    uf_arg: Option<TokenStream>,
    ctx_kind: PrimCtxKind,
    inputs: &[TokenStream],
) -> TokenStream {
    let mut args = Vec::with_capacity(inputs.len() + 2);
    if let Some(uf) = uf_arg {
        args.push(uf);
    }
    match ctx_kind {
        PrimCtxKind::None => {}
        PrimCtxKind::Ref => args.push(quote!(&*ctx)),
        PrimCtxKind::MutRef => args.push(quote!(ctx)),
    }
    args.extend(inputs.iter().cloned());
    quote! { #rel_ident(#(#args),*) }
}

#[derive(Clone, Debug)]
pub(crate) struct BestRelDirectInfo {
    pub(crate) best_field: Ident,
    pub(crate) log_field: Ident,
    pub(crate) sort_enode_ty: Ident,
    pub(crate) ctor_variant: Ident,
    pub(crate) out_col: ColumnId,
    pub(crate) key_cols: Vec<ColumnId>,
    pub(crate) prim_key_cols: BTreeSet<ColumnId>,
    pub(crate) sort_is_slotted: bool,
    pub(crate) sort_uf: Ident,
    pub(crate) commutative: bool,
    pub(crate) materialized: bool,
}

impl BestRelDirectInfo {
    pub(crate) fn can_direct(&self, bound_cols: &BTreeSet<ColumnId>) -> bool {
        bound_cols.contains(&self.out_col)
            && (!self.commutative || bound_cols.len() == 1)
            && bound_cols
                .iter()
                .all(|&c| c == self.out_col || self.prim_key_cols.contains(&c))
    }
}

fn trie_has_mutating_action(actions: &[Action], then: &[RuleTrie]) -> bool {
    actions
        .iter()
        .any(|a| !matches!(a, Action::CheckMatch | Action::Panic(_)))
        || then
            .iter()
            .any(|t| trie_has_mutating_action(&t.actions, &t.then))
}

pub(crate) struct CodegenRuleTrieCtx<'a> {
    pub(crate) types: &'a TVec<TypeId, TypeData>,
    pub(crate) relations: &'a TVec<RelationId, Option<RelationData>>,
    pub(crate) variables: &'a TVec<VariableId, VariableData>,
    pub(crate) global_variable_types: &'a TVec<GlobalId, TypeId>,
    pub(crate) global_idx: &'a TVec<GlobalId, usize>,
    pub(crate) best_direct: &'a BTreeMap<RelationId, BestRelDirectInfo>,

    pub(crate) variables_bound: &'a mut TVec<VariableId, bool>,
    pub(crate) variable_bindings: Vec<VariableId>,
    pub(crate) slot_commit_vars: Vec<Ident>,
    pub(crate) budgeted: bool,
    pub(crate) check_cap: bool,
}

impl CodegenRuleTrieCtx<'_> {
    fn type_of(&self, x: VariableId) -> &TypeData {
        &self.types[self.variables[x].type_]
    }
    fn var_of(&self, x: VariableId) -> &VariableData {
        &self.variables[x]
    }
    fn is_bound(&self, x: VariableId) -> bool {
        self.variables_bound[x]
    }
    fn bind_var(&mut self, x: VariableId) {
        assert!(!self.variables_bound[x], "output var already bound?");
        self.variables_bound[x] = true;
        self.variable_bindings.push(x);
    }
    fn bound_columns(
        &self,
        args: &TVec<ColumnId, VariableId>,
        index: &IndexInfo,
    ) -> (BTreeSet<ColumnId>, Vec<Ident>) {
        let (bound, bound_): (BTreeSet<ColumnId>, _) = args
            .iter_enumerate()
            .filter(|&(_, variable)| self.is_bound(*variable))
            .map(|(column, variable)| (column, ident::var_var(self.var_of(*variable))))
            .collect();

        match index {
            IndexInfo::Fd { key_columns, .. } | IndexInfo::NonFd { key_columns, .. } => {
                assert!(
                    bound.is_superset(key_columns),
                    "index={index:?} args={args:?}"
                );
            }
        }
        (bound, bound_)
    }
    fn bind_columns(
        &mut self,
        args: &TVec<ColumnId, VariableId>,
        index: Option<&IndexInfo>,
    ) -> (
        BTreeSet<ColumnId>,
        Vec<Ident>,
        BTreeSet<ColumnId>,
        Vec<Ident>,
    ) {
        let mut bound = BTreeSet::new();
        let mut bound_ = Vec::new();
        let mut new = BTreeSet::new();
        let mut new_ = Vec::new();
        for (column, variable) in args.iter_enumerate() {
            if self.is_bound(*variable) {
                bound.insert(column);
                bound_.push(ident::var_var(self.var_of(*variable)));
            } else {
                self.bind_var(*variable);
                new.insert(column);
                new_.push(ident::var_var(self.var_of(*variable)));
            }
        }
        if let Some(index) = index {
            match index {
                IndexInfo::Fd {
                    key_columns,
                    value_columns,
                    generate_check_value_subsets: _,
                } => {
                    assert_eq!(&bound, key_columns, "index={index:?} args={args:?}");
                    assert_eq!(
                        &new,
                        &value_columns
                            .iter()
                            .map(|(&c, _)| c)
                            .collect::<BTreeSet<_>>()
                    );
                }
                IndexInfo::NonFd {
                    key_columns,
                    value_columns,
                } => {
                    assert!(
                        bound.is_superset(key_columns),
                        "index={index:?} args={args:?}"
                    );
                    assert!(
                        new.is_subset(value_columns),
                        "index={index:?} args={args:?}"
                    );
                }
            }
        }
        (bound, bound_, new, new_)
    }

    fn is_matchable_const_semijoin(&self, trie: &RuleTrie) -> Option<(VariableId, Ident)> {
        let Premise::Relation {
            relation,
            args,
            kind: PremiseKind::SemiJoin { .. },
        } = &trie.premise
        else {
            return None;
        };
        let rel = self.relations[*relation].as_ref()?;
        let RelationKind::ExternConst { .. } = rel.kind else {
            return None;
        };
        let var = args[ColumnId(0)];
        if !self.is_bound(var) {
            return None;
        }
        let ty = self.type_of(var);
        if !(ty.is_repr_u32() || ty.name == "i64") {
            return None;
        }
        Some((var, ident::extern_const(rel)))
    }

    fn codegen_children(&mut self, children: &[RuleTrie]) -> TokenStream {
        // Group sibling ExternConst semi-joins on the same variable into a Rust `match`
        // when at least 2 distinct constants test the same bound variable.
        let mut const_groups: BTreeMap<VariableId, Vec<(usize, Ident)>> = BTreeMap::new();
        for (i, child) in children.iter().enumerate() {
            if let Some((var, const_ident)) = self.is_matchable_const_semijoin(child) {
                const_groups.entry(var).or_default().push((i, const_ident));
            }
        }

        let mut handled = vec![false; children.len()];
        let mut out = TokenStream::new();

        for (var, group) in const_groups {
            if group.len() < 2 {
                continue;
            }
            let var_ident = ident::var_var(self.var_of(var));
            let mut arms = TokenStream::new();
            for (idx, const_ident) in group {
                handled[idx] = true;
                let child = &children[idx];
                let old_variables_bound = self.variable_bindings.len();
                let label = child.meta.unwrap_or("<anonymous>");
                let budget_hook = if self.budgeted && !child.actions.is_empty() {
                    quote! {
                        if !__budget.consume_match() {
                            break 'oatlog_apply;
                        }
                        if let Some(__s) = __stats.as_deref_mut() {
                            __s.record_match(#label);
                        }
                    }
                } else if self.check_cap && !child.actions.is_empty() {
                    quote! {
                        if self.match_cap != 0 {
                            self.match_count += 1;
                            if self.match_count > self.match_cap {
                                return;
                            }
                        }
                    }
                } else {
                    quote! {}
                };
                let meta = child.meta.iter();
                let commit_slots = self.slot_commit_vars.last().and_then(|cv| {
                    child
                        .actions
                        .iter()
                        .any(|a| !matches!(a, Action::CheckMatch | Action::Panic(_)))
                        .then(|| quote! { #cv = true; })
                });
                let actions = child
                    .actions
                    .iter()
                    .map(|action| self.codegen_action(action, label))
                    .collect_vec();
                let then = self.codegen_children(&child.then);
                for variable_to_drop in self.variable_bindings.drain(old_variables_bound..) {
                    self.variables_bound[variable_to_drop] = false;
                }
                let body = if child.then.is_empty() || actions.is_empty() {
                    quote! {
                        #(#[doc=#meta] const _: () = ();)*
                        #budget_hook
                        #commit_slots
                        #(#actions)*
                        #then
                    }
                } else {
                    quote! {
                        #(#[doc=#meta] const _: () = ();)*
                        {
                            #budget_hook
                            #commit_slots
                            #(#actions)*
                        }
                        #then
                    }
                };
                arms.extend(quote! {
                    #const_ident => {
                        #body
                    }
                });
            }
            out.extend(quote! {
                #[allow(unreachable_patterns)]
                match #var_ident {
                    #arms
                    _ => {}
                }
            });
        }

        for (i, child) in children.iter().enumerate() {
            if !handled[i] {
                out.extend(self.codegen(child));
            }
        }
        out
    }

    pub(crate) fn codegen(
        &mut self,
        RuleTrie {
            premise,
            meta,
            actions,
            then,
        }: &RuleTrie,
    ) -> TokenStream {
        let old_variables_bound = self.variable_bindings.len();

        let has_mutating = trie_has_mutating_action(actions, then);
        let premise_wrap = self.prepare_premise(premise, has_mutating);
        let pushed_commit = premise_wrap.commit_var().cloned();
        if let Some(cv) = pushed_commit.clone() {
            self.slot_commit_vars.push(cv);
        }
        if let Some(meta) = meta {
            tracing::trace!("meta = {meta}");
        }
        let label = meta.unwrap_or("<anonymous>");
        let budget_hook = if self.budgeted && !actions.is_empty() {
            quote! {
                if !__budget.consume_match() {
                    break 'oatlog_apply;
                }
                if let Some(__s) = __stats.as_deref_mut() {
                    __s.record_match(#label);
                }
            }
        } else if self.check_cap && !actions.is_empty() {
            quote! {
                if self.match_cap != 0 {
                    self.match_count += 1;
                    if self.match_count > self.match_cap {
                        return;
                    }
                }
            }
        } else {
            quote! {}
        };
        let meta = meta.iter();
        let commit_slots = self.slot_commit_vars.last().and_then(|cv| {
            actions
                .iter()
                .any(|a| !matches!(a, Action::CheckMatch | Action::Panic(_)))
                .then(|| quote! { #cv = true; })
        });
        let actions = actions
            .iter()
            .map(|action| self.codegen_action(action, label))
            .collect_vec();
        let then_tokens = self.codegen_children(then);

        if pushed_commit.is_some() {
            self.slot_commit_vars.pop();
        }
        for variable_to_drop in self.variable_bindings.drain(old_variables_bound..) {
            self.variables_bound[variable_to_drop] = false;
        }
        assert!(!(then.is_empty() && actions.is_empty()));
        let inner = if then.is_empty() || actions.is_empty() {
            quote! {
                #(#[doc=#meta] const _: () = ();)*
                #budget_hook
                #commit_slots
                #(#actions)*
                #then_tokens
            }
        } else {
            quote! {
                #(#[doc=#meta] const _: () = ();)*
                {
                    #budget_hook
                    #commit_slots
                    #(#actions)*
                }
                #then_tokens
            }
        };
        premise_wrap.wrap(inner)
    }
    fn codegen_action(&mut self, action: &Action, rule_label: &'static str) -> TokenStream {
        match action {
            Action::Insert { relation, args } => {
                args.iter()
                    .for_each(|a| assert!(self.is_bound(*a), "action={action:?}"));

                let relation = &self.relations[relation]
                    .as_ref()
                    .expect("only LIR relations (the `Some` case) can be used in `Action`");

                match &relation.kind {
                    RelationKind::Table { .. } => {
                        let insert_ident = ident::delta_insert_row(relation);
                        let row = args.iter().map(|x| ident::var_var(self.var_of(*x)));
                        quote! { self.delta.#insert_ident((#(#row,)*)); }
                    }
                    RelationKind::Global { .. } | RelationKind::ExternConst { .. } => {
                        panic!(
                            "Are you sure you wanted to insert into a global/const instead of entry?"
                        );
                    }
                    RelationKind::Primitive { .. } => {
                        panic!("Insert is not supported for primitive relations")
                    }
                }
            }
            Action::Equate(a, b) => {
                assert!(self.is_bound(*a));
                assert!(self.is_bound(*b));
                assert_eq!(self.var_of(*a).type_, self.var_of(*b).type_);

                let ty = self.type_of(*a);
                let union_rule_fn = ident::type_union_rule(ty);
                let a = ident::var_var(self.var_of(*a));
                let b = ident::var_var(self.var_of(*b));
                quote! { self.uf.#union_rule_fn(#a, #b, #rule_label); }
            }
            Action::Entry {
                relation,
                index,
                args,
            } => {
                let relation = &self.relations[relation]
                    .as_ref()
                    .expect("only LIR relations (the `Some` case) can be used in `Action`");

                match &relation.kind {
                    RelationKind::Table { index_to_info, .. } => {
                        let index_info @ IndexInfo::Fd {
                            key_columns,
                            value_columns,
                            ..
                        } = &index_to_info[index]
                        else {
                            panic!()
                        };
                        let key = key_columns
                            .iter()
                            .map(|col| {
                                let var = &args[col];
                                assert!(self.is_bound(*var));
                                ident::var_var(self.var_of(*var))
                            })
                            .collect_vec();
                        let val = value_columns
                            .iter()
                            .map(|(col, _)| {
                                let var = &args[col];
                                self.bind_var(*var);
                                ident::var_var(self.var_of(*var))
                            })
                            .collect_vec();

                        let entry_ident = ident::index(ident::Q::Entry, index_info);
                        let relation_ident = ident::rel_var(relation);
                        quote! {
                            let (#(#val,)*) =  self.#relation_ident.#entry_ident((#(#key,)*), &mut self.delta, &mut self.uf);
                        }
                    }
                    RelationKind::Global { id } => {
                        let var = args[ColumnId(0)];
                        let ty = self.global_variable_types[id];
                        let ty_ = &self.types[ty];
                        let idx = self.global_idx[id];
                        let global_ty = ident::type_global(ty_);
                        let name = ident::var_var(&self.variables[var]);
                        if self.is_bound(var) {
                            if ty_.is_eclass() {
                                let union_rule_fn = ident::type_union_rule(ty_);
                                quote! {
                                    let __g = self.#global_ty.get(#idx);
                                    self.uf.#union_rule_fn(#name, __g, #rule_label);
                                }
                            } else {
                                quote! {
                                    let #name = #name;
                                }
                            }
                        } else {
                            self.bind_var(var);
                            quote! {
                                let #name = self.#global_ty.get(#idx);
                            }
                        }
                    }
                    RelationKind::ExternConst { .. } => {
                        let var = args[ColumnId(0)];
                        let name = ident::var_var(&self.variables[var]);
                        let const_ident = ident::extern_const(relation);
                        if self.is_bound(var) {
                            quote! { let #name = #name; }
                        } else {
                            self.bind_var(var);
                            quote! { let #name = #const_ident; }
                        }
                    }
                    RelationKind::Primitive {
                        codegen: _,
                        out_col,
                        takes_uf,
                        ctx_kind,
                        return_kind,
                    } => {
                        args.iter_enumerate()
                            .filter_map(|(c, v)| (Some(c) != *out_col).then_some(v))
                            .for_each(|a| assert!(self.is_bound(*a)));
                        if let Some(out_col) = out_col {
                            self.bind_var(args[out_col]);
                            assert_eq!(out_col.0 + 1, args.len());
                        }

                        let args = args
                            .iter()
                            .map(|x| ident::var_var(&self.variables[x]))
                            .collect_vec();
                        let [inputs @ .., output] = &*args else {
                            unreachable!()
                        };
                        let input_tokens: Vec<TokenStream> =
                            inputs.iter().map(|i| quote!(#i)).collect();
                        let rel = ident::rel_get(relation);
                        let uf_arg = takes_uf.then(|| quote!(&mut self.uf));
                        let call = prim_call_expr(&rel, uf_arg, *ctx_kind, &input_tokens);
                        match return_kind {
                            PrimReturnKind::Iter => quote! {
                                let (#output,) = #call.next().unwrap();
                            },
                            PrimReturnKind::OptionVal => quote! {
                                let #output = #call.unwrap();
                            },
                            PrimReturnKind::DirectVal => quote! {
                                let #output = #call;
                            },
                            PrimReturnKind::TupleVal => quote! {
                                let (#output,) = #call;
                            },
                            PrimReturnKind::BoolPred => {
                                unreachable!("predicate primitive cannot be used as value action")
                            }
                        }
                    }
                }
            }
            Action::Subsume { relation, args } => {
                args.iter()
                    .for_each(|a| assert!(self.is_bound(*a), "action={action:?}"));

                let relation = &self.relations[relation].as_ref().expect(
                    "only LIR relations (the `Some` case) can be used in `Action::Subsume`",
                );

                match &relation.kind {
                    RelationKind::Table { .. } => {
                        let subsume_ident = ident::delta_subsume_row(relation);
                        let key = args.iter().map(|x| ident::var_var(self.var_of(*x)));
                        quote! { self.delta.#subsume_ident((#(#key,)*)); }
                    }
                    RelationKind::Global { .. }
                    | RelationKind::ExternConst { .. }
                    | RelationKind::Primitive { .. } => {
                        panic!("Subsume is only supported for table relations")
                    }
                }
            }
            Action::Delete { relation, args } => {
                args.iter()
                    .for_each(|a| assert!(self.is_bound(*a), "action={action:?}"));

                let relation = &self.relations[relation]
                    .as_ref()
                    .expect("only LIR relations (the `Some` case) can be used in `Action::Delete`");

                match &relation.kind {
                    RelationKind::Table { .. } => {
                        let delete_ident = ident::delta_delete_row(relation);
                        let key = args.iter().map(|x| ident::var_var(self.var_of(*x)));
                        quote! { self.delta.#delete_ident((#(#key,)*)); }
                    }
                    RelationKind::Global { .. }
                    | RelationKind::ExternConst { .. }
                    | RelationKind::Primitive { .. } => {
                        panic!("Delete is only supported for table relations")
                    }
                }
            }
            Action::CheckMatch => quote! {
                __matched = true;
                break 'oatlog_check;
            },
            Action::Panic(msg) => quote! {
                panic!("explicit rule panic: {}", #msg)
            },
        }
    }
    fn is_unary_slotted_fd(&self, relation: &RelationData, index_info: &IndexInfo) -> bool {
        matches!(
            index_info,
            IndexInfo::Fd {
                key_columns,
                value_columns,
                ..
            } if relation.columns.len() == 2
                && key_columns.len() == 1
                && key_columns.contains(&ColumnId(0))
                && value_columns.len() == 1
                && self.types[relation.columns[ColumnId(0)]].is_slotted()
                && !self.types[relation.columns[ColumnId(1)]].is_slotted()
        )
    }

    fn is_unary_slotted_rel(&self, relation: &RelationData, index_info: &IndexInfo) -> bool {
        matches!(
            index_info,
            IndexInfo::NonFd {
                key_columns,
                value_columns,
            } if relation.columns.len() == 1
                && key_columns.len() == 1
                && value_columns.is_empty()
                && self.types[relation.columns[ColumnId(0)]].is_slotted()
        )
    }

    fn codegen_direct_best_join(
        &self,
        relation: &RelationData,
        args: &TVec<ColumnId, VariableId>,
        binfo: &BestRelDirectInfo,
        bound_cols: &BTreeSet<ColumnId>,
        inclusion: crate::lir::Inclusion,
        has_mutating: bool,
    ) -> PremiseWrap {
        let best_field = &binfo.best_field;
        let sort_enode_ty = &binfo.sort_enode_ty;
        let ctor_variant = &binfo.ctor_variant;
        let sort_uf = &binfo.sort_uf;
        let out_var = ident::var_var(self.var_of(args[binfo.out_col]));
        let out_idx = if binfo.sort_is_slotted {
            quote! { #out_var.id.0 as usize }
        } else {
            quote! { #out_var.0 as usize }
        };
        let field_raw_vars: Vec<Ident> = binfo
            .key_cols
            .iter()
            .map(|&c| quote::format_ident!("__bd_raw_{}", c.0))
            .collect();
        let ts_check = match inclusion {
            crate::lir::Inclusion::All => quote! {},
            crate::lir::Inclusion::Old => quote! { && __bd_ts <= since },
        };

        let mut eq_checks: Vec<TokenStream> = Vec::new();
        let mut extra_slotted_bound: Vec<(ColumnId, Ident, Ident)> = Vec::new();
        let mut slot_bound: Vec<(Ident, Ident)> = Vec::new();
        let mut new_binds: Vec<(ColumnId, Ident, Ident)> = Vec::new();

        for (&c, raw_v) in binfo.key_cols.iter().zip(field_raw_vars.iter()) {
            let ty = &self.types[relation.columns[c]];
            let var = ident::var_var(self.var_of(args[c]));
            if bound_cols.contains(&c) {
                if ty.is_slotted() {
                    eq_checks.push(quote! { && #raw_v.id == #var.id });
                    extra_slotted_bound.push((c, var, raw_v.clone()));
                } else if ty.name == "Slot" {
                    slot_bound.push((var, raw_v.clone()));
                } else {
                    eq_checks.push(quote! { && #raw_v == #var });
                }
            } else {
                new_binds.push((c, var, raw_v.clone()));
            }
        }

        let pat = quote! {
            if let Some((_, __bd_ts, __bd_val, #sort_enode_ty::#ctor_variant(#(#field_raw_vars,)*))) =
                self.#best_field.get_full(#out_idx)
                #ts_check
                #(#eq_checks)*
        };

        if !binfo.sort_is_slotted {
            let binds: Vec<TokenStream> = new_binds
                .into_iter()
                .map(|(_, var, raw_v)| quote! { let #var = #raw_v; })
                .collect();
            return PremiseWrap::SlottedForall {
                loop_header: pat,
                bind: quote! { #(#binds)* },
            };
        }

        let extra_loops: Vec<TokenStream> = extra_slotted_bound
            .iter()
            .map(|(c, bvar, raw_v)| {
                let uf = ident::type_uf(&self.types[relation.columns[*c]]);
                quote! {
                    let __next_extras = self.uf.#uf.match_transport_applied(
                        &mut self.uf.slots,
                        __tmap,
                        &__extras,
                        #raw_v.map,
                        #bvar,
                    );
                    for mut __extras in __next_extras
                }
            })
            .collect();
        let slot_checks: Vec<TokenStream> = slot_bound
            .iter()
            .map(|(bvar, raw_v)| {
                quote! {
                    if !runtime::match_transport_slot(
                        &self.uf.slots,
                        __tmap,
                        &mut __extras,
                        #raw_v,
                        #bvar,
                    ) {
                        continue;
                    }
                }
            })
            .collect();
        let transport_stmts: Vec<TokenStream> = new_binds
            .iter()
            .map(|(c, var, raw_v)| {
                let ty = &self.types[relation.columns[*c]];
                if ty.is_slotted() {
                    quote! {
                        let #var = runtime::transport_applied(
                            &mut self.uf.slots,
                            __tmap,
                            &mut __extras,
                            #raw_v,
                        );
                    }
                } else if ty.name == "Slot" {
                    quote! {
                        let #var = runtime::transport_slot(
                            &mut self.uf.slots,
                            __tmap,
                            &mut __extras,
                            #raw_v,
                        );
                    }
                } else {
                    quote! { let #var = #raw_v; }
                }
            })
            .collect();

        let depth = self.slot_commit_vars.len();
        let mark_var = quote::format_ident!("__slot_mark_{depth}");
        let commit_var = has_mutating.then(|| quote::format_ident!("__slot_committed_{depth}"));
        let parent_commit = self.slot_commit_vars.last().cloned();
        PremiseWrap::SlottedJoin {
            outer_iter: pat,
            transport_header: quote! {
                let __tmaps = self.uf.#sort_uf.iter_transport_maps(
                    &mut self.uf.slots,
                    __bd_val.map,
                    #out_var,
                );
                for __tmap in __tmaps
            },
            extra_loops,
            transport_binds: quote! {
                #(#slot_checks)*
                #(#transport_stmts)*
            },
            mark_var,
            commit_var,
            parent_commit,
        }
    }

    fn codegen_direct_best_semijoin(
        &self,
        relation: &RelationData,
        args: &TVec<ColumnId, VariableId>,
        binfo: &BestRelDirectInfo,
        bound_cols: &BTreeSet<ColumnId>,
        inclusion: crate::lir::Inclusion,
    ) -> PremiseWrap {
        let best_field = &binfo.best_field;
        let sort_enode_ty = &binfo.sort_enode_ty;
        let ctor_variant = &binfo.ctor_variant;
        let sort_uf = &binfo.sort_uf;
        let out_var = ident::var_var(self.var_of(args[binfo.out_col]));
        let out_idx = if binfo.sort_is_slotted {
            quote! { #out_var.id.0 as usize }
        } else {
            quote! { #out_var.0 as usize }
        };
        let field_raw_vars: Vec<Ident> = binfo
            .key_cols
            .iter()
            .map(|&c| quote::format_ident!("__bd_raw_{}", c.0))
            .collect();
        let ts_check = match inclusion {
            crate::lir::Inclusion::All => quote! {},
            crate::lir::Inclusion::Old => quote! { && __bd_ts <= since },
        };

        let mut eq_checks: Vec<TokenStream> = Vec::new();
        let mut extra_slotted_bound: Vec<(ColumnId, Ident, Ident)> = Vec::new();
        let mut slot_bound: Vec<(Ident, Ident)> = Vec::new();

        for (&c, raw_v) in binfo.key_cols.iter().zip(field_raw_vars.iter()) {
            if !bound_cols.contains(&c) {
                continue;
            }
            let ty = &self.types[relation.columns[c]];
            let var = ident::var_var(self.var_of(args[c]));
            if ty.is_slotted() {
                eq_checks.push(quote! { && #raw_v.id == #var.id });
                extra_slotted_bound.push((c, var, raw_v.clone()));
            } else if ty.name == "Slot" {
                slot_bound.push((var, raw_v.clone()));
            } else {
                eq_checks.push(quote! { && #raw_v == #var });
            }
        }

        if !binfo.sort_is_slotted || (extra_slotted_bound.is_empty() && slot_bound.is_empty()) {
            return PremiseWrap::Header(quote! {
                if let Some((_, __bd_ts, _bd_val, #sort_enode_ty::#ctor_variant(#(#field_raw_vars,)*))) =
                    self.#best_field.get_full(#out_idx)
                    #ts_check
                    #(#eq_checks)*
            });
        }

        let extra_loops: Vec<TokenStream> = extra_slotted_bound
            .iter()
            .map(|(c, bvar, raw_v)| {
                let uf = ident::type_uf(&self.types[relation.columns[*c]]);
                quote! {
                    let __next_extras = self.uf.#uf.match_transport_applied(
                        &mut self.uf.slots,
                        __tmap,
                        &__extras,
                        #raw_v.map,
                        #bvar,
                    );
                    for mut __extras in __next_extras
                }
            })
            .collect();
        let slot_checks: Vec<TokenStream> = slot_bound
            .iter()
            .map(|(bvar, raw_v)| {
                quote! {
                    if !runtime::match_transport_slot(
                        &self.uf.slots,
                        __tmap,
                        &mut __extras,
                        #raw_v,
                        #bvar,
                    ) {
                        continue;
                    }
                }
            })
            .collect();

        let mut inner_ok = quote! {
            #(#slot_checks)*
            __ok = true;
            break '__bd_semi;
        };
        for lp in extra_loops.into_iter().rev() {
            inner_ok = quote! { #lp { #inner_ok } };
        }
        PremiseWrap::Header(quote! {
            if {
                let __slot_mark = self.uf.slots.mark();
                let mut __ok = false;
                if let Some((_, __bd_ts, __bd_val, #sort_enode_ty::#ctor_variant(#(#field_raw_vars,)*))) =
                    self.#best_field.get_full(#out_idx)
                    #ts_check
                    #(#eq_checks)*
                {
                    let __tmaps = self.uf.#sort_uf.iter_transport_maps(
                        &mut self.uf.slots,
                        __bd_val.map,
                        #out_var,
                    );
                    '__bd_semi: for __tmap in __tmaps {
                        let mut __extras = runtime::SlotExtras::new();
                        #inner_ok
                    }
                }
                self.uf.slots.rewind(__slot_mark);
                __ok
            }
        })
    }

    fn prepare_premise(&mut self, premise: &Premise, has_mutating: bool) -> PremiseWrap {
        match premise {
            Premise::Relation {
                relation,
                args,
                kind: PremiseKind::IterNew,
            } => {
                let relation_ = &self.relations[relation]
                    .as_ref()
                    .expect("only LIR relations (the `Some` case) can be used in `PremiseNew`");
                match &relation_.kind {
                    RelationKind::Global { id } => {
                        let var = args[ColumnId(0)];
                        let ty = self.global_variable_types[id];
                        let ty_ = &self.types[ty];
                        let idx = self.global_idx[id];
                        let global_type = ident::type_global(ty_);
                        let name = ident::var_var(&self.variables[var]);
                        self.bind_var(var);
                        PremiseWrap::Header(quote! {
                            if let Some(#name) = self.#global_type.get_since(#idx, since)
                        })
                    }
                    RelationKind::Table { .. } => {
                        if let Some(binfo) = self.best_direct.get(relation)
                            && !binfo.materialized
                        {
                            for arg in args.iter() {
                                self.bind_var(*arg);
                            }
                            let log_field = &binfo.log_field;
                            let best_field = &binfo.best_field;
                            let sort_enode_ty = &binfo.sort_enode_ty;
                            let ctor_variant = &binfo.ctor_variant;
                            let out_var = ident::var_var(self.var_of(args[binfo.out_col]));
                            let key_vars: Vec<Ident> = binfo
                                .key_cols
                                .iter()
                                .map(|&c| ident::var_var(self.var_of(args[c])))
                                .collect();
                            return PremiseWrap::BestLogIter {
                                log_field: log_field.clone(),
                                best_field: best_field.clone(),
                                sort_enode_ty: sort_enode_ty.clone(),
                                ctor_variant: ctor_variant.clone(),
                                out_var,
                                key_vars,
                            };
                        }
                        let relation = ident::rel_var(relation_);
                        let vars = args
                            .iter()
                            .map(|arg| {
                                self.bind_var(*arg);
                                ident::var_var(self.var_of(*arg))
                            })
                            .collect_vec();
                        PremiseWrap::Header(quote! {
                            for (#(#vars,)*) in self.#relation.iter_since(since, self.latest_timestamp)
                        })
                    }
                    RelationKind::ExternConst { .. } | RelationKind::Primitive { .. } => {
                        unreachable!("extern-const and primitive functions do not have new")
                    }
                }
            }
            Premise::Relation {
                relation,
                args,
                kind: PremiseKind::Join { index, inclusion },
            } => {
                let relation_id_ref = relation;
                let relation = &self.relations[relation]
                    .as_ref()
                    .expect("only LIR relations (the `Some` case) can be used in `PremiseNew`");
                match &relation.kind {
                    RelationKind::Global { id } => {
                        let var = &args[ColumnId(0)];
                        let ty = self.global_variable_types[id];
                        let ty_ = &self.types[ty];
                        let idx = self.global_idx[id];
                        let global_type = ident::type_global(ty_);
                        let name = ident::var_var(&self.variables[var]);

                        self.bind_var(*var);
                        PremiseWrap::Header(match inclusion {
                            crate::lir::Inclusion::All => quote! {
                                if let #name = self.#global_type.get(#idx)
                            },
                            crate::lir::Inclusion::Old => quote! {
                                if let Some(#name) = self.#global_type.get_old(#idx, since)
                            },
                        })
                    }
                    RelationKind::ExternConst { .. } => {
                        let var = &args[ColumnId(0)];
                        let name = ident::var_var(&self.variables[var]);
                        let const_ident = ident::extern_const(relation);
                        self.bind_var(*var);
                        PremiseWrap::Header(quote! {
                            if let #name = #const_ident
                        })
                    }
                    RelationKind::Table { index_to_info, .. } => {
                        let index_info = &index_to_info[index];
                        let rel_has_slotted = relation
                            .columns
                            .iter()
                            .any(|ty| self.types[ty].is_slotted());

                        let (bound_cols, bound_columns_, new_cols, new_columns_) =
                            self.bind_columns(args, Some(index_info));

                        if let Some(binfo) = self.best_direct.get(relation_id_ref)
                            && binfo.can_direct(&bound_cols)
                        {
                            return self.codegen_direct_best_join(
                                relation,
                                args,
                                binfo,
                                &bound_cols,
                                *inclusion,
                                has_mutating,
                            );
                        }

                        let (iter_ident, maybe_timestamp) = match inclusion {
                            crate::lir::Inclusion::All => {
                                (ident::index(ident::Q::IterAll, index_info), vec![])
                            }
                            crate::lir::Inclusion::Old => (
                                ident::index(ident::Q::IterOld, index_info),
                                vec![quote!(since,)],
                            ),
                        };
                        let relation_ident = ident::rel_var(relation);

                        if !rel_has_slotted
                            || self.is_unary_slotted_fd(relation, index_info)
                            || self.is_unary_slotted_rel(relation, index_info)
                        {
                            if let IndexInfo::NonFd {
                                key_columns,
                                value_columns,
                            } = index_info
                                && bound_cols.len() > key_columns.len()
                            {
                                let lookup_keys: Vec<Ident> = key_columns
                                    .iter()
                                    .map(|&c| ident::var_var(self.var_of(args[c])))
                                    .collect();
                                let mut unpack_vars: Vec<Ident> = Vec::new();
                                let mut filt_checks: Vec<TokenStream> = Vec::new();
                                for &c in value_columns {
                                    let var = ident::var_var(self.var_of(args[c]));
                                    if bound_cols.contains(&c) {
                                        let fv = quote::format_ident!("__nf_val_{}", c.0);
                                        filt_checks.push(quote! { #fv == #var });
                                        unpack_vars.push(fv);
                                    } else {
                                        unpack_vars.push(var);
                                    }
                                }
                                return PremiseWrap::SlottedForall {
                                    loop_header: quote! {
                                        for (#(#unpack_vars,)*) in self.#relation_ident.#iter_ident((#(#lookup_keys,)*), #(#maybe_timestamp)*)
                                    },
                                    bind: quote! {
                                        if !(#(#filt_checks)&&*) {
                                            continue;
                                        }
                                    },
                                };
                            }
                            return PremiseWrap::Header(quote! {
                                for (#(#new_columns_,)*) in self.#relation_ident.#iter_ident((#(#bound_columns_,)*), #(#maybe_timestamp)*)
                            });
                        }

                        match index_info {
                            IndexInfo::Fd { .. } => PremiseWrap::SlottedForall {
                                loop_header: quote! {
                                    let __sl_fd_iter = self.#relation_ident.#iter_ident((#(#bound_columns_,)*), #(#maybe_timestamp)* &mut self.uf);
                                    for (#(#new_columns_,)*) in __sl_fd_iter
                                },
                                bind: quote! {},
                            },
                            IndexInfo::NonFd { value_columns, .. } if value_columns.is_empty() => {
                                PremiseWrap::SlottedForall {
                                    loop_header: quote! {
                                        let __sl_fd_iter = self.#relation_ident.#iter_ident((#(#bound_columns_,)*), #(#maybe_timestamp)* &mut self.uf);
                                        for () in __sl_fd_iter
                                    },
                                    bind: quote! {},
                                }
                            }
                            IndexInfo::NonFd {
                                key_columns,
                                value_columns,
                            } => {
                                let idx_bound_cols: Vec<(ColumnId, Ident)> = key_columns
                                    .iter()
                                    .map(|&c| (c, ident::var_var(self.var_of(args[c]))))
                                    .collect();
                                let slotted_bound: Vec<(ColumnId, Ident)> = idx_bound_cols
                                    .iter()
                                    .filter(|&(c, _)| self.types[relation.columns[*c]].is_slotted())
                                    .cloned()
                                    .collect();
                                let slot_bound: Vec<(ColumnId, Ident)> = idx_bound_cols
                                    .iter()
                                    .filter(|&(c, _)| {
                                        self.types[relation.columns[*c]].name == "Slot"
                                    })
                                    .cloned()
                                    .collect();
                                let extra_filt: Vec<(ColumnId, Ident, Ident)> = value_columns
                                    .iter()
                                    .copied()
                                    .filter(|c| bound_cols.contains(c))
                                    .map(|c| {
                                        (
                                            c,
                                            ident::var_var(self.var_of(args[c])),
                                            quote::format_ident!("__sl_raw_{}", c.0),
                                        )
                                    })
                                    .collect();
                                let extra_filt_guard = if extra_filt.is_empty() {
                                    quote! {}
                                } else {
                                    let checks = extra_filt
                                        .iter()
                                        .map(|(_, bvar, raw_v)| quote! { #raw_v == #bvar });
                                    quote! {
                                        if !(#(#checks)&&*) {
                                            continue;
                                        }
                                    }
                                };
                                if slotted_bound.is_empty() && slot_bound.is_empty() {
                                    if extra_filt.is_empty() {
                                        return PremiseWrap::Header(quote! {
                                            for (#(#new_columns_,)*) in self.#relation_ident.#iter_ident((#(#bound_columns_,)*), #(#maybe_timestamp)*)
                                        });
                                    }
                                    let lookup_keys: Vec<Ident> =
                                        idx_bound_cols.iter().map(|(_, v)| v.clone()).collect();
                                    let unpack_vars: Vec<Ident> = value_columns
                                        .iter()
                                        .map(|&c| {
                                            if bound_cols.contains(&c) {
                                                quote::format_ident!("__sl_raw_{}", c.0)
                                            } else {
                                                ident::var_var(self.var_of(args[c]))
                                            }
                                        })
                                        .collect();
                                    return PremiseWrap::SlottedForall {
                                        loop_header: quote! {
                                            for (#(#unpack_vars,)*) in self.#relation_ident.#iter_ident((#(#lookup_keys,)*), #(#maybe_timestamp)*)
                                        },
                                        bind: extra_filt_guard,
                                    };
                                }
                                let lookup_keys: Vec<TokenStream> = idx_bound_cols
                                    .iter()
                                    .filter_map(|(c, v)| {
                                        let ty = &self.types[relation.columns[*c]];
                                        if ty.name == "Slot" {
                                            None
                                        } else if ty.is_slotted() {
                                            Some(quote! { #v.id })
                                        } else {
                                            Some(quote! { #v })
                                        }
                                    })
                                    .collect();
                                let raw_val_vars: Vec<Ident> = value_columns
                                    .iter()
                                    .map(|&c| quote::format_ident!("__sl_raw_{}", c.0))
                                    .collect();
                                let kmap_vars: Vec<Ident> = slotted_bound
                                    .iter()
                                    .map(|&(c, _)| quote::format_ident!("__sl_kmap_{}", c.0))
                                    .collect();
                                let kslot_vars: Vec<Ident> = slot_bound
                                    .iter()
                                    .map(|&(c, _)| quote::format_ident!("__sl_kslot_{}", c.0))
                                    .collect();

                                let extra_key_loops: Vec<TokenStream> = slotted_bound
                                    .iter()
                                    .zip(kmap_vars.iter())
                                    .skip(1)
                                    .map(|(&(c, ref v), km)| {
                                        let uf = ident::type_uf(&self.types[relation.columns[c]]);
                                        quote! {
                                            let __next_extras = self.uf.#uf.match_transport_applied(
                                                &mut self.uf.slots,
                                                __tmap,
                                                &__extras,
                                                #km,
                                                #v,
                                            );
                                            for mut __extras in __next_extras
                                        }
                                    })
                                    .collect();

                                let slot_key_checks: Vec<TokenStream> = slot_bound
                                    .iter()
                                    .zip(kslot_vars.iter())
                                    .map(|(&(_, ref v), ks)| {
                                        quote! {
                                            if !runtime::match_transport_slot(
                                                &self.uf.slots,
                                                __tmap,
                                                &mut __extras,
                                                #ks,
                                                #v,
                                            ) {
                                                continue;
                                            }
                                        }
                                    })
                                    .collect();

                                let transport_stmts: Vec<TokenStream> = new_cols
                                    .iter()
                                    .copied()
                                    .zip(new_columns_.iter())
                                    .map(|(c, var)| {
                                        let raw_v = quote::format_ident!("__sl_raw_{}", c.0);
                                        let ty = &self.types[relation.columns[c]];
                                        if ty.is_slotted() {
                                            quote! {
                                                let #var = runtime::transport_applied(
                                                    &mut self.uf.slots,
                                                    __tmap,
                                                    &mut __extras,
                                                    #raw_v,
                                                );
                                            }
                                        } else if ty.name == "Slot" {
                                            quote! {
                                                let #var = runtime::transport_slot(
                                                    &mut self.uf.slots,
                                                    __tmap,
                                                    &mut __extras,
                                                    #raw_v,
                                                );
                                            }
                                        } else {
                                            quote! { let #var = #raw_v; }
                                        }
                                    })
                                    .collect();

                                if let Some((first_col, first_bound_var)) = slotted_bound.first() {
                                    let first_uf =
                                        ident::type_uf(&self.types[relation.columns[*first_col]]);
                                    let first_kmap = &kmap_vars[0];
                                    let depth = self.slot_commit_vars.len();
                                    let mark_var = quote::format_ident!("__slot_mark_{depth}");
                                    let commit_var = has_mutating
                                        .then(|| quote::format_ident!("__slot_committed_{depth}"));
                                    let parent_commit = self.slot_commit_vars.last().cloned();
                                    PremiseWrap::SlottedJoin {
                                        outer_iter: quote! {
                                            for (#(#raw_val_vars,)* #(#kmap_vars,)* #(#kslot_vars,)*) in self.#relation_ident.#iter_ident((#(#lookup_keys,)*), #(#maybe_timestamp)*)
                                        },
                                        transport_header: quote! {
                                            #extra_filt_guard
                                            let __tmaps = self.uf.#first_uf.iter_transport_maps(
                                                &mut self.uf.slots,
                                                #first_kmap,
                                                #first_bound_var,
                                            );
                                            for __tmap in __tmaps
                                        },
                                        extra_loops: extra_key_loops,
                                        transport_binds: quote! {
                                            #(#slot_key_checks)*
                                            #(#transport_stmts)*
                                        },
                                        mark_var,
                                        commit_var,
                                        parent_commit,
                                    }
                                } else {
                                    PremiseWrap::SlottedForall {
                                        loop_header: quote! {
                                            for (#(#raw_val_vars,)* #(#kslot_vars,)*) in self.#relation_ident.#iter_ident((#(#lookup_keys,)*), #(#maybe_timestamp)*)
                                        },
                                        bind: quote! {
                                            #extra_filt_guard
                                            let __tmap = runtime::SlotMapId::EMPTY;
                                            let mut __extras = runtime::SlotExtras::new();
                                            #(#slot_key_checks)*
                                            #(#transport_stmts)*
                                        },
                                    }
                                }
                            }
                        }
                    }
                    RelationKind::Primitive {
                        codegen: _,
                        out_col,
                        takes_uf,
                        ctx_kind,
                        return_kind,
                    } => {
                        let (_, bound_columns, _, new_columns) = self.bind_columns(args, None);

                        if out_col.is_none() {
                            assert_eq!(new_columns.len(), 0);
                        }

                        let relation_ident = ident::rel_get(relation);
                        let input_tokens: Vec<TokenStream> =
                            bound_columns.iter().map(|i| quote!(#i)).collect();
                        let uf_arg = takes_uf.then(|| quote!(&mut self.uf));
                        let call =
                            prim_call_expr(&relation_ident, uf_arg, *ctx_kind, &input_tokens);
                        PremiseWrap::Header(match return_kind {
                            PrimReturnKind::Iter => quote! {
                                for (#(#new_columns,)*) in #call
                            },
                            PrimReturnKind::BoolPred => quote! {
                                if #call
                            },
                            PrimReturnKind::OptionVal => {
                                let out = &new_columns[0];
                                quote! { if let Some(#out) = #call }
                            }
                            PrimReturnKind::DirectVal => {
                                let out = &new_columns[0];
                                quote! { if let #out = #call }
                            }
                            PrimReturnKind::TupleVal => {
                                let out = &new_columns[0];
                                quote! { if let (#out,) = #call }
                            }
                        })
                    }
                }
            }
            Premise::Relation {
                relation,
                args,
                kind: PremiseKind::SemiJoin { index, inclusion },
            } => {
                let relation_id_ref = relation;
                let relation = &self.relations[relation]
                    .as_ref()
                    .expect("only LIR relations (the `Some` case) can be used in `PremiseAny`");
                match &relation.kind {
                    RelationKind::Global { id } => {
                        let var = args[ColumnId(0)];
                        let ty = self.global_variable_types[id];
                        let ty_ = &self.types[ty];
                        let idx = self.global_idx[id];
                        let global_ty = ident::type_global(ty_);
                        let name = ident::var_var(&self.variables[var]);
                        assert!(self.is_bound(var));
                        if ty_.is_slotted() {
                            let uf = ident::type_uf(ty_);
                            return PremiseWrap::Header(match inclusion {
                                crate::lir::Inclusion::All => quote! {
                                    if self.uf.#uf.are_equal_applied(&mut self.uf.slots, #name, self.#global_ty.get(#idx))
                                },
                                crate::lir::Inclusion::Old => quote! {
                                    if self.#global_ty.get_old(#idx, since).is_some_and(|__g| self.uf.#uf.are_equal_applied(&mut self.uf.slots, #name, __g))
                                },
                            });
                        }
                        PremiseWrap::Header(match inclusion {
                            crate::lir::Inclusion::All => quote! {
                                if #name == self.#global_ty.get(#idx)
                            },
                            crate::lir::Inclusion::Old => quote! {
                                if self.#global_ty.get_old(#idx, since) == Some(#name)
                            },
                        })
                    }
                    RelationKind::ExternConst { .. } => {
                        let var = args[ColumnId(0)];
                        let name = ident::var_var(&self.variables[var]);
                        let const_ident = ident::extern_const(relation);
                        assert!(self.is_bound(var));
                        PremiseWrap::Header(quote! {
                            if #name == #const_ident
                        })
                    }
                    RelationKind::Table { index_to_info, .. } => {
                        let index_info = &index_to_info[index];
                        let rel_has_slotted = relation
                            .columns
                            .iter()
                            .any(|ty| self.types[ty].is_slotted());
                        let (bound_columns, bound_columns_) = self.bound_columns(args, index_info);
                        if let Some(binfo) = self.best_direct.get(relation_id_ref)
                            && binfo.can_direct(&bound_columns)
                        {
                            return self.codegen_direct_best_semijoin(
                                relation,
                                args,
                                binfo,
                                &bound_columns,
                                *inclusion,
                            );
                        }
                        let relation_ident = ident::rel_var(relation);
                        if !rel_has_slotted
                            || self.is_unary_slotted_fd(relation, index_info)
                            || self.is_unary_slotted_rel(relation, index_info)
                        {
                            if let IndexInfo::NonFd {
                                key_columns,
                                value_columns,
                            } = index_info
                                && bound_columns.len() > key_columns.len()
                            {
                                let (iter_ident, maybe_ts) = match inclusion {
                                    crate::lir::Inclusion::All => {
                                        (ident::index(ident::Q::IterAll, index_info), vec![])
                                    }
                                    crate::lir::Inclusion::Old => (
                                        ident::index(ident::Q::IterOld, index_info),
                                        vec![quote!(since,)],
                                    ),
                                };
                                let lookup_keys: Vec<Ident> = key_columns
                                    .iter()
                                    .map(|&c| ident::var_var(self.var_of(args[c])))
                                    .collect();
                                let mut unpack_vars: Vec<TokenStream> = Vec::new();
                                let mut filt_checks: Vec<TokenStream> = Vec::new();
                                for &c in value_columns {
                                    if bound_columns.contains(&c) {
                                        let var = ident::var_var(self.var_of(args[c]));
                                        let fv = quote::format_ident!("__nf_val_{}", c.0);
                                        filt_checks.push(quote! { #fv == #var });
                                        unpack_vars.push(quote! { #fv });
                                    } else {
                                        unpack_vars.push(quote! { _ });
                                    }
                                }
                                return PremiseWrap::Header(quote! {
                                    if self.#relation_ident.#iter_ident((#(#lookup_keys,)*), #(#maybe_ts)*)
                                        .any(|(#(#unpack_vars,)*)| true #(&& #filt_checks)*)
                                });
                            }
                            return PremiseWrap::Header(match inclusion {
                                crate::lir::Inclusion::All => {
                                    let check_ident = ident::index_check(&bound_columns);
                                    quote! {
                                        if self.#relation_ident.#check_ident((#(#bound_columns_,)*))
                                    }
                                }
                                crate::lir::Inclusion::Old => {
                                    let check_old_ident = ident::index_check_old(&bound_columns);
                                    quote! {
                                        if self.#relation_ident.#check_old_ident((#(#bound_columns_,)*), since)
                                    }
                                }
                            });
                        }
                        match index_info {
                            IndexInfo::Fd { .. } => PremiseWrap::Header(match inclusion {
                                crate::lir::Inclusion::All => {
                                    let check_ident = ident::index_check(&bound_columns);
                                    quote! {
                                        if self.#relation_ident.#check_ident((#(#bound_columns_,)*), &mut self.uf)
                                    }
                                }
                                crate::lir::Inclusion::Old => {
                                    let check_old_ident = ident::index_check_old(&bound_columns);
                                    quote! {
                                        if self.#relation_ident.#check_old_ident((#(#bound_columns_,)*), since, &mut self.uf)
                                    }
                                }
                            }),
                            IndexInfo::NonFd { value_columns, .. } if value_columns.is_empty() => {
                                PremiseWrap::Header(match inclusion {
                                    crate::lir::Inclusion::All => {
                                        let check_ident = ident::index_check(&bound_columns);
                                        quote! {
                                            if self.#relation_ident.#check_ident((#(#bound_columns_,)*), &mut self.uf)
                                        }
                                    }
                                    crate::lir::Inclusion::Old => {
                                        let check_old_ident =
                                            ident::index_check_old(&bound_columns);
                                        quote! {
                                            if self.#relation_ident.#check_old_ident((#(#bound_columns_,)*), since, &mut self.uf)
                                        }
                                    }
                                })
                            }
                            IndexInfo::NonFd {
                                key_columns,
                                value_columns,
                            } => {
                                let idx_bound_cols: Vec<(ColumnId, Ident)> = key_columns
                                    .iter()
                                    .map(|&c| (c, ident::var_var(self.var_of(args[c]))))
                                    .collect();
                                let slotted_bound: Vec<(ColumnId, Ident)> = idx_bound_cols
                                    .iter()
                                    .filter(|&(c, _)| self.types[relation.columns[*c]].is_slotted())
                                    .cloned()
                                    .collect();
                                let slot_bound: Vec<(ColumnId, Ident)> = idx_bound_cols
                                    .iter()
                                    .filter(|&(c, _)| {
                                        self.types[relation.columns[*c]].name == "Slot"
                                    })
                                    .cloned()
                                    .collect();
                                let lookup_keys: Vec<TokenStream> = idx_bound_cols
                                    .iter()
                                    .filter_map(|(c, v)| {
                                        let ty = &self.types[relation.columns[*c]];
                                        if ty.name == "Slot" {
                                            None
                                        } else if ty.is_slotted() {
                                            Some(quote! { #v.id })
                                        } else {
                                            Some(quote! { #v })
                                        }
                                    })
                                    .collect();
                                let mut semi_val_pats: Vec<TokenStream> = Vec::new();
                                let mut extra_filt_checks: Vec<TokenStream> = Vec::new();
                                for &c in value_columns {
                                    if bound_columns.contains(&c) {
                                        let var = ident::var_var(self.var_of(args[c]));
                                        let fv = quote::format_ident!("__nf_val_{}", c.0);
                                        extra_filt_checks.push(quote! { #fv == #var });
                                        semi_val_pats.push(quote! { #fv });
                                    } else {
                                        semi_val_pats.push(quote! { _ });
                                    }
                                }
                                if slotted_bound.len() + slot_bound.len() <= 1
                                    && extra_filt_checks.is_empty()
                                {
                                    PremiseWrap::Header(match inclusion {
                                        crate::lir::Inclusion::All => {
                                            let check_ident = ident::index_check(&bound_columns);
                                            quote! {
                                                if self.#relation_ident.#check_ident((#(#lookup_keys,)*))
                                            }
                                        }
                                        crate::lir::Inclusion::Old => {
                                            let check_old_ident =
                                                ident::index_check_old(&bound_columns);
                                            quote! {
                                                if self.#relation_ident.#check_old_ident((#(#lookup_keys,)*), since)
                                            }
                                        }
                                    })
                                } else if slotted_bound.len() + slot_bound.len() <= 1 {
                                    let (iter_ident, maybe_ts) = match inclusion {
                                        crate::lir::Inclusion::All => {
                                            (ident::index(ident::Q::IterAll, index_info), vec![])
                                        }
                                        crate::lir::Inclusion::Old => (
                                            ident::index(ident::Q::IterOld, index_info),
                                            vec![quote!(since,)],
                                        ),
                                    };
                                    let ignore_kmaps = slotted_bound.iter().map(|_| quote!(_));
                                    let ignore_kslots = slot_bound.iter().map(|_| quote!(_));
                                    PremiseWrap::Header(quote! {
                                        if self.#relation_ident.#iter_ident((#(#lookup_keys,)*), #(#maybe_ts)*)
                                            .any(|(#(#semi_val_pats,)* #(#ignore_kmaps,)* #(#ignore_kslots,)*)| true #(&& #extra_filt_checks)*)
                                    })
                                } else {
                                    let (iter_ident, maybe_ts) = match inclusion {
                                        crate::lir::Inclusion::All => {
                                            (ident::index(ident::Q::IterAll, index_info), vec![])
                                        }
                                        crate::lir::Inclusion::Old => (
                                            ident::index(ident::Q::IterOld, index_info),
                                            vec![quote!(since,)],
                                        ),
                                    };
                                    let filt_guard = if extra_filt_checks.is_empty() {
                                        quote! {}
                                    } else {
                                        quote! {
                                            if !(#(#extra_filt_checks)&&*) {
                                                continue;
                                            }
                                        }
                                    };
                                    let kmap_vars: Vec<Ident> = slotted_bound
                                        .iter()
                                        .map(|&(c, _)| quote::format_ident!("__sl_kmap_{}", c.0))
                                        .collect();
                                    let kslot_vars: Vec<Ident> = slot_bound
                                        .iter()
                                        .map(|&(c, _)| quote::format_ident!("__sl_kslot_{}", c.0))
                                        .collect();
                                    let extra_check_loops: Vec<TokenStream> = slotted_bound
                                        .iter()
                                        .zip(kmap_vars.iter())
                                        .skip(1)
                                        .map(|(&(c, ref v), km)| {
                                            let uf = ident::type_uf(&self.types[relation.columns[c]]);
                                            quote! {
                                                let __next_extras = self.uf.#uf.match_transport_applied(
                                                    &mut self.uf.slots,
                                                    __tmap,
                                                    &__extras,
                                                    #km,
                                                    #v,
                                                );
                                                for mut __extras in __next_extras
                                            }
                                        })
                                        .collect();
                                    let slot_checks: Vec<TokenStream> = slot_bound
                                        .iter()
                                        .zip(kslot_vars.iter())
                                        .map(|(&(_, ref v), ks)| {
                                            quote! {
                                                if !runtime::match_transport_slot(
                                                    &self.uf.slots,
                                                    __tmap,
                                                    &mut __extras,
                                                    #ks,
                                                    #v,
                                                ) {
                                                    continue;
                                                }
                                            }
                                        })
                                        .collect();
                                    let check_expr = if let Some((first_col, first_bound_var)) =
                                        slotted_bound.first()
                                    {
                                        let first_uf = ident::type_uf(
                                            &self.types[relation.columns[*first_col]],
                                        );
                                        let first_kmap = &kmap_vars[0];
                                        let mut inner_ok = quote! {
                                            #(#slot_checks)*
                                            __ok = true;
                                            break '__sl_semi;
                                        };
                                        for lp in extra_check_loops.into_iter().rev() {
                                            inner_ok = quote! { #lp { #inner_ok } };
                                        }
                                        quote! {
                                            {
                                                let __slot_mark = self.uf.slots.mark();
                                                let mut __ok = false;
                                                '__sl_semi: for (#(#semi_val_pats,)* #(#kmap_vars,)* #(#kslot_vars,)*) in self.#relation_ident.#iter_ident((#(#lookup_keys,)*), #(#maybe_ts)*) {
                                                    #filt_guard
                                                    let __tmaps = self.uf.#first_uf.iter_transport_maps(
                                                        &mut self.uf.slots,
                                                        #first_kmap,
                                                        #first_bound_var,
                                                    );
                                                    for __tmap in __tmaps {
                                                        let mut __extras = runtime::SlotExtras::new();
                                                        #inner_ok
                                                    }
                                                }
                                                self.uf.slots.rewind(__slot_mark);
                                                __ok
                                            }
                                        }
                                    } else {
                                        quote! {
                                            {
                                                let mut __ok = false;
                                                for (#(#semi_val_pats,)* #(#kslot_vars,)*) in self.#relation_ident.#iter_ident((#(#lookup_keys,)*), #(#maybe_ts)*) {
                                                    #filt_guard
                                                    let __tmap = runtime::SlotMapId::EMPTY;
                                                    let mut __extras = runtime::SlotExtras::new();
                                                    #(#slot_checks)*
                                                    __ok = true;
                                                    break;
                                                }
                                                __ok
                                            }
                                        }
                                    };
                                    PremiseWrap::Header(quote! { if #check_expr })
                                }
                            }
                        }
                    }
                    RelationKind::Primitive {
                        codegen: _,
                        out_col,
                        takes_uf,
                        ctx_kind,
                        return_kind,
                    } => {
                        let relation_ident = ident::rel_get(relation);
                        let uf_arg = takes_uf.then(|| quote!(&mut self.uf));
                        PremiseWrap::Header(match out_col {
                            None => {
                                let inputs: Vec<TokenStream> = args
                                    .iter()
                                    .map(|v| {
                                        assert!(self.is_bound(*v));
                                        let id = ident::var_var(self.var_of(*v));
                                        quote!(#id)
                                    })
                                    .collect();
                                let call =
                                    prim_call_expr(&relation_ident, uf_arg, *ctx_kind, &inputs);
                                match return_kind {
                                    PrimReturnKind::BoolPred => quote! { if #call },
                                    PrimReturnKind::Iter => quote! { if #call.next().is_some() },
                                    _ => unreachable!(),
                                }
                            }
                            Some(out_col) => {
                                let inputs: Vec<TokenStream> = args
                                    .iter_enumerate()
                                    .filter_map(|(c, v)| (c != *out_col).then_some(v))
                                    .map(|v| {
                                        assert!(self.is_bound(*v));
                                        let id = ident::var_var(self.var_of(*v));
                                        quote!(#id)
                                    })
                                    .collect();
                                let expected = ident::var_var(self.var_of(args[*out_col]));
                                assert!(self.is_bound(args[*out_col]));
                                let call =
                                    prim_call_expr(&relation_ident, uf_arg, *ctx_kind, &inputs);
                                match return_kind {
                                    PrimReturnKind::Iter => {
                                        quote! { if #call.any(|(v,)| v == #expected) }
                                    }
                                    PrimReturnKind::OptionVal => {
                                        quote! { if #call == Some(#expected) }
                                    }
                                    PrimReturnKind::DirectVal => {
                                        quote! { if #call == #expected }
                                    }
                                    PrimReturnKind::TupleVal => {
                                        quote! { if #call.0 == #expected }
                                    }
                                    PrimReturnKind::BoolPred => unreachable!(),
                                }
                            }
                        })
                    }
                }
            }
            Premise::Forall { variable: x, new } => {
                assert!(new, "forall is only supported to iterate new");

                let xx = ident::var_var(self.var_of(*x));
                let ty = self.type_of(*x);
                let type_uf = ident::type_uf(ty);
                let is_slotted = ty.is_slotted();

                self.bind_var(*x);
                if is_slotted {
                    PremiseWrap::SlottedForall {
                        loop_header: quote! { for __raw_x in self.uf.#type_uf.take_new() },
                        bind: quote! { let #xx = runtime::Applied::new(__raw_x, self.uf.#type_uf.live_slots(__raw_x)); },
                    }
                } else {
                    PremiseWrap::Header(quote! {
                        for #xx in self.uf.#type_uf.take_new()
                    })
                }
            }
            Premise::IfEq(a, b) => {
                assert!(self.is_bound(*a));
                assert!(self.is_bound(*b));
                let ty = self.type_of(*a);
                let a_id = ident::var_var(self.var_of(*a));
                let b_id = ident::var_var(self.var_of(*b));
                if ty.is_slotted() {
                    let uf = ident::type_uf(ty);
                    PremiseWrap::Header(quote! {
                        if self.uf.#uf.are_equal_applied(&mut self.uf.slots, #a_id, #b_id)
                    })
                } else {
                    PremiseWrap::Header(quote! {
                        if #a_id == #b_id
                    })
                }
            }
        }
    }
}

enum PremiseWrap {
    Header(TokenStream),
    SlottedForall {
        loop_header: TokenStream,
        bind: TokenStream,
    },
    BestLogIter {
        log_field: Ident,
        best_field: Ident,
        sort_enode_ty: Ident,
        ctor_variant: Ident,
        out_var: Ident,
        key_vars: Vec<Ident>,
    },
    SlottedJoin {
        outer_iter: TokenStream,
        transport_header: TokenStream,
        extra_loops: Vec<TokenStream>,
        transport_binds: TokenStream,
        mark_var: Ident,
        commit_var: Option<Ident>,
        parent_commit: Option<Ident>,
    },
}

impl PremiseWrap {
    fn commit_var(&self) -> Option<&Ident> {
        match self {
            Self::SlottedJoin { commit_var, .. } => commit_var.as_ref(),
            _ => None,
        }
    }

    fn wrap(self, body: TokenStream) -> TokenStream {
        match self {
            Self::Header(h) => quote! { #h { #body } },
            Self::SlottedForall { loop_header, bind } => quote! {
                #loop_header {
                    #bind
                    #body
                }
            },
            Self::BestLogIter {
                log_field,
                best_field,
                sort_enode_ty,
                ctor_variant,
                out_var,
                key_vars,
            } => quote! {
                {
                    let __bl_start = self.#log_field.partition_point(|&(ts, _)| ts <= since);
                    let __bl_end = self.#log_field.len();
                    for __bl_idx in __bl_start..__bl_end {
                        let (__bl_ts, __bl_r) = self.#log_field[__bl_idx];
                        if let Some((_, __bd_ts, #out_var, #sort_enode_ty::#ctor_variant(#(#key_vars,)*))) =
                            self.#best_field.get_full(__bl_r as usize)
                            && __bd_ts == __bl_ts
                        {
                            #body
                        }
                    }
                }
            },
            Self::SlottedJoin {
                outer_iter,
                transport_header,
                extra_loops,
                transport_binds,
                mark_var,
                commit_var,
                parent_commit,
            } => {
                let mut inner = quote! {
                    #transport_binds
                    #body
                };
                for lp in extra_loops.into_iter().rev() {
                    inner = quote! { #lp { #inner } };
                }
                if let Some(cv) = commit_var {
                    let propagate = parent_commit.map(|p| quote! { #p = true; });
                    quote! {
                        #outer_iter {
                            let #mark_var = self.uf.slots.mark();
                            let mut #cv = false;
                            #transport_header {
                                let mut __extras = runtime::SlotExtras::new();
                                #inner
                            }
                            if !#cv {
                                self.uf.slots.rewind(#mark_var);
                            } else {
                                #propagate
                            }
                        }
                    }
                } else {
                    quote! {
                        #outer_iter {
                            let #mark_var = self.uf.slots.mark();
                            #transport_header {
                                let mut __extras = runtime::SlotExtras::new();
                                #inner
                            }
                            self.uf.slots.rewind(#mark_var);
                        }
                    }
                }
            }
        }
    }
}
