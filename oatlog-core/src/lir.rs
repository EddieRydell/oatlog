//! Low-level intermediate representation.
//!
//! Post query planning and index selection.
//! Pre codegen.

use crate::{
    frontend::{
        primitive::{PrimCtxKind, PrimReturnKind},
        sexp::OrdF64,
    },
    ids::{ColumnId, GlobalId, IndexId, RelationId, TypeId, VariableId},
    typed_vec::TVec,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    iter,
    num::NonZeroU64,
};

/// Data such as type and function names are technically unnecessary but used for more readable
/// generated code.
//
// TODO: Consider scheduling of rules differently often? (NOTE: all applicable rules must run
// between an insertion and corresponding retirement. In practice, running differently often is
// only applicable as part of culling rules which will mismatch later, but query planning handles
// this by placing the iteration over `new` first. Rules that run a few times in sequence, at
// startup, seem useful though.)
#[derive(Clone, Debug)]
pub(crate) struct CustomRule {
    pub(crate) fn_path: &'static str,
    pub(crate) triggers: Vec<RelationId>,
}

#[derive(Debug)]
pub(crate) struct RulesetPlan {
    pub(crate) name: &'static str,
    pub(crate) confluent: bool,
    pub(crate) rule_variables: TVec<VariableId, VariableData>,
    pub(crate) rule_tries: Vec<RuleTrie>,
    pub(crate) custom_rules: Vec<CustomRule>,
}

#[derive(Debug)]
pub(crate) struct CheckPlan {
    pub(crate) rule_variables: TVec<VariableId, VariableData>,
    pub(crate) rule_tries: Vec<RuleTrie>,
}

#[derive(Debug, Clone)]
pub(crate) enum ContainerKind {
    Vec(TypeId),
    Set(TypeId),
    Map(TypeId, TypeId),
}

#[derive(Debug, Clone)]
pub(crate) struct ContainerSpec {
    pub(crate) ty: TypeId,
    pub(crate) kind: ContainerKind,
}

#[derive(Debug, Clone)]
pub(crate) struct AnalysisHook {
    pub(crate) ctor_rel: RelationId,
    pub(crate) make_rel: RelationId,
    /// When true, `make_rel` receives `(child_id, child_meta)` for each `sort`-typed key column;
    /// when false, it receives only `child_meta`.
    pub(crate) pass_child_ids: bool,
}

#[derive(Debug, Clone)]
pub(crate) struct AnalysisSpec {
    pub(crate) analysis_rel: RelationId,
    pub(crate) sort: TypeId,
    pub(crate) val_ty: TypeId,
    pub(crate) hooks: Vec<AnalysisHook>,
}

#[derive(Debug, Clone)]
pub(crate) enum ConfluentTarget {
    /// Hook returns `Option<Sort>` and unions the enode's e-class with the returned e-class.
    Id,
    /// Hook returns `Option<ArgTy>`, inserts/reuses `ctor(arg)`, and unions the enode's e-class with it.
    Ctor(RelationId),
}

#[derive(Debug, Clone)]
pub(crate) struct ConfluentHook {
    pub(crate) ctor_rel: RelationId,
    pub(crate) fn_rel: RelationId,
    pub(crate) target: ConfluentTarget,
    pub(crate) pass_child_ids: bool,
    pub(crate) pass_out_meta: bool,
}

#[derive(Debug, Clone)]
pub(crate) struct ConfluentSpec {
    pub(crate) sort: TypeId,
    pub(crate) analysis_rel: RelationId,
    pub(crate) hooks: Vec<ConfluentHook>,
}

#[derive(Debug, Clone)]
pub(crate) enum AggregateOp {
    Count,
    Sum(ColumnId),
    Min(ColumnId),
    Max(ColumnId),
    TopK {
        item_cols: Vec<ColumnId>,
        score_cols: Vec<ColumnId>,
        k: usize,
        min_score: Option<i64>,
        ascending: bool,
    },
}

#[derive(Debug, Clone)]
pub(crate) struct AggregateSpec {
    pub(crate) target_rel: RelationId,
    pub(crate) source_rel: RelationId,
    pub(crate) key_cols: Vec<ColumnId>,
    pub(crate) op: AggregateOp,
}

#[derive(Debug, Clone)]
pub(crate) struct BestEnodeSpec {
    pub(crate) sort: TypeId,
    pub(crate) analysis_rel: Option<RelationId>,
    pub(crate) cost_fn: Option<&'static str>,
    /// `(ctor_rel, best_companion_rel)` pairs for constructors queried with `:best`.
    pub(crate) best_rels: Vec<(RelationId, RelationId)>,
}

#[derive(Debug)]
pub(crate) struct Theory {
    pub(crate) name: Option<&'static str>,
    pub(crate) types: TVec<TypeId, TypeData>,
    pub(crate) containers: Vec<ContainerSpec>,
    pub(crate) analyses: Vec<AnalysisSpec>,
    pub(crate) confluents: Vec<ConfluentSpec>,
    pub(crate) aggregates: Vec<AggregateSpec>,
    pub(crate) best_enodes: Vec<BestEnodeSpec>,
    // TODO loke: not all HIR relations become LIR relations, so the `RelationId` keyspace changes
    // between HIR and LIR. We should actually implement this, not do this `Option` hack.
    // TODO erik: is it actually critical that we have a contagious keyspace? We can just use a
    // BTreeMap<RelationId, RelationData> here.
    pub(crate) relations: TVec<RelationId, Option<RelationData>>,
    pub(crate) rule_variables: TVec<VariableId, VariableData>,
    pub(crate) global_variable_types: TVec<GlobalId, TypeId>,
    pub(crate) named_globals: Vec<(&'static str, GlobalId)>,
    pub(crate) named_schedules: Vec<(&'static str, Schedule)>,
    pub(crate) context_ty: Option<&'static str>,
    pub(crate) emit_budget: bool,
    pub(crate) rule_tries: Vec<RuleTrie>,
    pub(crate) default_custom_rules: Vec<CustomRule>,
    pub(crate) named_rulesets: Vec<RulesetPlan>,
    pub(crate) check_plans: Vec<CheckPlan>,
    pub(crate) initial: Vec<Initial>,
    pub(crate) interner: crate::runtime::StringIntern,
}

#[derive(Debug, Clone)]
pub(crate) enum Schedule {
    Run {
        ruleset: Option<&'static str>,
        until: Option<usize>,
    },
    Repeat(u64, Box<Schedule>),
    Saturate(Box<Schedule>),
    Seq(Vec<Schedule>),
    Clear(Vec<&'static str>),
}

#[derive(Debug, Clone)]
pub(crate) enum Initial {
    Run {
        ruleset: Option<&'static str>,
        steps: NonZeroU64,
    },
    RunSchedule(Schedule),
    ComputeGlobal {
        global_id: GlobalId,
        compute: GlobalCompute,
    },
    Union(GlobalId, GlobalId),
    Set {
        relation: RelationId,
        args: Vec<GlobalId>,
    },
    Subsume {
        relation: RelationId,
        args: Vec<GlobalId>,
    },
    Delete {
        relation: RelationId,
        args: Vec<GlobalId>,
    },
    Check {
        check_id: usize,
        expect_fail: bool,
        src: &'static str,
    },
    Push(u64),
    Pop(u64),
    Panic(&'static str),
}
impl Initial {
    pub(crate) fn run(ruleset: Option<&'static str>, steps: NonZeroU64) -> Self {
        Self::Run { ruleset, steps }
    }
}

#[derive(Debug)]
pub(crate) struct TypeData {
    pub(crate) name: &'static str,
    pub(crate) kind: TypeKind,
}
impl TypeData {
    pub(crate) fn new_symbolic(name: &'static str) -> Self {
        Self {
            name,
            kind: TypeKind::Symbolic,
        }
    }
    pub(crate) fn new_slotted(name: &'static str) -> Self {
        Self {
            name,
            kind: TypeKind::Slotted,
        }
    }
    pub(crate) fn new_primitive(
        name: &'static str,
        type_path: &'static str,
        repr_u32: bool,
    ) -> Self {
        match name {
            "()" => Self {
                name: "unit",
                kind: TypeKind::Primitive {
                    type_path: "THIS_STRING_SHOULD_NOT_APPEAR_IN_GENERATED_CODE",
                    repr_u32: false,
                },
            },
            _ => Self {
                name,
                kind: TypeKind::Primitive {
                    type_path,
                    repr_u32,
                },
            },
        }
    }
    pub(crate) fn is_zero_sized(&self) -> bool {
        self.name == "unit"
    }
    pub(crate) fn is_repr_u32(&self) -> bool {
        match self.kind {
            TypeKind::Symbolic => true,
            TypeKind::Slotted => false,
            TypeKind::Primitive { repr_u32, .. } => repr_u32,
        }
    }
    pub(crate) fn is_slotted(&self) -> bool {
        matches!(self.kind, TypeKind::Slotted)
    }
    pub(crate) fn is_eclass(&self) -> bool {
        matches!(self.kind, TypeKind::Symbolic | TypeKind::Slotted)
    }
}
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum TypeKind {
    /// Has union-find
    Symbolic,
    /// Opt-in `:slotted` sort (`SlottedUnionFind<T>`, column type `Applied<T>`)
    Slotted,
    /// Does not have union-find
    Primitive {
        type_path: &'static str,
        repr_u32: bool,
    },
}

/// General over all relations
#[derive(Debug)]
pub(crate) struct RelationData {
    /// Generated name
    pub(crate) name: &'static str,
    pub(crate) columns: TVec<ColumnId, TypeId>,
    pub(crate) kind: RelationKind,
}
impl RelationData {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new_table(
        name: &'static str,
        columns: TVec<ColumnId, TypeId>,
        index_to_info: TVec<IndexId, IndexInfo>,
        can_subsume: bool,
        can_delete: bool,
        extract_cost: Option<u64>,
        is_analysis_target: bool,
        is_analysis_source: bool,
        is_aggregate_target: bool,
        is_aggregate_source: bool,
        is_best_source: bool,
        commutative: bool,
        bound_slots: BTreeSet<ColumnId>,
    ) -> Self {
        Self {
            name,
            columns,
            kind: RelationKind::Table {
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
            },
        }
    }
    pub(crate) fn new_global(name: Option<&'static str>, ty: TypeId, id: GlobalId) -> Self {
        let name = name.unwrap_or(&*id.to_string().leak());
        Self {
            name,
            columns: iter::once(ty).collect(),
            kind: RelationKind::Global { id },
        }
    }
    pub(crate) fn new_extern_const(name: &'static str, ty: TypeId, expr: &'static str) -> Self {
        Self {
            name,
            columns: iter::once(ty).collect(),
            kind: RelationKind::ExternConst { expr },
        }
    }
    pub(crate) fn new_subst_best(name: &'static str, sort: TypeId) -> Self {
        Self {
            name,
            columns: [sort, sort, sort, sort].into_iter().collect(),
            kind: RelationKind::SubstBest { sort },
        }
    }
    pub(crate) fn new_primitive(
        ident: &'static str,
        columns: TVec<ColumnId, TypeId>,
        codegen: proc_macro2::TokenStream,
        out_col: Option<ColumnId>,
        takes_uf: bool,
        ctx_kind: PrimCtxKind,
        return_kind: PrimReturnKind,
    ) -> Self {
        Self {
            name: ident,
            columns,
            kind: RelationKind::Primitive {
                codegen,
                out_col,
                takes_uf,
                ctx_kind,
                return_kind,
            },
        }
    }

    pub(crate) fn can_radix_sort_new(&self, types: &TVec<TypeId, TypeData>) -> bool {
        self.columns.iter().copied().all(|x| types[x].is_repr_u32()) && self.columns.len() <= 4
    }
}

/// How to query this specific relation.
#[derive(Debug)]
pub enum RelationKind {
    /// A regular table.
    Table {
        /// The actual indexes we need to generate.
        index_to_info: TVec<IndexId, IndexInfo>,
        /// Whether any rule subsumes rows in this table.
        can_subsume: bool,
        /// Whether any rule or initial action deletes rows from this table.
        can_delete: bool,
        /// Extraction cost (`None` means `:unextractable`).
        extract_cost: Option<u64>,
        /// True if this unary FD table is the target of an `(analysis ...)` declaration.
        is_analysis_target: bool,
        /// True if inserts/merges on this table trigger one or more `(analysis ...)` hooks.
        is_analysis_source: bool,
        /// True if this table is maintained by an `(aggregate ...)` declaration.
        is_aggregate_target: bool,
        /// True if changes to this table trigger one or more `(aggregate ...)` refreshes.
        is_aggregate_source: bool,
        /// True if this constructor feeds a `(best-enode ...)` representative tracker.
        is_best_source: bool,
        /// True if this binary constructor canonically sorts its two key columns `(0, 1)`.
        commutative: bool,
        /// Column indices of `Slot` inputs that are bound (private/alpha-renamable) by this constructor.
        bound_slots: BTreeSet<ColumnId>,
    },
    Global {
        id: GlobalId,
    },
    ExternConst {
        expr: &'static str,
    },
    SubstBest {
        sort: TypeId,
    },
    Primitive {
        codegen: proc_macro2::TokenStream,
        out_col: Option<ColumnId>,
        takes_uf: bool,
        ctx_kind: PrimCtxKind,
        return_kind: PrimReturnKind,
    },
}

/// Note that storage is in sorted order, so key columns `{ 1, 0, 3 }` and value columns `{ 2 }`
/// would become something like `HashMap<[0,1,3], [2]>`
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub(crate) enum IndexInfo {
    // Something like `HashMap<(Math, Math), (Math,)>`
    Fd {
        key_columns: BTreeSet<ColumnId>,
        value_columns: BTreeMap<ColumnId, MergeTy>,
        /// I.e. `check3_0_1_2(keys, extra)` implemented by `iter2_0_1(keys).find(extra)`
        /// when `keys` is a primary key.
        generate_check_value_subsets: BTreeSet<BTreeSet<ColumnId>>,
    },
    /// Something like `HashMap<(Math,), SmallVec<[(Math, Math); 1]>>`
    NonFd {
        key_columns: BTreeSet<ColumnId>,
        value_columns: BTreeSet<ColumnId>,
    },
}

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub(crate) enum MergeTy {
    Union,
    Panic,
    Lattice {
        /// This must be:
        /// * A primitive relation
        /// * A binary function
        /// * (a lattice if we care about correctness)
        call: RelationId,
    },
}

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub(crate) enum GlobalCompute {
    Literal(Literal),
    // "call" some function
    Compute {
        relation: RelationId,
        args: &'static [GlobalId],
    },
}
impl GlobalCompute {
    pub(crate) fn new_i64(x: i64) -> Self {
        Self::Literal(Literal::I64(x))
    }
    pub(crate) fn new_bool(x: bool) -> Self {
        Self::Literal(Literal::Bool(x))
    }
    pub(crate) fn new_f64(x: OrdF64) -> Self {
        Self::Literal(Literal::F64(x))
    }
    pub(crate) fn new_string(s: String, intern: &mut crate::runtime::StringIntern) -> Self {
        Self::Literal(Literal::String(intern.intern(s)))
    }
    pub(crate) fn new_call(relation: RelationId, args: &[GlobalId]) -> Self {
        Self::Compute {
            relation,
            args: &*args.to_owned().leak(),
        }
    }
}
impl Default for GlobalCompute {
    fn default() -> Self {
        Self::Literal(Literal::default())
    }
}
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub(crate) enum Literal {
    I64(i64),
    String(crate::runtime::IString),
    Bool(bool),
    F64(OrdF64),
}
impl Default for Literal {
    fn default() -> Self {
        Self::I64(0)
    }
}

#[derive(Debug)]
pub(crate) struct VariableData {
    pub(crate) name: &'static str,
    pub(crate) type_: TypeId,
}
impl VariableData {
    pub(crate) fn new(name: &'static str, ty: TypeId) -> Self {
        Self { name, type_: ty }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Inclusion {
    All,
    Old,
    // New?
}

// TODO: make semantics of RuleTrie match TIR (make premise part of the edge rather than the node),
// specifically to allow rules without premises to enable top-level actions more easily.

#[derive(Clone, Debug)]
pub(crate) struct RuleTrie {
    pub(crate) premise: Premise,
    pub(crate) meta: Option<&'static str>,
    pub(crate) actions: Vec<Action>,
    pub(crate) then: Vec<RuleTrie>,
}
#[derive(Clone, Debug)]
pub(crate) enum Premise {
    Relation {
        relation: RelationId,
        /// Codegen tracks what variables are bound, determining the keys and values for this join.
        args: TVec<ColumnId, VariableId>,
        kind: PremiseKind,
    },
    /// Iterate (all)/(all new) elements of a type.
    #[allow(unused)]
    Forall { variable: VariableId, new: bool },
    /// if a == b { .. }
    /// Motivation is this transformation:
    /// for (x, x) in .. { .. }
    /// to
    /// for (x, y) in .. { if x == y { .. } }
    IfEq(VariableId, VariableId),
}
#[derive(Clone, Debug)]
pub(crate) enum PremiseKind {
    /// Iterate all new tuples in a relation (requires all unbound variables).
    IterNew,
    /// Indexed join with relation, binding any previously unbound variables.
    /// for (c) in relation.iter(a, b) { .. }
    ///
    /// Codegen tracks bound variables, which combined with `args` determine how to use `index`.
    Join {
        index: IndexId,
        inclusion: Inclusion,
    },
    /// Proceed only if at least one row matching the `args` pattern exists in `relation`.
    /// AKA semi-join.
    /// if relation.check(a, b) { .. }
    SemiJoin {
        index: IndexId,
        inclusion: Inclusion,
    },
}

#[derive(Clone, Debug)]
pub(crate) enum Action {
    /// Insert tuple with bound variables
    Insert {
        relation: RelationId,
        args: TVec<ColumnId, VariableId>,
    },
    /// Equate two bound variables.
    Equate(VariableId, VariableId),
    /// Get-or-insert e-class using functional dependency.
    Entry {
        relation: RelationId,
        args: TVec<ColumnId, VariableId>,
        index: IndexId,
    },
    /// Subsume tuple by key columns.
    Subsume {
        relation: RelationId,
        args: TVec<ColumnId, VariableId>,
    },
    /// Delete tuple by key columns (or all columns for a non-FD relation).
    Delete {
        relation: RelationId,
        args: TVec<ColumnId, VariableId>,
    },
    /// Record that a `(check ...)` / `:until` query matched and break early.
    CheckMatch,
    /// Panic in the generated rust code.
    #[allow(unused)]
    Panic(&'static str),
}

impl Theory {
    #[cfg(test)]
    pub(crate) fn dbg_summary(&self) -> String {
        return format!("{:#?}", Dbg(self));

        use itertools::Itertools as _;
        use std::{
            collections::BTreeMap,
            fmt::{Debug, Error, Formatter},
        };
        struct Dbg<'a, T>(&'a T);
        struct NoAlt<'a, T>(&'a T);
        impl<T: Debug> Debug for NoAlt<'_, T> {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result<(), Error> {
                f.write_fmt(format_args!("{:?}", self.0))
            }
        }

        impl Debug for Dbg<'_, Theory> {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result<(), Error> {
                let Theory {
                    name,
                    types,
                    containers: _,
                    analyses: _,
                    confluents: _,
                    aggregates: _,
                    best_enodes: _,
                    relations,
                    rule_variables,
                    global_variable_types,
                    named_globals: _,
                    named_schedules: _,
                    context_ty: _,
                    emit_budget: _,
                    rule_tries,
                    default_custom_rules: _,
                    named_rulesets,
                    check_plans: _,
                    initial,
                    interner: _,
                } = self.0;
                let mut dbg = f.debug_struct("Theory");
                dbg.field("name", name)
                    .field(
                        "types",
                        &types
                            .iter_enumerate()
                            .map(|(type_id, &TypeData { name, ref kind })| {
                                let kind = match kind {
                                    TypeKind::Symbolic => "[symbolic]",
                                    TypeKind::Slotted => "[slotted]",
                                    TypeKind::Primitive { type_path, .. } => type_path,
                                };
                                (
                                    DbgStr([type_id.to_string(), name.to_string()]),
                                    DbgStr([kind.to_string()]),
                                )
                            })
                            .collect::<BTreeMap<_, _>>(),
                    )
                    .field("relations", &relations.map(Dbg))
                    .field(
                        "rule_variables",
                        &rule_variables
                            .iter_enumerate()
                            .map(|(variable_id, &VariableData { name, type_ })| {
                                (
                                    DbgStr([variable_id.to_string(), name.to_string()]),
                                    DbgStr([type_.to_string()]),
                                )
                            })
                            .collect::<BTreeMap<_, _>>(),
                    )
                    .field("global_variable_types", global_variable_types)
                    .field(
                        "rule_tries",
                        &rule_tries.iter().map(Dbg).collect::<Vec<_>>(),
                    );
                if !named_rulesets.is_empty() {
                    dbg.field("named_rulesets", named_rulesets);
                }
                dbg.field("initial", &initial.iter().map(Dbg).collect::<Vec<_>>())
                    .finish()
            }
        }
        impl Debug for Dbg<'_, Option<RelationData>> {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result<(), Error> {
                let Some(RelationData {
                    name,
                    columns: param_types,
                    kind,
                }) = self.0
                else {
                    return f.write_str("(hir-only relation)");
                };
                f.debug_struct("RelationData")
                    .field("name", name)
                    .field("param_types", &NoAlt(param_types))
                    .field("kind", &Dbg(kind))
                    .finish()
            }
        }
        impl Debug for Dbg<'_, RelationKind> {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result<(), Error> {
                match self.0 {
                    RelationKind::Table {
                        index_to_info,
                        can_subsume: _,
                        can_delete: _,
                        extract_cost: _,
                        is_analysis_target: _,
                        is_analysis_source: _,
                        is_aggregate_target: _,
                        is_aggregate_source: _,
                        is_best_source: _,
                        commutative: _,
                        bound_slots: _,
                    } => f
                        .debug_struct("Table")
                        .field(
                            "index_to_info",
                            &NoAlt(&index_to_info.map(|index| {
                                let fmt = |cols: &BTreeSet<ColumnId>| {
                                    cols.iter().map(|ColumnId(x)| format!("{x}")).join("_")
                                };
                                match index {
                                    IndexInfo::Fd {
                                        key_columns,
                                        value_columns,
                                        generate_check_value_subsets,
                                    } => {
                                        let mut s = fmt(key_columns);
                                        use std::fmt::Write as _;
                                        if !value_columns.is_empty() {
                                            write!(
                                                s,
                                                "=>{}",
                                                value_columns
                                                    .iter()
                                                    .map(|(ColumnId(c), m)| match m {
                                                        MergeTy::Union => format!("{c}:union"),
                                                        MergeTy::Panic => format!("{c}:panic"),
                                                        MergeTy::Lattice { call } =>
                                                            format!("{c}:lattice({call})",),
                                                    })
                                                    .join("_"),
                                            )
                                            .unwrap();
                                        }
                                        if !generate_check_value_subsets.is_empty() {
                                            write!(
                                                s,
                                                " (check: {:?})",
                                                generate_check_value_subsets
                                                    .iter()
                                                    .map(|subset| subset
                                                        .union(key_columns)
                                                        .map(|&ColumnId(c)| c)
                                                        .collect::<BTreeSet<usize>>())
                                                    .collect::<BTreeSet<_>>()
                                            )
                                            .unwrap();
                                        }
                                        DbgStr([s])
                                    }
                                    IndexInfo::NonFd {
                                        key_columns,
                                        value_columns,
                                    } => DbgStr([format!(
                                        "{}=>{}",
                                        fmt(key_columns),
                                        fmt(value_columns)
                                    )]),
                                }
                            })),
                        )
                        .finish(),
                    RelationKind::Global { id } => {
                        write!(f, "{:?}", DbgStr(["Global".to_string(), id.to_string()]))
                    }
                    RelationKind::ExternConst { expr } => {
                        write!(
                            f,
                            "{:?}",
                            DbgStr(["ExternConst".to_string(), (*expr).to_string()])
                        )
                    }
                    RelationKind::SubstBest { sort } => {
                        write!(
                            f,
                            "{:?}",
                            DbgStr(["SubstBest".to_string(), sort.to_string()])
                        )
                    }
                    RelationKind::Primitive {
                        codegen: _,
                        out_col: _,
                        takes_uf: _,
                        ctx_kind: _,
                        return_kind: _,
                    } => {
                        write!(f, "{:?}", DbgStr(["Primitive".to_string()]))
                    }
                }
            }
        }
        impl Debug for Dbg<'_, RuleTrie> {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result<(), Error> {
                let RuleTrie {
                    premise,
                    meta,
                    actions,
                    then,
                } = self.0;
                write!(f, "premise: {:#?}", &Dbg(premise))?;
                if let Some(meta) = meta {
                    writeln!(f).unwrap();
                    write!(f, "meta: {meta:#?}")?;
                }
                if !actions.is_empty() {
                    writeln!(f).unwrap();
                    write!(
                        f,
                        "actions: {:#?}",
                        &actions.iter().map(Dbg).collect::<Vec<_>>()
                    )?;
                }
                if !then.is_empty() {
                    writeln!(f).unwrap();
                    write!(f, "then: {:#?}", &then.iter().map(Dbg).collect::<Vec<_>>())?;
                }
                Ok(())
            }
        }
        impl Debug for Dbg<'_, Premise> {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result<(), Error> {
                match self.0 {
                    Premise::Relation {
                        relation,
                        args,
                        kind: PremiseKind::IterNew,
                    } => {
                        write!(
                            f,
                            "{:?}",
                            DbgStr([
                                "IterNew".to_string(),
                                format!("{relation}({})", args.iter().join(", "))
                            ])
                        )
                    }
                    Premise::Relation {
                        relation,
                        args,
                        kind: PremiseKind::Join { index, inclusion },
                    } => {
                        write!(
                            f,
                            "{:?}",
                            DbgStr([
                                format!("Join{inclusion:?}"),
                                format!("{relation}({})", args.iter().join(", ")),
                                index.to_string()
                            ])
                        )
                    }
                    Premise::Relation {
                        relation,
                        args,
                        kind:
                            PremiseKind::SemiJoin {
                                index,
                                inclusion: _,
                            },
                    } => {
                        write!(
                            f,
                            "{:?}",
                            DbgStr([
                                "SemiJoin".to_string(),
                                format!("{relation}({})", args.iter().join(", ")),
                                index.to_string()
                            ])
                        )
                    }
                    Premise::Forall { variable, new } => {
                        write!(
                            f,
                            "{:?}",
                            DbgStr([
                                "Forall".to_string(),
                                variable.to_string(),
                                (if *new { "new" } else { "all" }).to_string()
                            ])
                        )
                    }
                    Premise::IfEq(a, b) => {
                        write!(f, "{:?}", DbgStr(["IfEq".to_string(), format!("{a}={b}")]))
                    }
                }
            }
        }
        impl Debug for Dbg<'_, Action> {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result<(), Error> {
                match self.0 {
                    Action::Insert { relation, args } => {
                        write!(
                            f,
                            "{:?}",
                            DbgStr([
                                "Action::Insert".to_string(),
                                format!("{relation}({})", args.iter().join(", "))
                            ])
                        )
                    }
                    Action::Equate(a, b) => {
                        write!(
                            f,
                            "{:?}",
                            DbgStr(["Action::Equate".to_string(), format!("{a}={b}")])
                        )
                    }
                    Action::Entry {
                        relation,
                        index,
                        args,
                    } => {
                        write!(
                            f,
                            "{:?}",
                            DbgStr([
                                "Action::Entry".to_string(),
                                format!("{relation}({}) on {index:?}", args.iter().join(", "))
                            ])
                        )
                    }
                    Action::Subsume { relation, args } => {
                        write!(
                            f,
                            "{:?}",
                            DbgStr([
                                "Action::Subsume".to_string(),
                                format!("{relation}({})", args.iter().join(", "))
                            ])
                        )
                    }
                    Action::Delete { relation, args } => {
                        write!(
                            f,
                            "{:?}",
                            DbgStr([
                                "Action::Delete".to_string(),
                                format!("{relation}({})", args.iter().join(", "))
                            ])
                        )
                    }
                    Action::CheckMatch => {
                        write!(f, "{:?}", DbgStr(["Action::CheckMatch".to_string()]))
                    }
                    Action::Panic(msg) => {
                        write!(f, "{:?}", DbgStr(["Panic".to_string(), (*msg).to_string()]))
                    }
                }
            }
        }
        impl Debug for Dbg<'_, Initial> {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result<(), Error> {
                match self.0 {
                    Initial::Run { ruleset, steps } => {
                        let mut dbg = f.debug_struct("Run");
                        if let Some(ruleset) = ruleset {
                            dbg.field("ruleset", ruleset);
                        }
                        dbg.field("steps", steps).finish()
                    }
                    Initial::RunSchedule(schedule) => {
                        f.debug_tuple("RunSchedule").field(schedule).finish()
                    }
                    Initial::ComputeGlobal { global_id, compute } => f
                        .debug_struct("ComputeGlobal")
                        .field("global_id", global_id)
                        .field("compute", &DbgStr([format!("{compute:?}")]))
                        .finish(),
                    Initial::Union(a, b) => f.debug_tuple("Union").field(a).field(b).finish(),
                    Initial::Set { relation, args } => f
                        .debug_struct("Set")
                        .field("relation", relation)
                        .field("args", args)
                        .finish(),
                    Initial::Subsume { relation, args } => f
                        .debug_struct("Subsume")
                        .field("relation", relation)
                        .field("args", args)
                        .finish(),
                    Initial::Delete { relation, args } => f
                        .debug_struct("Delete")
                        .field("relation", relation)
                        .field("args", args)
                        .finish(),
                    Initial::Check {
                        check_id,
                        expect_fail,
                        src,
                    } => f
                        .debug_struct("Check")
                        .field("check_id", check_id)
                        .field("expect_fail", expect_fail)
                        .field("src", src)
                        .finish(),
                    Initial::Push(count) => f.debug_tuple("Push").field(count).finish(),
                    Initial::Pop(count) => f.debug_tuple("Pop").field(count).finish(),
                    Initial::Panic(msg) => f.debug_tuple("Panic").field(msg).finish(),
                }
            }
        }

        #[derive(PartialOrd, Ord, PartialEq, Eq)]
        struct DbgStr<const N: usize>([String; N]);
        impl<const N: usize> Debug for DbgStr<N> {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result<(), Error> {
                if self.0.len() > 1 {
                    write!(f, "[")?;
                }
                for (i, e) in self.0.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{e}")?;
                }
                if self.0.len() > 1 {
                    write!(f, "]")?;
                }
                Ok(())
            }
        }
    }
}
