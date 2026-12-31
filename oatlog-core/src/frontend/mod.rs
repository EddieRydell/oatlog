//! Frontend, parse source text into HIR.

// TODO erik: After we have optimizations that introduce entry, we should probably make these
// equivalent:
//
// ```
// (= c (Add a b))
// (let f (Mul d e))
// ```
// ```
// (Add a b c)
// (Mul d e f)
// ```

#![allow(clippy::zero_sized_map_values, reason = "MapExt trait usage")]
#![allow(
    clippy::match_same_arms,
    reason = "return unimplemented_msg; \"false positive\""
)]
#![deny(unused_must_use)]
#![deny(clippy::let_underscore_untyped)]

use std::{
    collections::{BTreeMap, btree_map::Entry},
    fmt::Debug,
    hash::Hash,
    num::NonZeroU64,
};

use itertools::Itertools as _;
use proc_macro2::{Delimiter, Span, TokenStream, TokenTree};

pub(crate) use crate::frontend::{sexp::SexpSpan, span::MResult};
use crate::{
    Configuration, FileNotFoundAction,
    frontend::{
        sexp::{Literal, Sexp},
        span::{MError, QSpan, Spanned, Str, bare_, err_, register_span},
    },
    hir,
    ids::{ColumnId, GlobalId, Id, ImplicitRuleId, RelationId, TypeId, VariableId},
    lir,
    typed_vec::{TVec, tvec},
};

pub(crate) mod egglog_ast;
pub(crate) mod primitive;
pub(crate) mod sexp;
pub(crate) mod span;

trait ResultExt {
    fn add_err(self, syn_err: MError) -> Self;
}
impl<T> ResultExt for MResult<T> {
    fn add_err(self, new_err: MError) -> Self {
        self.map_err(|err| err.concat(new_err))
    }
}

trait VecExtClone<A, B, E> {
    fn mapf(&self, f: impl FnMut(A) -> Result<B, E>) -> Result<Vec<B>, E>;
}
impl<A: Clone, B, E> VecExtClone<A, B, E> for [A] {
    fn mapf(&self, f: impl FnMut(A) -> Result<B, E>) -> Result<Vec<B>, E> {
        self.iter().cloned().map(f).collect()
    }
}

pub(crate) fn parse_str_to_sexps(s: &'static str) -> MResult<Vec<ParseInput>> {
    let span = QSpan::new(Span::call_site(), s.to_string());
    let sexp = SexpSpan::parse_string(Some(span), s)?;
    Ok(vec![ParseInput::Sexp(sexp)])
}

pub(crate) enum ParseInput {
    Sexp(Vec<SexpSpan>),
    Rust(proc_macro2::TokenStream),
}
impl ParseInput {
    pub(crate) fn unwrap(self) -> Vec<SexpSpan> {
        if let ParseInput::Sexp(x) = self {
            x
        } else {
            panic!()
        }
    }
}

pub(crate) fn parse_to_sexps(x: proc_macro2::TokenStream) -> MResult<Vec<ParseInput>> {
    Ok(x.into_iter().map(|token_tree| {
        register_span!(,token_tree);
        match token_tree {
            TokenTree::Group(group) => {
                let stream = group.stream();
                match group.delimiter() {
                    Delimiter::Parenthesis => {
                        // compile_egraph!(((datatype Math (Add Math Math) (Sub Math Math))));
                        Ok(vec![ParseInput::Sexp(SexpSpan::parse_stream(stream)?)])
                    }
                    Delimiter::Brace => {
                        // compile_egraph!({ rust code });
                        Ok(vec![ParseInput::Rust(stream)])
                    },
                    Delimiter::Bracket => err!("brace not expected"),
                    Delimiter::None => {
                        // Invisible delimiters due to declarative macro invocation
                        parse_to_sexps(stream)
                    }
                }
            }
            TokenTree::Literal(literal) => {
                match syn::Lit::new(literal) {
                    syn::Lit::Str(literal) => {
                        // compile_egraph!("(datatype Math (Add Math Math) (Sub Math Math))");
                        Ok(vec![ParseInput::Sexp(SexpSpan::parse_string(span!(), literal.value().leak())?)])
                    }
                    _ => err!("expected a string literal"),
                }
            }
            TokenTree::Ident(_) | TokenTree::Punct(_) => {
                err!(
                    "expected egglog source code string literal or code wrapped in parenthesis, \
                        unexpected macro input `{token_tree}`"
                )
            }
        }
    }).collect::<MResult<Vec<Vec<ParseInput>>>>()?.into_iter().flatten().collect())
}

#[derive(Debug, Clone, PartialEq)]
struct TypeData {
    name: Str,
    /// `(Vec i64) -> ["Vec", "i64"]`
    collection: Option<Vec<Str>>,
    /// `i64 -> std::primitive::i64`
    primitive: Option<&'static str>,
    repr_u32: bool,
    slotted: bool,
}
impl TypeData {
    fn can_unify(&self) -> bool {
        self.primitive.is_none()
    }
}

/// A callable function. The first columns are input and if there is an output, it is the last
/// column.
#[derive(Debug, Clone)]
struct LangFunction {
    name: Str,
    inputs: TVec<ColumnId, TypeId>,

    insert_only: bool,

    /// Relations are represented as functions returning `Unit`.
    output: TypeId,
}
impl LangFunction {
    fn check_compatible(&self, inputs: &[Option<TypeId>], output: Option<TypeId>) -> bool {
        if self.inputs.len() != inputs.len() {
            return false;
        }
        for (my, other) in self.inputs.iter().zip(inputs.iter()) {
            if let Some(other) = other {
                if my != other {
                    return false;
                }
            }
        }
        if let Some(output) = output {
            if self.output != output {
                return false;
            }
        }
        true
    }
    fn new(name: Str, inputs: &[TypeId], output: Option<TypeId>, insert_only: bool) -> Self {
        // insert only = (function)
        Self {
            name,
            inputs: inputs.to_owned().into(),
            output: output.unwrap_or(TYPE_UNIT),
            insert_only,
        }
    }
}

/// To be used as args for `add_function`
enum EggFunctionKind {
    Constructor {
        output: TypeId,
        // None means it can not be extracted
        #[allow(unused, reason = "fix when implementing extraction.")]
        cost: Option<u64>,
        commutative: bool,
        bound_slots: Vec<usize>,
    },
    Function {
        output: TypeId,
        merge: Option<Spanned<Expr>>,
    },
    Relation,
}

/// To be used as args for `add_function`
enum FunctionKind {
    Primitive(primitive::PrimFunc),
    Egg {
        name: Str,
        inputs: Vec<TypeId>,
        kind: EggFunctionKind,
    },
}

#[derive(Debug)]
struct StringIds<T> {
    x: BTreeMap<&'static str, Spanned<T>>,
    label: &'static str,
}
impl<T: Id> StringIds<T> {
    fn add_unique(&mut self, s: Str) -> MResult<T> {
        let id = self.x.len().into();
        self.x
            .insert_unique(s.x, Spanned::new(id, s.span), self.label)?;
        Ok(id)
    }
    fn lookup(&self, s: Str) -> MResult<T> {
        if let Some(value) = self.x.get(s.x) {
            Ok(**value)
        } else {
            err_!(s.span, "{} {s} is not defined", (self.label))
        }
    }
    fn new(label: &'static str) -> Self {
        Self {
            x: BTreeMap::new(),
            label,
        }
    }
}

const BUILTIN_I64: &str = "i64";
const BUILTIN_F64: &str = "f64";
const BUILTIN_STRING: &str = "String";
const BUILTIN_BOOL: &str = "bool";
const BUILTIN_U32: &str = "u32";
const BUILTIN_SLOT: &str = "Slot";
const BUILTIN_UNIT: &str = "()"; // TODO: "()" -> "unit" to avoid fixup in backend.

pub(crate) const TYPE_UNIT: TypeId = TypeId(0);

const BUILTIN_SORTS: [(&str, &str, bool, TypeId); 7] = [
    (BUILTIN_UNIT, "std::primitive::unit", false, TYPE_UNIT),
    (BUILTIN_I64, "std::primitive::i64", false, TypeId(1)),
    (BUILTIN_F64, "OrdF64", false, TypeId(2)),
    // TODO: bool seems to work fine in tests.
    (BUILTIN_BOOL, "std::primitive::bool", true, TypeId(3)),
    (BUILTIN_STRING, "runtime::IString", true, TypeId(4)),
    (BUILTIN_U32, "std::primitive::u32", true, TypeId(5)),
    (BUILTIN_SLOT, "runtime::Slot", true, TypeId(6)),
];

#[derive(Debug, Clone, PartialEq)]
struct GlobalVariableInfo {
    ty: TypeId,
    relation_id: RelationId,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Ord, PartialOrd)]
enum ComputeMethod {
    Function {
        function: RelationId,
        args: Vec<GlobalId>,
    },
    Literal(Literal),
}

fn already_defined(
    identifier: &'static str,
    old: Option<QSpan>,
    new: Option<QSpan>,
    context: &'static str,
) -> MError {
    bare_!(new, "{context} {identifier} already defined").concat(bare_!(
        old,
        "{context} {identifier} originally defined here"
    ))
}

trait MapExt<K, V> {
    fn insert_unique(&mut self, k: K, v: V, context: &'static str) -> MResult<V>;
    fn lookup(&self, k: K, context: &'static str) -> MResult<V>;
}
impl<V: Clone> MapExt<Str, V> for BTreeMap<Str, V> {
    fn insert_unique(&mut self, k: Str, v: V, context: &'static str) -> MResult<V> {
        use std::collections::btree_map::Entry;
        match self.entry(k) {
            Entry::Vacant(entry) => {
                entry.insert(v.clone());
                Ok(v)
            }
            Entry::Occupied(entry) => Err(already_defined(k.x, entry.key().span, k.span, context)),
        }
    }

    fn lookup(&self, k: Str, context: &'static str) -> MResult<V> {
        match self.get(&k) {
            Some(x) => Ok(x.clone()),
            None => err_!(k.span, "{context} {k} is not defined"),
        }
    }
}
impl<V: Clone> MapExt<&'static str, Spanned<V>> for BTreeMap<&'static str, Spanned<V>> {
    fn insert_unique(
        &mut self,
        k: &'static str,
        v: Spanned<V>,
        context: &'static str,
    ) -> MResult<Spanned<V>> {
        use std::collections::btree_map::Entry;
        match self.entry(k) {
            Entry::Vacant(entry) => {
                entry.insert(v.clone());
                Ok(v)
            }
            Entry::Occupied(entry) => Err(already_defined(k, entry.get().span, v.span, context)),
        }
    }

    fn lookup(&self, k: &'static str, context: &'static str) -> MResult<Spanned<V>> {
        match self.get(&k) {
            Some(x) => Ok(x.clone()),
            None => err_!(None, "{context} {k} is not defined"),
        }
    }
}

// TODO: turn (let) globals into regular functions
// Make globals only contain literals and make codegen insert them directly.

/// Global parsing state
#[derive(Debug)]
pub(crate) struct Parser {
    /// Declared rulesets (`name -> confluent`).
    rulesets: BTreeMap<Str, bool>,

    /// Multiple functions may have identical names. Call-sites are disambiguated
    /// using type information, similar to C++ overloading.
    function_possible_ids: BTreeMap<Str, Vec<RelationId>>,

    /// All relations, including global, forall etc.
    hir_relations: TVec<RelationId, hir::Relation>,

    /// Data for Language-level functions. In order for a function to be "callable" it needs to be
    /// here, so this includes:
    /// * (function ..)
    /// * (relation ..)
    /// * (constructor ..)
    /// * primitive functions
    lang_relations: BTreeMap<RelationId, LangFunction>,

    /// Type data, containing additional info for primitives and collections.
    types: TVec<TypeId, TypeData>,
    /// Mapping type names to `TypeId`.
    type_ids: StringIds<TypeId>,
    /// Declared container sorts (`Vec`, `Set`, `Map`).
    containers: Vec<lir::ContainerSpec>,
    /// Declared eager e-class analyses (`(analysis ...)`).
    analyses: Vec<lir::AnalysisSpec>,
    /// Declared eager confluent rewrite hooks (`(confluent ...)`).
    confluents: Vec<lir::ConfluentSpec>,
    /// Declared incremental grouped aggregates (`(aggregate ...)`).
    aggregates: Vec<lir::AggregateSpec>,
    /// Declared incremental best-enode representative trackers (`(best-enode ...)`).
    best_enodes: Vec<lir::BestEnodeSpec>,
    /// Registered custom Rust rules (`(custom-rule ...)`).
    custom_rules: Vec<hir::CustomRule>,

    /// Every type has a forall relation containing all its instances.
    type_to_forall: BTreeMap<TypeId, RelationId>,

    /// Global variables are initialized at theory creation and can be accessed from all rules.
    global_variables: TVec<GlobalId, GlobalVariableInfo>,
    /// Global variables with different names but computed identically are mapped to a single `GlobalId`.
    global_variable_names: BTreeMap<Str, GlobalId>,
    /// Global variables are merged if they are computed identically.
    compute_to_global: BTreeMap<ComputeMethod, GlobalId>,
    /// Compile-time inline Rust constants (`extern-const`).
    extern_consts: BTreeMap<Str, (TypeId, RelationId)>,
    /// Named compiled schedules (`(schedule <name> <schedule>+)`).
    named_schedules: Vec<(&'static str, lir::Schedule)>,
    /// Optional user context type (`extern-context`).
    context_ty: Option<&'static str>,
    /// Whether to emit budgeted/stats rule-application methods (`(no-budget)` disables them).
    emit_budget: bool,
    /// True once `(fresh-slot)` has been registered (for theories with `:slotted` sorts).
    registered_fresh_slot: bool,
    /// Instructions to execute upon theory creation.
    initial: Vec<lir::Initial>,

    /// Rules written explicitly.
    symbolic_rules: Vec<hir::SymbolicRule>,
    /// Read-only check queries for `(check ...)`, `(fail (check ...))`, and `:until`.
    check_rules: Vec<hir::SymbolicRule>,

    interner: crate::runtime::StringIntern,
}
use egglog_ast::Expr;
impl Parser {
    pub(crate) fn new() -> Self {
        let mut parser = Parser {
            compute_to_global: BTreeMap::new(),
            extern_consts: BTreeMap::new(),
            named_schedules: Vec::new(),
            context_ty: None,
            emit_budget: true,
            registered_fresh_slot: false,
            function_possible_ids: BTreeMap::new(),
            global_variable_names: BTreeMap::new(),
            global_variables: TVec::new(),
            initial: Vec::new(),
            hir_relations: TVec::new(),
            rulesets: BTreeMap::new(),
            symbolic_rules: Vec::new(),
            check_rules: Vec::new(),
            type_ids: StringIds::new("type"),
            type_to_forall: BTreeMap::new(),
            types: TVec::new(),
            containers: Vec::new(),
            analyses: Vec::new(),
            confluents: Vec::new(),
            aggregates: Vec::new(),
            best_enodes: Vec::new(),
            custom_rules: Vec::new(),
            interner: crate::runtime::StringIntern::new(),
            lang_relations: BTreeMap::new(),
        };
        for (builtin, path, repr_u32, expected_id) in BUILTIN_SORTS {
            let id: TypeId = parser
                .add_sort(
                    Spanned::new(builtin, None),
                    None,
                    Some(path),
                    repr_u32,
                    false,
                )
                .unwrap();
            assert_eq!(id, expected_id);
        }
        let runtime_tokenstream = primitive::runtime_primitive_functions();
        parser.parse_primitives(runtime_tokenstream).unwrap();
        parser
    }
    pub(crate) fn ingest_all(
        &mut self,
        sexps: Vec<ParseInput>,
        config: Configuration,
    ) -> MResult<()> {
        for sexp in sexps {
            match sexp {
                ParseInput::Sexp(sexp) => {
                    self.parse_egglog_sexp(sexp, config)?;
                }
                ParseInput::Rust(primitive_functions) => {
                    self.parse_primitives(primitive_functions)?;
                }
            }
        }
        Ok(())
    }

    pub(crate) fn emit_hir(&self) -> hir::Theory {
        let types: TVec<TypeId, hir::Type> = self
            .types
            .iter()
            .map(|t| match t.primitive {
                Some(primitive) => hir::Type::new_primitive(*t.name, primitive, t.repr_u32),
                None if t.slotted => hir::Type::new_slotted(*t.name),
                None => hir::Type::new_symbolic(*t.name),
            })
            .collect();
        hir::Theory {
            symbolic_rules: self.symbolic_rules.clone(),
            rulesets: self.rulesets.keys().map(|k| **k).collect(),
            confluent_rulesets: self
                .rulesets
                .iter()
                .filter_map(|(k, &confluent)| confluent.then_some(**k))
                .collect(),
            check_rules: self.check_rules.clone(),
            relations: self.hir_relations.clone(),
            name: None,
            types,
            containers: self.containers.clone(),
            analyses: self.analyses.clone(),
            confluents: self.confluents.clone(),
            aggregates: self.aggregates.clone(),
            best_enodes: self.best_enodes.clone(),
            custom_rules: self.custom_rules.clone(),
            global_types: self.global_variables.iter().map(|i| i.ty).collect(),
            global_to_relation: self
                .global_variables
                .iter()
                .map(|i| i.relation_id)
                .collect(),
            named_globals: self
                .global_variable_names
                .iter()
                .map(|(k, &v)| (**k, v))
                .collect(),
            named_schedules: self.named_schedules.clone(),
            context_ty: self.context_ty,
            emit_budget: self.emit_budget,
            initial: self.initial.clone(),
            interner: self.interner.clone(),
        }
    }

    // TODO: parse to AST + forward declarations here
    pub(crate) fn parse_egglog_sexp(
        &mut self,
        sexp: Vec<SexpSpan>,
        config: Configuration,
    ) -> MResult<()> {
        let program = egglog_ast::parse_program(sexp.clone())?;
        self.parse_egglog_program(program, config)?;
        Ok(())
    }

    fn parse_egglog_program(
        &mut self,
        program: Vec<Spanned<egglog_ast::Statement>>,
        config: Configuration,
    ) -> MResult<()> {
        // TODO: forward declarations here.
        for ast in program {
            let span = ast.span;
            self.parse_egglog_ast(ast, config)
                .add_err(bare_!(span, "while parsing this toplevel expression"))?;
        }
        Ok(())
    }

    fn parse_egglog_ast(
        &mut self,
        ast: Spanned<egglog_ast::Statement>,
        config: Configuration,
    ) -> MResult<()> {
        // TODO: emit warnings for things that are ignored such as printing.
        register_span!(ast.span);
        let refuse_msg = err!("will not implement, this only makes sense for an interpreter");
        match ast.x {
            egglog_ast::Statement::SetOption { .. } => return refuse_msg,
            egglog_ast::Statement::Sort {
                name,
                primitive,
                slotted,
            } => {
                if let Some((container, args)) = primitive {
                    let _: TypeId = self.add_container_sort(name, container, args)?;
                } else {
                    let _: TypeId = self.add_sort(name, None, None, !slotted, slotted)?;
                }
            }
            egglog_ast::Statement::ExternSort {
                name,
                type_path,
                repr_u32,
            } => {
                let _: TypeId = self.add_sort(name, None, Some(*type_path), repr_u32, false)?;
            }
            egglog_ast::Statement::ExternConst { name, ty, expr } => {
                let ty_id = self.type_ids.lookup(ty)?;
                if self.types[ty_id].can_unify() {
                    return err!("extern-const type must be a primitive or extern-sort");
                }
                if self.extern_consts.contains_key(&name)
                    || self.global_variable_names.contains_key(&name)
                {
                    return err!("constant or global `{name}` already defined");
                }
                let rel_id = self
                    .hir_relations
                    .push(hir::Relation::extern_const(*name, ty_id, *expr));
                self.extern_consts.insert(name, (ty_id, rel_id));
            }
            egglog_ast::Statement::ExternContext { type_path } => {
                if self.context_ty.is_some() {
                    return err!("extern-context already defined");
                }
                self.context_ty = Some(*type_path);
            }
            egglog_ast::Statement::NoBudget => {
                self.emit_budget = false;
            }
            egglog_ast::Statement::Datatype {
                name,
                slotted,
                variants,
            } => {
                let output = self.add_sort(name, None, None, !slotted, slotted)?;
                for egglog_ast::Variant {
                    name,
                    types,
                    bound_slots,
                    cost,
                    commutative,
                } in variants.into_iter().map(|x| x.x)
                {
                    self.add_function(FunctionKind::Egg {
                        name,
                        inputs: types.mapf(|x| self.type_ids.lookup(x))?,
                        kind: EggFunctionKind::Constructor {
                            output,
                            cost,
                            commutative,
                            bound_slots,
                        },
                    })?;
                }
            }
            egglog_ast::Statement::Datatypes { datatypes } => {
                // Pass 1a: register all regular datatype sorts so mutually recursive references resolve.
                for item in &datatypes {
                    let (name, sub) = &item.x;
                    if let egglog_ast::SubDatatypes::Variants { slotted, .. } = sub {
                        let _: TypeId = self.add_sort(*name, None, None, !*slotted, *slotted)?;
                    }
                }
                // Pass 1b: register any nested sort declarations (e.g., containers) that may reference the sorts above.
                for item in &datatypes {
                    let (name, sub) = &item.x;
                    if let egglog_ast::SubDatatypes::NewSort(container, args) = sub {
                        self.parse_egglog_ast(
                            Spanned::new(
                                egglog_ast::Statement::Sort {
                                    name: *name,
                                    primitive: Some((*container, args.clone())),
                                    slotted: false,
                                },
                                item.span,
                            ),
                            config,
                        )?;
                    }
                }
                // Pass 2: register all constructors for every datatype.
                for item in datatypes {
                    let (name, sub) = item.x;
                    if let egglog_ast::SubDatatypes::Variants { variants, .. } = sub {
                        let output = self.type_ids.lookup(name)?;
                        for egglog_ast::Variant {
                            name,
                            types,
                            bound_slots,
                            cost,
                            commutative,
                        } in variants.into_iter().map(|x| x.x)
                        {
                            self.add_function(FunctionKind::Egg {
                                name,
                                inputs: types.mapf(|x| self.type_ids.lookup(x))?,
                                kind: EggFunctionKind::Constructor {
                                    output,
                                    cost,
                                    commutative,
                                    bound_slots,
                                },
                            })?;
                        }
                    }
                }
            }
            egglog_ast::Statement::Constructor {
                name,
                input,
                bound_slots,
                output,
                cost,
                commutative,
            } => {
                self.add_function(FunctionKind::Egg {
                    name,
                    inputs: input.mapf(|x| self.type_ids.lookup(x))?,
                    kind: EggFunctionKind::Constructor {
                        output: self.type_ids.lookup(output)?,
                        cost,
                        commutative,
                        bound_slots,
                    },
                })?;
            }
            egglog_ast::Statement::Relation { name, input } => {
                self.add_function(FunctionKind::Egg {
                    name,
                    inputs: input.mapf(|x| self.type_ids.lookup(x))?,
                    kind: EggFunctionKind::Relation,
                })?;
            }
            egglog_ast::Statement::Function {
                name,
                input,
                output,
                merge,
            } => {
                self.add_function(FunctionKind::Egg {
                    name,
                    inputs: input.mapf(|x| self.type_ids.lookup(x))?,
                    kind: EggFunctionKind::Function {
                        output: self.type_ids.lookup(output)?,
                        merge,
                    },
                })?;
            }
            egglog_ast::Statement::Analysis {
                name,
                sort,
                output,
                merge,
                on_insert,
            } => {
                self.add_analysis(name, sort, output, merge, on_insert)?;
            }
            egglog_ast::Statement::Confluent {
                sort,
                analysis,
                on_insert,
            } => {
                self.add_confluent(sort, analysis, on_insert)?;
            }
            egglog_ast::Statement::Aggregate {
                name,
                keys,
                out_items,
                out_sort,
                from_rel,
                from_vars,
                op,
            } => {
                self.add_aggregate(name, keys, out_items, out_sort, from_rel, from_vars, op)?;
            }
            egglog_ast::Statement::BestEnode {
                sort,
                analysis,
                cost_fn,
            } => {
                self.add_best_enode(sort, analysis, cost_fn)?;
            }
            egglog_ast::Statement::CustomRule {
                fn_path,
                ruleset,
                triggers,
            } => {
                self.add_custom_rule(fn_path, ruleset, triggers)?;
            }
            egglog_ast::Statement::AddRuleSet { name, confluent } => {
                self.rulesets.insert_unique(name, confluent, "ruleset")?;
            }
            egglog_ast::Statement::UnstableCombinedRuleset(..) => {
                return refuse_msg;
            }
            egglog_ast::Statement::Rule {
                name,
                ruleset,
                rule,
            } => {
                let egglog_ast::Rule { facts, actions } = rule;
                for expanded in expand_any_of(facts) {
                    compile_rule::add_rule(
                        self,
                        name,
                        ruleset,
                        expanded,
                        actions.clone(),
                        span!(),
                    )?;
                }
            }
            egglog_ast::Statement::Rewrite {
                ruleset,
                rewrite,
                mut subsume,
            } => {
                if let Some(rs) = ruleset
                    && self.rulesets.get(&rs).copied().unwrap_or(false)
                {
                    subsume = true;
                }
                let egglog_ast::Rewrite {
                    lhs,
                    rhs,
                    conditions,
                } = rewrite;

                let mut facts = conditions;
                let internal = spanned!("__internal_eq");
                facts.push(Spanned::new(
                    egglog_ast::Fact::Eq(lhs.clone(), spanned!(Expr::Var(internal))),
                    lhs.span,
                ));
                let mut actions = vec![Spanned::new(
                    egglog_ast::Action::Union {
                        lhs: spanned!(Expr::Var(internal)),
                        rhs: rhs.clone(),
                    },
                    rhs.span,
                )];
                if subsume {
                    let Expr::Call(table, args) = &lhs.x else {
                        return err!("cannot subsume non-constructor lhs");
                    };
                    actions.push(Spanned::new(
                        egglog_ast::Action::Change {
                            table: *table,
                            args: args.clone(),
                            change: egglog_ast::Change::Subsume,
                        },
                        lhs.span,
                    ));
                }
                for expanded in expand_any_of(facts) {
                    compile_rule::add_rule(
                        self,
                        None,
                        ruleset,
                        expanded,
                        actions.clone(),
                        span!(),
                    )?;
                }
            }
            egglog_ast::Statement::BiRewrite { ruleset, rewrite } => {
                let egglog_ast::Rewrite {
                    lhs,
                    rhs,
                    conditions,
                } = rewrite;

                for (lhs, rhs, mut facts) in [
                    (lhs.clone(), rhs.clone(), conditions.clone()),
                    (rhs, lhs, conditions),
                ] {
                    let internal = spanned!("__internal_eq");
                    facts.push(Spanned::new(
                        egglog_ast::Fact::Eq(lhs.clone(), spanned!(Expr::Var(internal))),
                        lhs.span,
                    ));
                    let actions = vec![Spanned::new(
                        egglog_ast::Action::Union {
                            lhs: spanned!(Expr::Var(internal)),
                            rhs: rhs.clone(),
                        },
                        rhs.span,
                    )];
                    for expanded in expand_any_of(facts) {
                        compile_rule::add_rule(
                            self,
                            None,
                            ruleset,
                            expanded,
                            actions.clone(),
                            span!(),
                        )?;
                    }
                }
            }
            egglog_ast::Statement::Action(action) => match action.x {
                egglog_ast::Action::Let { name, expr } => {
                    self.add_toplevel_binding(Some(name), expr)?;
                }
                egglog_ast::Action::Set {
                    table,
                    args,
                    result,
                } => {
                    let (rel_id, mut arg_globals) =
                        self.resolve_toplevel_table_call(table, args)?;
                    let expected_out = self.lang_relations[&rel_id].output;
                    let (res_id, res_ty) =
                        self.eval_toplevel_expr_typed(result, Some(expected_out))?;
                    if expected_out != res_ty {
                        return err!("set value type mismatch");
                    }
                    arg_globals.push(res_id);
                    self.initial.push(lir::Initial::Set {
                        relation: rel_id,
                        args: arg_globals,
                    });
                }
                egglog_ast::Action::Panic { message } => {
                    self.initial.push(lir::Initial::Panic(*message));
                }
                egglog_ast::Action::Union { lhs, rhs } => {
                    let (lhs_id, lhs_ty) = self.eval_toplevel_expr(lhs)?;
                    let (rhs_id, rhs_ty) = self.eval_toplevel_expr(rhs)?;
                    if lhs_ty != rhs_ty || !self.types[lhs_ty].can_unify() {
                        return err!("union requires two expressions of the same symbolic sort");
                    }
                    self.initial.push(lir::Initial::Union(lhs_id, rhs_id));
                }
                egglog_ast::Action::Expr(expr) => {
                    self.add_toplevel_binding(None, expr)?;
                }
                egglog_ast::Action::Change {
                    table,
                    args,
                    change,
                } => {
                    let (rel_id, arg_globals) = self.resolve_toplevel_table_call(table, args)?;
                    match change {
                        egglog_ast::Change::Subsume => {
                            let rel = &self.hir_relations[rel_id];
                            if !matches!(rel.kind, hir::RelationTy::Table)
                                || rel.implicit_rules.len() == 0
                            {
                                return err!(
                                    "subsume is only supported on constructors and functions"
                                );
                            }
                            self.initial.push(lir::Initial::Subsume {
                                relation: rel_id,
                                args: arg_globals,
                            });
                        }
                        egglog_ast::Change::Delete => {
                            let rel = &self.hir_relations[rel_id];
                            if !matches!(rel.kind, hir::RelationTy::Table) {
                                return err!("delete is only supported on table relations");
                            }
                            self.initial.push(lir::Initial::Delete {
                                relation: rel_id,
                                args: arg_globals,
                            });
                        }
                    }
                }
                egglog_ast::Action::Extract { .. } => return refuse_msg,
            },
            egglog_ast::Statement::RunSchedule(schedule) => match schedule.x {
                egglog_ast::Schedule::Repeat(repeat, ref inner)
                    if matches!(
                        **inner,
                        egglog_ast::Schedule::Run(egglog_ast::RunConfig { until: None, .. })
                    ) =>
                {
                    let egglog_ast::Schedule::Run(egglog_ast::RunConfig {
                        ruleset,
                        until: None,
                    }) = **inner
                    else {
                        unreachable!()
                    };
                    if let Some(rs) = ruleset {
                        if !self.rulesets.contains_key(&rs) {
                            return err!("unknown ruleset");
                        }
                    }
                    if let Some(repeat) = NonZeroU64::new(repeat) {
                        self.initial
                            .push(lir::Initial::run(ruleset.map(|x| *x), repeat));
                    }
                }
                other => {
                    let lowered = self.lower_schedule(other, span!())?;
                    self.initial.push(lir::Initial::RunSchedule(lowered));
                }
            },
            egglog_ast::Statement::NamedSchedule { name, schedule } => {
                if self.named_schedules.iter().any(|(n, _)| *n == *name) {
                    return err!("schedule `{name}` already defined");
                }
                let lowered = self.lower_schedule(schedule.x, schedule.span)?;
                self.named_schedules.push((*name, lowered));
            }
            egglog_ast::Statement::PrintOverallStatistics => {
                // ignored
            }
            egglog_ast::Statement::Simplify { .. } => return err!("not implemented"),
            egglog_ast::Statement::QueryExtract { .. } => {
                return err!("not implemented");
            }
            egglog_ast::Statement::Check(facts) => {
                let src = span!().map_or("", |x| x.text_compact);
                let check_id = self.add_check_query(facts, span!())?;
                self.initial.push(lir::Initial::Check {
                    check_id,
                    expect_fail: false,
                    src,
                });
            }
            egglog_ast::Statement::PrintFunction(..) => {
                // ignored
            }
            egglog_ast::Statement::PrintSize(..) => {
                // ignored
            }
            egglog_ast::Statement::Input { .. } => {
                return refuse_msg;
            }
            egglog_ast::Statement::Output { .. } => {
                return refuse_msg;
            }
            egglog_ast::Statement::Push(count) => {
                self.initial.push(lir::Initial::Push(count));
            }
            egglog_ast::Statement::Pop(count) => {
                self.initial.push(lir::Initial::Pop(count));
            }
            egglog_ast::Statement::Fail(inner) => match inner.x {
                egglog_ast::Statement::Check(facts) => {
                    let src = inner.span.map_or("", |x| x.text_compact);
                    let check_id = self.add_check_query(facts, inner.span)?;
                    self.initial.push(lir::Initial::Check {
                        check_id,
                        expect_fail: true,
                        src,
                    });
                }
                _ => {
                    // Other `(fail <stmt>)` statements are ignored as before.
                }
            },
            egglog_ast::Statement::Include(filepath) => {
                let working_directory = std::env::current_dir().unwrap();
                tracing::info!(?working_directory, "include relative to");
                let working_directory = &working_directory;
                let span = filepath.span;
                let filepath = filepath.x;
                let filepath_canon = std::path::absolute(filepath).unwrap();
                let filepath_canon = &*filepath_canon.to_str().unwrap().to_owned().leak();

                let content =
                    std::fs::read_to_string(filepath).map_err(|e| match config.file_not_found {
                        FileNotFoundAction::ImmediatePanic => {
                            panic!("error opening {filepath_canon}: {e}, working directory is {working_directory:?}")
                        }
                        FileNotFoundAction::EmitError => {
                            bare_!(span, "error opening {filepath_canon}: {e}, working directory is {working_directory:?}")
                        }
                    })?;

                let content = &*content.leak();

                self.parse_egglog_sexp(SexpSpan::parse_string(span, content)?, config)
                    .map_err(|mut e| {
                        e.push(bare_!(span, "while reading {filepath}"));
                        e.resolve(Some(filepath), Some(content))
                    })?;
            }
        }
        Ok(())
    }

    fn add_sort(
        &mut self,
        name: Str,
        collection: Option<Vec<Str>>,
        primitive: Option<&'static str>,
        repr_u32: bool,
        slotted: bool,
    ) -> MResult<TypeId> {
        let type_id = self.type_ids.add_unique(name)?;
        self.types.push_expected(
            type_id,
            TypeData {
                name,
                collection: collection.clone(),
                primitive,
                repr_u32,
                slotted,
            },
        );
        // Auto-register `!=` for every sort except `()` and `i64` (which defines `!=` in runtime primitives).
        if *name != BUILTIN_UNIT && *name != BUILTIN_I64 {
            use heck::{ToPascalCase as _, ToSnakeCase as _};
            let snake = name.to_snake_case();
            let fn_ident = quote::format_ident!("oatlog_ne_{snake}");
            let (item_fn, takes_uf): (syn::ItemFn, bool) = if slotted {
                let pascal = quote::format_ident!("{}", name.to_pascal_case());
                let uf_field = quote::format_ident!("{snake}_");
                (
                    syn::parse2(quote::quote! {
                        fn #fn_ident(uf: &mut Unification, a: runtime::Applied<#pascal>, b: runtime::Applied<#pascal>) -> bool {
                            !uf.#uf_field.are_equal_applied(&mut uf.slots, a, b)
                        }
                    })
                    .unwrap(),
                    true,
                )
            } else {
                let rust_ty: proc_macro2::TokenStream = match primitive {
                    Some(path) => path.parse().unwrap(),
                    None => {
                        let ident = quote::format_ident!("{}", name.to_pascal_case());
                        quote::quote!(#ident)
                    }
                };
                (
                    syn::parse2(quote::quote! {
                        fn #fn_ident(a: #rust_ty, b: #rust_ty) -> bool {
                            a != b
                        }
                    })
                    .unwrap(),
                    false,
                )
            };
            let ne_prim = primitive::PrimFunc {
                name: Spanned::new("!=", None),
                columns: [type_id, type_id].into_iter().collect(),
                indexes: [primitive::PrimIndex {
                    out: std::collections::BTreeSet::new(),
                    index_to_main: [ColumnId(0), ColumnId(1)].into_iter().collect(),
                    fd: true,
                    syn: item_fn,
                    ident: fn_ident.to_string(),
                    takes_uf,
                    ctx_kind: primitive::PrimCtxKind::None,
                    return_kind: primitive::PrimReturnKind::BoolPred,
                }]
                .into_iter()
                .collect(),
            };
            self.add_function(FunctionKind::Primitive(ne_prim))?;
        }
        if slotted {
            use heck::{ToPascalCase as _, ToSnakeCase as _};
            let slot_ty = self
                .type_ids
                .lookup(Spanned::new(BUILTIN_SLOT, None))
                .unwrap();
            if !self.registered_fresh_slot {
                self.registered_fresh_slot = true;
                let fresh_fn: syn::ItemFn = syn::parse2(quote::quote! {
                    fn oatlog_fresh_slot(uf: &mut Unification) -> runtime::Slot {
                        uf.slots.fresh_slot()
                    }
                })
                .unwrap();
                let fresh_prim = primitive::PrimFunc {
                    name: Spanned::new("fresh-slot", None),
                    columns: [slot_ty].into_iter().collect(),
                    indexes: [primitive::PrimIndex {
                        out: std::iter::once(ColumnId(0)).collect(),
                        index_to_main: [ColumnId(0)].into_iter().collect(),
                        fd: true,
                        syn: fresh_fn,
                        ident: "oatlog_fresh_slot".to_owned(),
                        takes_uf: true,
                        ctx_kind: primitive::PrimCtxKind::None,
                        return_kind: primitive::PrimReturnKind::DirectVal,
                    }]
                    .into_iter()
                    .collect(),
                };
                self.add_function(FunctionKind::Primitive(fresh_prim))?;
            }
            let pascal = quote::format_ident!("{}", name.to_pascal_case());
            let snake = name.to_snake_case();
            let uf_field = quote::format_ident!("{snake}_");
            let free_ident = quote::format_ident!("oatlog_slot_free_in_{snake}");
            let not_free_ident = quote::format_ident!("oatlog_slot_not_free_in_{snake}");
            for (egg_name, fn_ident, negated) in [
                ("slot-free-in", free_ident, false),
                ("slot-not-free-in", not_free_ident, true),
            ] {
                let body = if negated {
                    quote::quote! {
                        let c = uf.#uf_field.find_applied(&mut uf.slots, x);
                        !uf.slots.contains_value(c.map, s)
                    }
                } else {
                    quote::quote! {
                        let c = uf.#uf_field.find_applied(&mut uf.slots, x);
                        uf.slots.contains_value(c.map, s)
                    }
                };
                let item_fn: syn::ItemFn = syn::parse2(quote::quote! {
                    fn #fn_ident(uf: &mut Unification, x: runtime::Applied<#pascal>, s: runtime::Slot) -> bool {
                        #body
                    }
                })
                .unwrap();
                let prim = primitive::PrimFunc {
                    name: Spanned::new(egg_name, None),
                    columns: [type_id, slot_ty].into_iter().collect(),
                    indexes: [primitive::PrimIndex {
                        out: std::collections::BTreeSet::new(),
                        index_to_main: [ColumnId(0), ColumnId(1)].into_iter().collect(),
                        fd: true,
                        syn: item_fn,
                        ident: fn_ident.to_string(),
                        takes_uf: true,
                        ctx_kind: primitive::PrimCtxKind::None,
                        return_kind: primitive::PrimReturnKind::BoolPred,
                    }]
                    .into_iter()
                    .collect(),
                };
                self.add_function(FunctionKind::Primitive(prim))?;
            }
        }
        if primitive.is_none() {
            let relation_id = self
                .hir_relations
                .push(hir::Relation::forall(*name, type_id));

            // TODO: add forall lang function.

            self.type_to_forall.insert(type_id, relation_id);
        }
        Ok(type_id)
    }

    fn rust_type_tokens(&self, ty: TypeId) -> proc_macro2::TokenStream {
        use heck::ToPascalCase as _;
        match self.types[ty].primitive {
            Some(path) => path.parse().unwrap(),
            None if self.types[ty].slotted => {
                let ident = quote::format_ident!("{}", self.types[ty].name.to_pascal_case());
                quote::quote!(runtime::Applied<#ident>)
            }
            None => {
                let ident = quote::format_ident!("{}", self.types[ty].name.to_pascal_case());
                quote::quote!(#ident)
            }
        }
    }

    fn canon_var_tokens(&self, ty: TypeId, var: &syn::Ident) -> proc_macro2::TokenStream {
        use heck::ToSnakeCase as _;
        if self.types[ty].slotted {
            let uf = quote::format_ident!("{}_", self.types[ty].name.to_snake_case());
            quote::quote!(let #var = uf.#uf.find_applied(&mut uf.slots, #var);)
        } else if self.types[ty].can_unify() {
            let uf = quote::format_ident!("{}_", self.types[ty].name.to_snake_case());
            quote::quote!(let #var = uf.#uf.find(#var);)
        } else {
            quote::quote!()
        }
    }

    fn register_uf_prim(
        &mut self,
        egg_name: &'static str,
        columns: Vec<TypeId>,
        has_output: bool,
        item_fn: syn::ItemFn,
    ) -> MResult<()> {
        let ident = item_fn.sig.ident.to_string();
        let mut out = std::collections::BTreeSet::new();
        if has_output {
            out.insert(ColumnId(columns.len() - 1));
        }
        let index_to_main = (0..columns.len()).map(ColumnId).collect();
        let prim = primitive::PrimFunc {
            name: Spanned::new(egg_name, None),
            columns: columns.into_iter().collect(),
            indexes: [primitive::PrimIndex {
                out,
                index_to_main,
                fd: true,
                syn: item_fn,
                ident,
                takes_uf: true,
                ctx_kind: primitive::PrimCtxKind::None,
                return_kind: primitive::PrimReturnKind::Iter,
            }]
            .into_iter()
            .collect(),
        };
        self.add_function(FunctionKind::Primitive(prim))
    }

    fn add_container_sort(
        &mut self,
        name: Str,
        container: Str,
        args: Vec<Spanned<Expr>>,
    ) -> MResult<TypeId> {
        use heck::{ToPascalCase as _, ToSnakeCase as _};

        let parse_type_arg = |parser: &Self, expr: &Spanned<Expr>| -> MResult<TypeId> {
            match &expr.x {
                Expr::Var(s) => parser.type_ids.lookup(*s),
                _ => err_!(expr.span, "expected sort name as container type parameter"),
            }
        };

        let (kind, is_symbolic) = match *container {
            "Vec" => {
                let [elem_expr] = args.as_slice() else {
                    return err_!(container.span, "Vec expects exactly 1 type parameter");
                };
                let elem_ty = parse_type_arg(self, elem_expr)?;
                (
                    lir::ContainerKind::Vec(elem_ty),
                    self.types[elem_ty].can_unify(),
                )
            }
            "Set" => {
                let [elem_expr] = args.as_slice() else {
                    return err_!(container.span, "Set expects exactly 1 type parameter");
                };
                let elem_ty = parse_type_arg(self, elem_expr)?;
                (
                    lir::ContainerKind::Set(elem_ty),
                    self.types[elem_ty].can_unify(),
                )
            }
            "Map" => {
                let [key_expr, val_expr] = args.as_slice() else {
                    return err_!(container.span, "Map expects exactly 2 type parameters");
                };
                let key_ty = parse_type_arg(self, key_expr)?;
                let val_ty = parse_type_arg(self, val_expr)?;
                (
                    lir::ContainerKind::Map(key_ty, val_ty),
                    self.types[key_ty].can_unify() || self.types[val_ty].can_unify(),
                )
            }
            other => {
                return err_!(
                    container.span,
                    "unsupported container sort `{other}` (expected Vec, Set, or Map)"
                );
            }
        };

        let pascal_name: &'static str = name.to_pascal_case().leak();
        let snake_name = name.to_snake_case();
        let prim_path = if is_symbolic { None } else { Some(pascal_name) };
        let sort_ty_id = self.add_sort(name, Some(vec![container]), prim_path, true, false)?;
        self.containers.push(lir::ContainerSpec {
            ty: sort_ty_id,
            kind: kind.clone(),
        });

        let sort_ty = quote::format_ident!("{pascal_name}");
        let arena_field = quote::format_ident!("{snake_name}_");
        let uf_field = quote::format_ident!("{snake_name}_");
        let i64_ty = self
            .type_ids
            .lookup(Spanned::new(BUILTIN_I64, None))
            .unwrap();

        let intern_val = if is_symbolic {
            quote::quote!(uf.containers.#arena_field.intern_sym(&mut uf.#uf_field, val))
        } else {
            quote::quote!(uf.containers.#arena_field.intern_prim(val))
        };
        let canon_self = |v: &syn::Ident| {
            if is_symbolic {
                quote::quote!(let #v = uf.#uf_field.find(#v);)
            } else {
                quote::quote!()
            }
        };

        match kind {
            lir::ContainerKind::Vec(elem_ty_id) => {
                let elem_ty = self.rust_type_tokens(elem_ty_id);
                let v_id = quote::format_ident!("v");
                let a_id = quote::format_ident!("a");
                let b_id = quote::format_ident!("b");
                let x_id = quote::format_ident!("x");
                let e_id = quote::format_ident!("e");
                let canon_v = canon_self(&v_id);
                let canon_a = canon_self(&a_id);
                let canon_b = canon_self(&b_id);
                let canon_x = self.canon_var_tokens(elem_ty_id, &x_id);
                let canon_e = self.canon_var_tokens(elem_ty_id, &e_id);

                let fn_empty = quote::format_ident!("oatlog_vec_empty_{snake_name}");
                self.register_uf_prim(
                    "vec-empty",
                    vec![sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_empty(uf: &mut Unification) -> std::option::IntoIter<(#sort_ty,)> {
                            let val = Vec::new();
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_singleton = quote::format_ident!("oatlog_vec_singleton_{snake_name}");
                self.register_uf_prim(
                    "vec-singleton",
                    vec![elem_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_singleton(uf: &mut Unification, #x_id: #elem_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_x
                            let val = vec![#x_id];
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_push = quote::format_ident!("oatlog_vec_push_{snake_name}");
                self.register_uf_prim(
                    "vec-push",
                    vec![sort_ty_id, elem_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_push(uf: &mut Unification, #v_id: #sort_ty, #x_id: #elem_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_v
                            #canon_x
                            let mut val = uf.containers.#arena_field.get(#v_id).to_vec();
                            val.push(#x_id);
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_pop = quote::format_ident!("oatlog_vec_pop_{snake_name}");
                self.register_uf_prim(
                    "vec-pop",
                    vec![sort_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_pop(uf: &mut Unification, #v_id: #sort_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_v
                            let mut val = uf.containers.#arena_field.get(#v_id).to_vec();
                            if val.pop().is_none() {
                                return None.into_iter();
                            }
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_len = quote::format_ident!("oatlog_vec_length_{snake_name}");
                self.register_uf_prim(
                    "vec-length",
                    vec![sort_ty_id, i64_ty],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut, clippy::unwrap_used)]
                        fn #fn_len(uf: &mut Unification, #v_id: #sort_ty) -> std::option::IntoIter<(i64,)> {
                            #canon_v
                            Some((i64::try_from(uf.containers.#arena_field.get(#v_id).len()).unwrap(),)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_get = quote::format_ident!("oatlog_vec_get_{snake_name}");
                self.register_uf_prim(
                    "vec-get",
                    vec![sort_ty_id, i64_ty, elem_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_get(uf: &mut Unification, #v_id: #sort_ty, idx: i64) -> std::option::IntoIter<(#elem_ty,)> {
                            #canon_v
                            let Ok(i) = usize::try_from(idx) else { return None.into_iter(); };
                            let Some(&#x_id) = uf.containers.#arena_field.get(#v_id).get(i) else { return None.into_iter(); };
                            #canon_x
                            Some((#x_id,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_set = quote::format_ident!("oatlog_vec_set_{snake_name}");
                self.register_uf_prim(
                    "vec-set",
                    vec![sort_ty_id, i64_ty, elem_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_set(uf: &mut Unification, #v_id: #sort_ty, idx: i64, #x_id: #elem_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_v
                            #canon_x
                            let Ok(i) = usize::try_from(idx) else { return None.into_iter(); };
                            let mut val = uf.containers.#arena_field.get(#v_id).to_vec();
                            if i >= val.len() { return None.into_iter(); }
                            val[i] = #x_id;
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_append = quote::format_ident!("oatlog_vec_append_{snake_name}");
                self.register_uf_prim(
                    "vec-append",
                    vec![sort_ty_id, sort_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_append(uf: &mut Unification, #a_id: #sort_ty, #b_id: #sort_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_a
                            #canon_b
                            let mut val = uf.containers.#arena_field.get(#a_id).to_vec();
                            val.extend_from_slice(uf.containers.#arena_field.get(#b_id));
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_remove = quote::format_ident!("oatlog_vec_remove_{snake_name}");
                self.register_uf_prim(
                    "vec-remove",
                    vec![sort_ty_id, i64_ty, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_remove(uf: &mut Unification, #v_id: #sort_ty, idx: i64) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_v
                            let Ok(i) = usize::try_from(idx) else { return None.into_iter(); };
                            let mut val = uf.containers.#arena_field.get(#v_id).to_vec();
                            if i >= val.len() { return None.into_iter(); }
                            val.remove(i);
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_contains = quote::format_ident!("oatlog_vec_contains_{snake_name}");
                self.register_uf_prim(
                    "vec-contains",
                    vec![sort_ty_id, elem_ty_id],
                    false,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_contains(uf: &mut Unification, #v_id: #sort_ty, #x_id: #elem_ty) -> std::option::IntoIter<()> {
                            #canon_v
                            #canon_x
                            let found = uf.containers.#arena_field.get(#v_id).iter().any(|&#e_id| {
                                #canon_e
                                #e_id == #x_id
                            });
                            found.then_some(()).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_not_contains = quote::format_ident!("oatlog_vec_not_contains_{snake_name}");
                self.register_uf_prim(
                    "vec-not-contains",
                    vec![sort_ty_id, elem_ty_id],
                    false,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_not_contains(uf: &mut Unification, #v_id: #sort_ty, #x_id: #elem_ty) -> std::option::IntoIter<()> {
                            #canon_v
                            #canon_x
                            let found = uf.containers.#arena_field.get(#v_id).iter().any(|&#e_id| {
                                #canon_e
                                #e_id == #x_id
                            });
                            (!found).then_some(()).into_iter()
                        }
                    })
                    .unwrap(),
                )?;
            }
            lir::ContainerKind::Set(elem_ty_id) => {
                let elem_ty = self.rust_type_tokens(elem_ty_id);
                let s_id = quote::format_ident!("s");
                let a_id = quote::format_ident!("a");
                let b_id = quote::format_ident!("b");
                let x_id = quote::format_ident!("x");
                let e_id = quote::format_ident!("e");
                let canon_s = canon_self(&s_id);
                let canon_a = canon_self(&a_id);
                let canon_b = canon_self(&b_id);
                let canon_x = self.canon_var_tokens(elem_ty_id, &x_id);
                let canon_e = self.canon_var_tokens(elem_ty_id, &e_id);

                let fn_empty = quote::format_ident!("oatlog_set_empty_{snake_name}");
                self.register_uf_prim(
                    "set-empty",
                    vec![sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_empty(uf: &mut Unification) -> std::option::IntoIter<(#sort_ty,)> {
                            let val = std::collections::BTreeSet::new();
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_singleton = quote::format_ident!("oatlog_set_singleton_{snake_name}");
                self.register_uf_prim(
                    "set-singleton",
                    vec![elem_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_singleton(uf: &mut Unification, #x_id: #elem_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_x
                            let mut val = std::collections::BTreeSet::new();
                            val.insert(#x_id);
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_insert = quote::format_ident!("oatlog_set_insert_{snake_name}");
                self.register_uf_prim(
                    "set-insert",
                    vec![sort_ty_id, elem_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_insert(uf: &mut Unification, #s_id: #sort_ty, #x_id: #elem_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_s
                            #canon_x
                            let mut val = uf.containers.#arena_field.get(#s_id).clone();
                            val.insert(#x_id);
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_remove = quote::format_ident!("oatlog_set_remove_{snake_name}");
                self.register_uf_prim(
                    "set-remove",
                    vec![sort_ty_id, elem_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_remove(uf: &mut Unification, #s_id: #sort_ty, #x_id: #elem_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_s
                            #canon_x
                            let mut val = std::collections::BTreeSet::new();
                            for &#e_id in uf.containers.#arena_field.get(#s_id) {
                                #canon_e
                                if #e_id != #x_id {
                                    val.insert(#e_id);
                                }
                            }
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_union = quote::format_ident!("oatlog_set_union_{snake_name}");
                self.register_uf_prim(
                    "set-union",
                    vec![sort_ty_id, sort_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_union(uf: &mut Unification, #a_id: #sort_ty, #b_id: #sort_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_a
                            #canon_b
                            let mut val = uf.containers.#arena_field.get(#a_id).clone();
                            val.extend(uf.containers.#arena_field.get(#b_id).iter().copied());
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_intersect = quote::format_ident!("oatlog_set_intersect_{snake_name}");
                self.register_uf_prim(
                    "set-intersect",
                    vec![sort_ty_id, sort_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_intersect(uf: &mut Unification, #a_id: #sort_ty, #b_id: #sort_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_a
                            #canon_b
                            let sa = uf.containers.#arena_field.get(#a_id);
                            let sb = uf.containers.#arena_field.get(#b_id);
                            let val: std::collections::BTreeSet<#elem_ty> = sa.intersection(sb).copied().collect();
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_diff = quote::format_ident!("oatlog_set_diff_{snake_name}");
                self.register_uf_prim(
                    "set-diff",
                    vec![sort_ty_id, sort_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_diff(uf: &mut Unification, #a_id: #sort_ty, #b_id: #sort_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_a
                            #canon_b
                            let sa = uf.containers.#arena_field.get(#a_id);
                            let sb = uf.containers.#arena_field.get(#b_id);
                            let val: std::collections::BTreeSet<#elem_ty> = sa.difference(sb).copied().collect();
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_contains = quote::format_ident!("oatlog_set_contains_{snake_name}");
                self.register_uf_prim(
                    "set-contains",
                    vec![sort_ty_id, elem_ty_id],
                    false,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_contains(uf: &mut Unification, #s_id: #sort_ty, #x_id: #elem_ty) -> std::option::IntoIter<()> {
                            #canon_s
                            #canon_x
                            let found = uf.containers.#arena_field.get(#s_id).iter().any(|&#e_id| {
                                #canon_e
                                #e_id == #x_id
                            });
                            found.then_some(()).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_not_contains = quote::format_ident!("oatlog_set_not_contains_{snake_name}");
                self.register_uf_prim(
                    "set-not-contains",
                    vec![sort_ty_id, elem_ty_id],
                    false,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_not_contains(uf: &mut Unification, #s_id: #sort_ty, #x_id: #elem_ty) -> std::option::IntoIter<()> {
                            #canon_s
                            #canon_x
                            let found = uf.containers.#arena_field.get(#s_id).iter().any(|&#e_id| {
                                #canon_e
                                #e_id == #x_id
                            });
                            (!found).then_some(()).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_len = quote::format_ident!("oatlog_set_length_{snake_name}");
                self.register_uf_prim(
                    "set-length",
                    vec![sort_ty_id, i64_ty],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut, clippy::unwrap_used)]
                        fn #fn_len(uf: &mut Unification, #s_id: #sort_ty) -> std::option::IntoIter<(i64,)> {
                            #canon_s
                            Some((i64::try_from(uf.containers.#arena_field.get(#s_id).len()).unwrap(),)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;
            }
            lir::ContainerKind::Map(key_ty_id, val_ty_id) => {
                let key_ty = self.rust_type_tokens(key_ty_id);
                let val_ty = self.rust_type_tokens(val_ty_id);
                let m_id = quote::format_ident!("m");
                let k_id = quote::format_ident!("k");
                let v_id = quote::format_ident!("v");
                let ek_id = quote::format_ident!("ek");
                let canon_m = canon_self(&m_id);
                let canon_k = self.canon_var_tokens(key_ty_id, &k_id);
                let canon_v = self.canon_var_tokens(val_ty_id, &v_id);
                let canon_ek = self.canon_var_tokens(key_ty_id, &ek_id);

                let fn_empty = quote::format_ident!("oatlog_map_empty_{snake_name}");
                self.register_uf_prim(
                    "map-empty",
                    vec![sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_empty(uf: &mut Unification) -> std::option::IntoIter<(#sort_ty,)> {
                            let val = std::collections::BTreeMap::new();
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_insert = quote::format_ident!("oatlog_map_insert_{snake_name}");
                self.register_uf_prim(
                    "map-insert",
                    vec![sort_ty_id, key_ty_id, val_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_insert(uf: &mut Unification, #m_id: #sort_ty, #k_id: #key_ty, #v_id: #val_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_m
                            #canon_k
                            #canon_v
                            let mut val = uf.containers.#arena_field.get(#m_id).clone();
                            val.insert(#k_id, #v_id);
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_remove = quote::format_ident!("oatlog_map_remove_{snake_name}");
                self.register_uf_prim(
                    "map-remove",
                    vec![sort_ty_id, key_ty_id, sort_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_remove(uf: &mut Unification, #m_id: #sort_ty, #k_id: #key_ty) -> std::option::IntoIter<(#sort_ty,)> {
                            #canon_m
                            #canon_k
                            let mut val = std::collections::BTreeMap::new();
                            for (&#ek_id, &ev) in uf.containers.#arena_field.get(#m_id) {
                                #canon_ek
                                if #ek_id != #k_id {
                                    val.insert(#ek_id, ev);
                                }
                            }
                            Some((#intern_val,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_get = quote::format_ident!("oatlog_map_get_{snake_name}");
                self.register_uf_prim(
                    "map-get",
                    vec![sort_ty_id, key_ty_id, val_ty_id],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_get(uf: &mut Unification, #m_id: #sort_ty, #k_id: #key_ty) -> std::option::IntoIter<(#val_ty,)> {
                            #canon_m
                            #canon_k
                            let found = uf.containers.#arena_field.get(#m_id).iter().find_map(|(&#ek_id, &ev)| {
                                #canon_ek
                                (#ek_id == #k_id).then_some(ev)
                            });
                            let Some(#v_id) = found else { return None.into_iter(); };
                            #canon_v
                            Some((#v_id,)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_contains = quote::format_ident!("oatlog_map_contains_{snake_name}");
                self.register_uf_prim(
                    "map-contains",
                    vec![sort_ty_id, key_ty_id],
                    false,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_contains(uf: &mut Unification, #m_id: #sort_ty, #k_id: #key_ty) -> std::option::IntoIter<()> {
                            #canon_m
                            #canon_k
                            let found = uf.containers.#arena_field.get(#m_id).keys().any(|&#ek_id| {
                                #canon_ek
                                #ek_id == #k_id
                            });
                            found.then_some(()).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_not_contains = quote::format_ident!("oatlog_map_not_contains_{snake_name}");
                self.register_uf_prim(
                    "map-not-contains",
                    vec![sort_ty_id, key_ty_id],
                    false,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut)]
                        fn #fn_not_contains(uf: &mut Unification, #m_id: #sort_ty, #k_id: #key_ty) -> std::option::IntoIter<()> {
                            #canon_m
                            #canon_k
                            let found = uf.containers.#arena_field.get(#m_id).keys().any(|&#ek_id| {
                                #canon_ek
                                #ek_id == #k_id
                            });
                            (!found).then_some(()).into_iter()
                        }
                    })
                    .unwrap(),
                )?;

                let fn_len = quote::format_ident!("oatlog_map_length_{snake_name}");
                self.register_uf_prim(
                    "map-length",
                    vec![sort_ty_id, i64_ty],
                    true,
                    syn::parse2(quote::quote! {
                        #[allow(unused_variables, clippy::needless_pass_by_ref_mut, clippy::unwrap_used)]
                        fn #fn_len(uf: &mut Unification, #m_id: #sort_ty) -> std::option::IntoIter<(i64,)> {
                            #canon_m
                            Some((i64::try_from(uf.containers.#arena_field.get(#m_id).len()).unwrap(),)).into_iter()
                        }
                    })
                    .unwrap(),
                )?;
            }
        }

        Ok(sort_ty_id)
    }

    /// Add new global variable, anonymous if missing name.
    /// Hashcons based on compute method.
    /// Error if name collision.
    fn add_global_binding(&mut self, name: Str, global_id: GlobalId) -> MResult<()> {
        // Duplicate global variable names forbidden
        if let Entry::Occupied(entry) = self.global_variable_names.entry(name) {
            let existing_span = entry.key().span;
            return Err(already_defined(
                name.x,
                existing_span,
                name.span,
                "global variable",
            ));
        }
        // Override dummy name with real name
        // TODO erik: look at this.
        self.hir_relations[self.global_variables[global_id].relation_id].name = *name;

        self.global_variable_names.insert(name, global_id);

        Ok(())
    }
    fn add_global(&mut self, ty: TypeId, compute: ComputeMethod) -> GlobalId {
        let new_id = GlobalId(self.compute_to_global.len());
        *self
            .compute_to_global
            .entry(compute.clone())
            .or_insert_with(|| {
                // Create relation and variable info for global variable
                self.global_variables.push_expected(
                    new_id,
                    GlobalVariableInfo {
                        ty,
                        relation_id: {
                            let name = &*new_id.to_string().leak();
                            self.hir_relations
                                .push(hir::Relation::global(name, new_id, ty))
                        },
                    },
                );
                self.initial.push(lir::Initial::ComputeGlobal {
                    global_id: new_id,
                    compute: match compute {
                        ComputeMethod::Literal(Literal::I64(x)) => lir::GlobalCompute::new_i64(x),
                        ComputeMethod::Literal(Literal::String(x)) => {
                            lir::GlobalCompute::new_string((*x).to_owned(), &mut self.interner)
                        }
                        ComputeMethod::Literal(Literal::F64(x)) => lir::GlobalCompute::new_f64(x),
                        ComputeMethod::Literal(Literal::Bool(x)) => lir::GlobalCompute::new_bool(x),
                        ComputeMethod::Function { function, args } => {
                            lir::GlobalCompute::new_call(function, &args)
                        }
                        ComputeMethod::Literal(Literal::Unit) => {
                            panic!("only literal ints and strings are implemented for globals")
                        }
                    },
                });

                new_id
            })
    }

    fn add_function(&mut self, kind: FunctionKind) -> MResult<()> {
        match kind {
            FunctionKind::Egg { name, inputs, kind } => {
                let output = match &kind {
                    EggFunctionKind::Constructor { output, .. } => Some(*output),
                    EggFunctionKind::Function { output, merge: _ } => Some(*output),
                    EggFunctionKind::Relation => None,
                };

                let output_column = ColumnId(inputs.len());
                let columns: TVec<ColumnId, TypeId> =
                    inputs.iter().copied().chain(output).collect();
                let num_columns = columns.len();

                let (extract_cost, commutative, bound_slots) = match &kind {
                    EggFunctionKind::Constructor {
                        output,
                        cost,
                        commutative,
                        bound_slots,
                    } => {
                        if *commutative && (inputs.len() != 2 || inputs[0] != inputs[1]) {
                            return err_!(
                                name.span,
                                ":commutative requires a constructor with exactly 2 inputs of the same sort"
                            );
                        }
                        if !bound_slots.is_empty() && !self.types[*output].slotted {
                            return err_!(
                                name.span,
                                "(bind Slot) is only supported on :slotted datatypes"
                            );
                        }
                        let bound_set: std::collections::BTreeSet<ColumnId> =
                            bound_slots.iter().copied().map(ColumnId).collect();
                        (*cost, *commutative, bound_set)
                    }
                    EggFunctionKind::Function { .. } | EggFunctionKind::Relation => {
                        (None, false, std::collections::BTreeSet::new())
                    }
                };
                let mut insert_only = false;
                let relation_id = self.hir_relations.push(hir::Relation::table(
                    *name,
                    columns,
                    match kind {
                        EggFunctionKind::Constructor { output, .. } => {
                            assert!(self.types[output].can_unify());
                            tvec![hir::ImplicitRule::new_unify(output_column, num_columns)]
                        }
                        EggFunctionKind::Function {
                            output,
                            merge: None,
                        } => {
                            insert_only = true;
                            if self.types[output].can_unify() {
                                // eqsort type => unification
                                // hir::ImplicitRule::new_unify(inputs.len())
                                // panic!("should we allow lattice on an eqsort?")
                                tvec![hir::ImplicitRule::new_panic(output_column, num_columns)]
                            } else {
                                // unify primitive => panic if disagree
                                tvec![hir::ImplicitRule::new_panic(output_column, num_columns)]
                            }
                        }
                        EggFunctionKind::Function {
                            output,
                            merge: Some(expr),
                        } => {
                            insert_only = true;
                            register_span!(expr.span);
                            match &*expr {
                                Expr::Literal(..) | Expr::BestCall(..) => {
                                    return err!("invalid lattice");
                                }
                                Expr::Var(..) => return err!("invalid lattice"),
                                Expr::Call(name, args) => {
                                    let [a, b] = args.as_slice() else {
                                        return err!(
                                            "lattice computations must only take 2 arguments"
                                        );
                                    };

                                    let mut has_old = false;
                                    let mut has_new = false;
                                    match **a {
                                        Expr::Literal(..) | Expr::Call(..) | Expr::BestCall(..) => {
                                            return err!("invalid lattice argument");
                                        }
                                        Expr::Var(name) => match *name {
                                            "old" => has_old = true,
                                            "new" => has_new = true,
                                            _ => {
                                                return err!(
                                                    "invalid lattice function argument: {name:?}"
                                                );
                                            }
                                        },
                                    }
                                    match **b {
                                        Expr::Literal(..) | Expr::Call(..) | Expr::BestCall(..) => {
                                            return err!("invalid lattice argument");
                                        }
                                        Expr::Var(name) => match *name {
                                            "old" => has_old = true,
                                            "new" => has_new = true,
                                            _ => {
                                                return err!(
                                                    "invalid lattice function argument: {name:?}"
                                                );
                                            }
                                        },
                                    }

                                    if !(has_old && has_new) {
                                        return err!("lattice function must merge old and new");
                                    }

                                    let ids = self.function_possible_ids[name]
                                        .iter()
                                        .copied()
                                        .filter(|x| {
                                            self.lang_relations[x].check_compatible(
                                                &[Some(output), Some(output)],
                                                Some(output),
                                            )
                                        })
                                        .collect::<Vec<_>>();

                                    let id = match ids.as_slice() {
                                        [] => return err!("no matching function for lattice"),
                                        [id] => *id,
                                        [..] => return err!("ambigious call for lattice"),
                                    };

                                    let hir::RelationTy::Primitive { .. } =
                                        &self.hir_relations[id].kind
                                    else {
                                        return err!(
                                            "lattice function is not a primitive function"
                                        );
                                    };

                                    tvec![hir::ImplicitRule::new_lattice(
                                        output_column,
                                        num_columns,
                                        id
                                    )]
                                }
                            }
                        }
                        EggFunctionKind::Relation => tvec![],
                    },
                    extract_cost,
                    commutative,
                    bound_slots,
                ));

                self.lang_relations.insert(
                    relation_id,
                    LangFunction::new(name, &inputs, output, insert_only),
                );

                self.function_possible_ids
                    .entry(name)
                    .or_default()
                    .push(relation_id);
            }
            FunctionKind::Primitive(primitive::PrimFunc {
                name,
                columns,
                indexes,
            }) => {
                // In order to be egglog callable, we need:
                // * index is in increasing columns: 0, 1, 2
                // * input columns are first
                // * ImplicitRule(0) is callable.
                //

                // TODO: FIRST index
                let primitive::PrimIndex {
                    out,
                    index_to_main,
                    fd,
                    syn,
                    ident,
                    takes_uf,
                    ctx_kind,
                    return_kind,
                } = indexes[ImplicitRuleId(0)].clone();

                assert!(
                    index_to_main
                        .iter()
                        .copied()
                        .zip((0..).map(ColumnId))
                        .all(|(a, b)| a == b)
                );
                match out.len() {
                    0 => {
                        let inputs = &columns.inner();

                        let lang_function = LangFunction::new(name, inputs, None, false);
                        let ident = ident.leak();

                        let relation_id = self.hir_relations.push(hir::Relation::primitive(
                            columns,
                            *name,
                            None,
                            syn,
                            ident,
                            takes_uf,
                            ctx_kind,
                            return_kind,
                        ));

                        self.lang_relations.insert(relation_id, lang_function);

                        self.function_possible_ids
                            .entry(name)
                            .or_default()
                            .push(relation_id);
                    }
                    1 => {
                        let out_col = out.into_iter().next().unwrap();
                        assert_eq!(*index_to_main.inner().last().unwrap(), out_col);
                        assert!(fd);

                        let inputs = &columns.inner()[0..columns.len() - 1];
                        let output = *columns.inner().last().unwrap();

                        let lang_function = LangFunction::new(name, inputs, Some(output), false);
                        let ident = ident.leak();

                        let relation_id = self.hir_relations.push(hir::Relation::primitive(
                            columns,
                            *name,
                            Some(out_col),
                            syn,
                            ident,
                            takes_uf,
                            ctx_kind,
                            return_kind,
                        ));

                        self.lang_relations.insert(relation_id, lang_function);

                        self.function_possible_ids
                            .entry(name)
                            .or_default()
                            .push(relation_id);
                    }
                    _ => panic!(),
                }
            }
        }
        Ok(())
    }

    fn add_analysis(
        &mut self,
        name: Str,
        sort: Str,
        output: Str,
        merge: Option<Spanned<Expr>>,
        on_insert: Vec<(Str, Str)>,
    ) -> MResult<()> {
        let sort_ty = self.type_ids.lookup(sort)?;
        if !self.types[sort_ty].can_unify() {
            return err_!(sort.span, "analysis sort `{sort}` must be a symbolic sort");
        }
        let val_ty = self.type_ids.lookup(output)?;
        self.add_function(FunctionKind::Egg {
            name,
            inputs: vec![sort_ty],
            kind: EggFunctionKind::Function {
                output: val_ty,
                merge,
            },
        })?;
        let analysis_rel = *self
            .function_possible_ids
            .get(&name)
            .and_then(|ids| ids.last())
            .expect("analysis function just inserted");

        let mut hooks = Vec::with_capacity(on_insert.len());
        let mut seen_ctors = std::collections::BTreeSet::new();
        for (ctor_name, make_name) in on_insert {
            let ctor_candidates = self
                .function_possible_ids
                .lookup(ctor_name, "constructor")?;
            let matching_ctors: Vec<RelationId> = ctor_candidates
                .iter()
                .copied()
                .filter(|&id| {
                    let rel = &self.hir_relations[id];
                    if !matches!(rel.kind, hir::RelationTy::Table) {
                        return false;
                    }
                    if rel.implicit_rules.len() != 1 {
                        return false;
                    }
                    let im = &rel.implicit_rules[ImplicitRuleId(0)];
                    if im.out.len() != 1 {
                        return false;
                    }
                    let (&out_col, _) = im.out.iter().next().unwrap();
                    rel.columns[out_col] == sort_ty
                })
                .collect();
            let ctor_rel = match matching_ctors.as_slice() {
                [id] => *id,
                [] => {
                    return err_!(
                        ctor_name.span,
                        "constructor `{ctor_name}` outputting `{sort}` not found"
                    );
                }
                _ => {
                    return err_!(
                        ctor_name.span,
                        "ambiguous constructor `{ctor_name}` outputting `{sort}`"
                    );
                }
            };
            if ctor_rel == analysis_rel {
                return err_!(ctor_name.span, "analysis cannot hook itself");
            }
            if !seen_ctors.insert(ctor_rel) {
                return err_!(
                    ctor_name.span,
                    "duplicate `:on-insert` hook for constructor `{ctor_name}`"
                );
            }

            let key_cols =
                self.hir_relations[ctor_rel].implicit_rules[ImplicitRuleId(0)].key_columns();
            let mut meta_only_inputs: Vec<Option<TypeId>> = Vec::new();
            let mut with_ids_inputs: Vec<Option<TypeId>> = Vec::new();
            let mut has_sort_key = false;
            for col in key_cols {
                let col_ty = self.hir_relations[ctor_rel].columns[col];
                if col_ty == sort_ty {
                    has_sort_key = true;
                    meta_only_inputs.push(Some(val_ty));
                    with_ids_inputs.push(Some(sort_ty));
                    with_ids_inputs.push(Some(val_ty));
                } else {
                    meta_only_inputs.push(Some(col_ty));
                    with_ids_inputs.push(Some(col_ty));
                }
            }

            let make_candidates = self.function_possible_ids.lookup(make_name, "function")?;
            let mut matches: Vec<(RelationId, bool)> = Vec::new();
            for &id in &make_candidates {
                let rel = &self.hir_relations[id];
                let hir::RelationTy::Primitive { return_kind, .. } = rel.kind else {
                    continue;
                };
                if matches!(return_kind, primitive::PrimReturnKind::BoolPred) {
                    continue;
                }
                let lang = &self.lang_relations[&id];
                if lang.check_compatible(&meta_only_inputs, Some(val_ty)) {
                    matches.push((id, false));
                } else if has_sort_key && lang.check_compatible(&with_ids_inputs, Some(val_ty)) {
                    matches.push((id, true));
                }
            }
            let (make_rel, pass_child_ids) = match matches.as_slice() {
                [m] => *m,
                [] => {
                    return err_!(
                        make_name.span,
                        "primitive `{make_name}` does not match signature required by `:on-insert` for `{ctor_name}`"
                    );
                }
                _ => {
                    return err_!(
                        make_name.span,
                        "ambiguous primitive `{make_name}` for `:on-insert` of `{ctor_name}`"
                    );
                }
            };
            hooks.push(lir::AnalysisHook {
                ctor_rel,
                make_rel,
                pass_child_ids,
            });
        }

        self.analyses.push(lir::AnalysisSpec {
            analysis_rel,
            sort: sort_ty,
            val_ty,
            hooks,
        });
        Ok(())
    }

    fn add_confluent(
        &mut self,
        sort: Str,
        analysis_name: Str,
        on_insert: Vec<(Str, Str, Option<Str>)>,
    ) -> MResult<()> {
        let sort_ty = self.type_ids.lookup(sort)?;
        if !self.types[sort_ty].can_unify() {
            return err_!(sort.span, "confluent sort `{sort}` must be a symbolic sort");
        }
        let analysis_candidates = self
            .function_possible_ids
            .lookup(analysis_name, "analysis")?;
        let Some(analysis_spec) = self
            .analyses
            .iter()
            .find(|a| a.sort == sort_ty && analysis_candidates.contains(&a.analysis_rel))
            .cloned()
        else {
            return err_!(
                analysis_name.span,
                "analysis `{analysis_name}` for sort `{sort}` not found"
            );
        };
        let analysis_rel = analysis_spec.analysis_rel;
        let val_ty = analysis_spec.val_ty;

        let find_ctor = |ctor_name: Str| -> MResult<RelationId> {
            let candidates = self
                .function_possible_ids
                .lookup(ctor_name, "constructor")?;
            let matching: Vec<RelationId> = candidates
                .iter()
                .copied()
                .filter(|&id| {
                    let rel = &self.hir_relations[id];
                    if !matches!(rel.kind, hir::RelationTy::Table) || rel.implicit_rules.len() != 1
                    {
                        return false;
                    }
                    let im = &rel.implicit_rules[ImplicitRuleId(0)];
                    if im.out.len() != 1 {
                        return false;
                    }
                    let (&out_col, _) = im.out.iter().next().unwrap();
                    rel.columns[out_col] == sort_ty
                })
                .collect();
            match matching.as_slice() {
                [id] => Ok(*id),
                [] => err_!(
                    ctor_name.span,
                    "constructor `{ctor_name}` outputting `{sort}` not found"
                ),
                _ => err_!(
                    ctor_name.span,
                    "ambiguous constructor `{ctor_name}` outputting `{sort}`"
                ),
            }
        };

        let mut hooks = Vec::with_capacity(on_insert.len());
        for (ctor_name, fn_name, target_name) in on_insert {
            let ctor_rel = find_ctor(ctor_name)?;
            let (target, expected_ret) = match target_name {
                None => (lir::ConfluentTarget::Id, sort_ty),
                Some(t_name) => {
                    let target_rel = find_ctor(t_name)?;
                    let t_keys = self.hir_relations[target_rel].implicit_rules[ImplicitRuleId(0)]
                        .key_columns();
                    if t_keys.len() != 1 {
                        return err_!(
                            t_name.span,
                            "confluent target constructor `{t_name}` must take exactly 1 argument"
                        );
                    }
                    let key_col = *t_keys.iter().next().unwrap();
                    let arg_ty = self.hir_relations[target_rel].columns[key_col];
                    (lir::ConfluentTarget::Ctor(target_rel), arg_ty)
                }
            };

            let key_cols =
                self.hir_relations[ctor_rel].implicit_rules[ImplicitRuleId(0)].key_columns();
            let mut meta_only: Vec<Option<TypeId>> = Vec::new();
            let mut with_ids: Vec<Option<TypeId>> = Vec::new();
            let mut has_sort_key = false;
            for col in key_cols {
                let col_ty = self.hir_relations[ctor_rel].columns[col];
                if col_ty == sort_ty {
                    has_sort_key = true;
                    meta_only.push(Some(val_ty));
                    with_ids.push(Some(sort_ty));
                    with_ids.push(Some(val_ty));
                } else {
                    meta_only.push(Some(col_ty));
                    with_ids.push(Some(col_ty));
                }
            }
            let mut meta_only_out = meta_only.clone();
            meta_only_out.push(Some(val_ty));
            let mut with_ids_out = with_ids.clone();
            with_ids_out.push(Some(val_ty));

            let fn_candidates = self.function_possible_ids.lookup(fn_name, "function")?;
            let mut matches: Vec<(RelationId, bool, bool)> = Vec::new();
            for &id in &fn_candidates {
                let rel = &self.hir_relations[id];
                let hir::RelationTy::Primitive { return_kind, .. } = rel.kind else {
                    continue;
                };
                if matches!(return_kind, primitive::PrimReturnKind::BoolPred) {
                    continue;
                }
                let lang = &self.lang_relations[&id];
                if lang.check_compatible(&meta_only, Some(expected_ret)) {
                    matches.push((id, false, false));
                } else if lang.check_compatible(&meta_only_out, Some(expected_ret)) {
                    matches.push((id, false, true));
                } else if has_sort_key && lang.check_compatible(&with_ids, Some(expected_ret)) {
                    matches.push((id, true, false));
                } else if has_sort_key && lang.check_compatible(&with_ids_out, Some(expected_ret)) {
                    matches.push((id, true, true));
                }
            }
            let (fn_rel, pass_child_ids, pass_out_meta) = match matches.as_slice() {
                [m] => *m,
                [] => {
                    return err_!(
                        fn_name.span,
                        "primitive `{fn_name}` does not match signature required by confluent `:on-insert` for `{ctor_name}`"
                    );
                }
                _ => {
                    return err_!(
                        fn_name.span,
                        "ambiguous primitive `{fn_name}` for confluent `:on-insert` of `{ctor_name}`"
                    );
                }
            };
            hooks.push(lir::ConfluentHook {
                ctor_rel,
                fn_rel,
                target,
                pass_child_ids,
                pass_out_meta,
            });
        }

        self.confluents.push(lir::ConfluentSpec {
            sort: sort_ty,
            analysis_rel,
            hooks,
        });
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn add_aggregate(
        &mut self,
        name: Str,
        keys: Vec<(Str, Str)>,
        out_items: Vec<(Str, Str)>,
        out_sort: Option<Str>,
        from_rel_name: Str,
        from_vars: Vec<Str>,
        op: egglog_ast::AggregateOp,
    ) -> MResult<()> {
        let mut key_tys = Vec::with_capacity(keys.len());
        for &(_, ksort) in &keys {
            key_tys.push(self.type_ids.lookup(ksort)?);
        }
        let out_ty_opt = match out_sort {
            Some(s) => Some((s, self.type_ids.lookup(s)?)),
            None => None,
        };
        let mut out_item_tys = Vec::with_capacity(out_items.len());
        for &(ivar, isort) in &out_items {
            out_item_tys.push((ivar, self.type_ids.lookup(isort)?));
        }

        let src_candidates = self
            .function_possible_ids
            .lookup(from_rel_name, "relation")?;
        let matching_srcs: Vec<RelationId> = src_candidates
            .iter()
            .copied()
            .filter(|&id| {
                matches!(self.hir_relations[id].kind, hir::RelationTy::Table)
                    && self.hir_relations[id].columns.len() == from_vars.len()
            })
            .collect();
        let source_rel = match matching_srcs.as_slice() {
            [id] => *id,
            [] => {
                let arity = from_vars.len();
                return err_!(
                    from_rel_name.span,
                    "table relation `{from_rel_name}` with {arity} columns not found for aggregate `{name}`"
                );
            }
            _ => {
                return err_!(
                    from_rel_name.span,
                    "ambiguous source relation `{from_rel_name}` for aggregate `{name}`"
                );
            }
        };

        let find_col = |var: Str, expected_ty: Option<TypeId>| -> MResult<ColumnId> {
            let matches: Vec<ColumnId> = from_vars
                .iter()
                .enumerate()
                .filter_map(|(i, v)| (**v == *var).then_some(ColumnId(i)))
                .collect();
            let col = match matches.as_slice() {
                [c] => *c,
                [] => {
                    return err_!(
                        var.span,
                        "variable `{var}` not bound in `:from ({from_rel_name} ...)`"
                    );
                }
                _ => {
                    return err_!(
                        var.span,
                        "variable `{var}` appears multiple times in `:from ({from_rel_name} ...)`"
                    );
                }
            };
            if let Some(exp) = expected_ty {
                let actual = self.hir_relations[source_rel].columns[col];
                if actual != exp {
                    let actual_name = self.types[actual].name;
                    let exp_name = self.types[exp].name;
                    return err_!(
                        var.span,
                        "aggregate column `{var}` has sort `{actual_name}`, expected `{exp_name}`"
                    );
                }
            }
            Ok(col)
        };

        let mut key_cols = Vec::with_capacity(keys.len());
        for (&(kvar, _), &kty) in keys.iter().zip(&key_tys) {
            key_cols.push(find_col(kvar, Some(kty))?);
        }

        let lir_op = match op {
            egglog_ast::AggregateOp::Count => {
                let (out_sort, out_ty) = out_ty_opt.expect("scalar aggregate requires out_sort");
                if *self.types[out_ty].name != "i64" {
                    return err_!(
                        out_sort.span,
                        "`:count` aggregate output sort must be `i64`"
                    );
                }
                lir::AggregateOp::Count
            }
            egglog_ast::AggregateOp::Sum(v) => {
                let (out_sort, out_ty) = out_ty_opt.expect("scalar aggregate requires out_sort");
                let col = find_col(v, Some(out_ty))?;
                let ty_name = *self.types[out_ty].name;
                if ty_name != "i64" && ty_name != "f64" {
                    return err_!(
                        out_sort.span,
                        "`:sum` aggregate output sort must be `i64` or `f64`, got `{ty_name}`"
                    );
                }
                lir::AggregateOp::Sum(col)
            }
            egglog_ast::AggregateOp::Min(v) => {
                let (_, out_ty) = out_ty_opt.expect("scalar aggregate requires out_sort");
                let col = find_col(v, Some(out_ty))?;
                lir::AggregateOp::Min(col)
            }
            egglog_ast::AggregateOp::Max(v) => {
                let (_, out_ty) = out_ty_opt.expect("scalar aggregate requires out_sort");
                let col = find_col(v, Some(out_ty))?;
                lir::AggregateOp::Max(col)
            }
            egglog_ast::AggregateOp::TopK {
                k,
                by,
                min_score,
                ascending,
            } => {
                let mut item_cols = Vec::with_capacity(out_item_tys.len());
                for &(ivar, ity) in &out_item_tys {
                    item_cols.push(find_col(ivar, Some(ity))?);
                }
                let mut score_cols = Vec::with_capacity(by.len());
                for &bvar in &by {
                    score_cols.push(find_col(bvar, None)?);
                }
                if min_score.is_some() {
                    let first_score = score_cols[0];
                    let score_ty_name =
                        *self.types[self.hir_relations[source_rel].columns[first_score]].name;
                    if score_ty_name != "i64" {
                        let first_by = by[0];
                        return err_!(
                            first_by.span,
                            "`:min-score` requires primary `:by` column `{first_by}` to have sort `i64`, got `{score_ty_name}`"
                        );
                    }
                }
                let Ok(k_usize) = usize::try_from(k) else {
                    return err_!(name.span, "`:top-k`/`:bottom-k` count out of usize range");
                };
                lir::AggregateOp::TopK {
                    item_cols,
                    score_cols,
                    k: k_usize,
                    min_score,
                    ascending,
                }
            }
        };

        let target_rel = match &lir_op {
            lir::AggregateOp::TopK { .. } => {
                let mut rel_inputs = key_tys;
                for &(_, ity) in &out_item_tys {
                    rel_inputs.push(ity);
                }
                self.add_function(FunctionKind::Egg {
                    name,
                    inputs: rel_inputs,
                    kind: EggFunctionKind::Relation,
                })?;
                *self.function_possible_ids[&name].last().unwrap()
            }
            _ => {
                let (_, out_ty) = out_ty_opt.expect("scalar aggregate requires out_sort");
                self.add_function(FunctionKind::Egg {
                    name,
                    inputs: key_tys,
                    kind: EggFunctionKind::Function {
                        output: out_ty,
                        merge: None,
                    },
                })?;
                *self.function_possible_ids[&name].last().unwrap()
            }
        };

        self.aggregates.push(lir::AggregateSpec {
            target_rel,
            source_rel,
            key_cols,
            op: lir_op,
        });
        Ok(())
    }

    fn add_best_enode(
        &mut self,
        sort_name: Str,
        analysis_name: Option<Str>,
        cost_fn: Option<Str>,
    ) -> MResult<()> {
        let sort = self.type_ids.lookup(sort_name)?;
        if self.types[sort].primitive.is_some() {
            return err_!(
                sort_name.span,
                "`(best-enode ...)` requires a symbolic or :slotted sort"
            );
        }
        if self.best_enodes.iter().any(|b| b.sort == sort) {
            return err_!(
                sort_name.span,
                "duplicate `(best-enode ...)` declaration for sort `{sort_name}`"
            );
        }
        let analysis_rel = match analysis_name {
            Some(aname) => {
                let cands = self.function_possible_ids.lookup(aname, "analysis")?;
                let found = cands.iter().copied().find(|&id| {
                    self.analyses
                        .iter()
                        .any(|a| a.analysis_rel == id && a.sort == sort)
                });
                let Some(rel_id) = found else {
                    return err_!(
                        aname.span,
                        "unknown analysis `{aname}` for sort `{sort_name}`"
                    );
                };
                Some(rel_id)
            }
            None => None,
        };
        self.best_enodes.push(lir::BestEnodeSpec {
            sort,
            analysis_rel,
            cost_fn: cost_fn.map(|s| *s),
            best_rels: Vec::new(),
        });
        {
            use heck::ToKebabCase as _;
            let subst_name: &'static str =
                format!("subst-best-{}", self.types[sort].name.to_kebab_case()).leak();
            let subst_rel_id = self
                .hir_relations
                .push(hir::Relation::subst_best(subst_name, sort));
            let subst_str = Spanned::new(subst_name, sort_name.span);
            self.lang_relations.insert(
                subst_rel_id,
                LangFunction {
                    name: subst_str,
                    inputs: [sort, sort, sort].into_iter().collect(),
                    insert_only: false,
                    output: sort,
                },
            );
            self.function_possible_ids
                .entry(subst_str)
                .or_default()
                .push(subst_rel_id);
        }
        Ok(())
    }

    fn add_custom_rule(
        &mut self,
        fn_path: Str,
        ruleset: Option<Str>,
        triggers: Vec<Str>,
    ) -> MResult<()> {
        if let Some(rs) = ruleset {
            self.rulesets.lookup(rs, "ruleset")?;
        }
        let mut trig_ids = Vec::with_capacity(triggers.len());
        for tname in triggers {
            let cands = self
                .function_possible_ids
                .lookup(tname, "trigger relation")?;
            let found = cands
                .iter()
                .copied()
                .find(|&id| matches!(self.hir_relations[id].kind, hir::RelationTy::Table));
            let Some(rel_id) = found else {
                return err_!(
                    tname.span,
                    "custom-rule trigger `{tname}` must be a declared table relation"
                );
            };
            trig_ids.push(rel_id);
        }
        self.custom_rules.push(hir::CustomRule {
            fn_path: *fn_path,
            ruleset: ruleset.map(|s| *s),
            triggers: trig_ids,
        });
        Ok(())
    }

    fn ensure_best_rel(
        &mut self,
        ctor_rel: RelationId,
        span: Option<QSpan>,
    ) -> MResult<RelationId> {
        let rel = &self.hir_relations[ctor_rel];
        let ctor_name = rel.name;
        if !matches!(rel.kind, hir::RelationTy::Table)
            || rel.implicit_rules.len() != 1
            || rel.extract_cost.is_none()
        {
            return err_!(
                span,
                "`:best` is only supported on extractable constructors, not `{ctor_name}`"
            );
        }
        let im = rel.implicit_rules.iter().next().unwrap();
        if im.out.len() != 1 {
            return err_!(
                span,
                "`:best` requires a single-output constructor `{ctor_name}`"
            );
        }
        let out_col = *im.out.keys().next().unwrap();
        let out_sort = rel.columns[out_col];
        let cols: Vec<TypeId> = rel.columns.iter().copied().collect();
        let bound_slots = rel.bound_slots.clone();
        let commutative = rel.commutative;

        let Some(spec_idx) = self.best_enodes.iter().position(|b| b.sort == out_sort) else {
            let sname = self.types[out_sort].name;
            return err_!(
                span,
                "`:best` on `{ctor_name}` requires `(best-enode {sname} ...)` to be declared"
            );
        };
        if let Some(&(_, best_rel)) = self.best_enodes[spec_idx]
            .best_rels
            .iter()
            .find(|&&(c, _)| c == ctor_rel)
        {
            return Ok(best_rel);
        }
        let best_name_str: &'static str = Box::leak(format!("__best_{ctor_name}").into_boxed_str());
        let best_name = Spanned::new(best_name_str, span);
        self.add_function(FunctionKind::Egg {
            name: best_name,
            inputs: cols,
            kind: EggFunctionKind::Relation,
        })?;
        let best_rel = *self.function_possible_ids[&best_name].last().unwrap();
        self.hir_relations[best_rel].bound_slots = bound_slots;
        self.hir_relations[best_rel].commutative = commutative;
        self.best_enodes[spec_idx]
            .best_rels
            .push((ctor_rel, best_rel));
        Ok(best_rel)
    }

    #[allow(unused)]
    fn parse_lattice_expr(
        &mut self,
        old: VariableId,
        new: VariableId,
        expr: &Expr,
        variables: &mut TVec<VariableId, (TypeId, Option<GlobalId>)>,
        ops: &mut Vec<(RelationId, Vec<VariableId>)>,
    ) -> MResult<VariableId> {
        Ok(match expr {
            Expr::Literal(spanned) => {
                let literal = **spanned;
                let ty = self.literal_type(literal);
                let global_id = self.add_global(ty, ComputeMethod::Literal(literal));
                variables.push((ty, Some(global_id)))
            }
            Expr::Var(spanned) => match **spanned {
                "old" => old,
                "new" => new,
                _ => {
                    return err_!(
                        spanned.span,
                        "only variables old or new are allowed in a merge expression, not \"{}\"",
                        (**spanned)
                    );
                }
            },
            Expr::BestCall(name, _) => {
                return err_!(name.span, "`:best` is not allowed in merge expressions");
            }
            Expr::Call(name, args) => {
                let args =
                    args.mapf(|expr| self.parse_lattice_expr(old, new, &expr, variables, ops))?;

                let possible_ids = &self.function_possible_ids.lookup(*name, "function")?;
                let args_ty: Vec<_> = args.iter().map(|v| variables[*v].0).collect();

                let args_ty_pat: Vec<_> = args_ty.iter().copied().map(Some).collect();

                let args_ty_s = args_ty.iter().map(|ty| *self.types[ty].name).join(" ");

                let possible_ids: Vec<_> = possible_ids
                    .iter()
                    .copied()
                    .filter(|x| self.lang_relations[x].check_compatible(&args_ty_pat, None))
                    .collect();

                match possible_ids.as_slice() {
                    [id] => {
                        let id = *id;
                        let function = &self.lang_relations[&id];
                        let ty = function.output;

                        // TODO: is this optimization sound?
                        // if let Some(all_globals) = args
                        //     .iter()
                        //     .map(|&x| variables[x].1)
                        //     .collect::<Option<Vec<_>>>()
                        // {
                        //     // we can turn it into a global.
                        //     let global_id = self.add_global(
                        //         None,
                        //         ty,
                        //         ComputeMethod::Function {
                        //             function: id,
                        //             args: all_globals,
                        //         },
                        //     )?;
                        //     variables.push((ty, Some(global_id)))
                        // } else
                        {
                            // we need to evaluate the expression (expression depends on old and new)
                            let res_id = variables.push((ty, None));
                            ops.push((id, args));
                            res_id
                        }
                    }
                    [] => {
                        let mut err =
                            bare_!(name.span, "{name} has no variant for fn({args_ty_s}) -> _");
                        for id in possible_ids {
                            self.err_function_defined_here(id, &mut err);
                        }
                        return Err(err);
                    }
                    [..] => {
                        let mut err = bare_!(
                            name.span,
                            "{name} multiple possible variants for fn({args_ty_s}) -> _"
                        );
                        for id in possible_ids {
                            self.err_function_defined_here(id, &mut err);
                        }
                        return Err(err);
                    }
                }
            }
        })
    }

    fn literal_type(&self, x: Literal) -> TypeId {
        let name = match x {
            Literal::I64(_) => BUILTIN_I64,
            Literal::F64(_) => BUILTIN_F64,
            Literal::String(_) => BUILTIN_STRING,
            Literal::Bool(_) => BUILTIN_BOOL,
            Literal::Unit => BUILTIN_UNIT,
        };
        self.type_ids
            .lookup(Str::new(name, None))
            .expect("builtin types defined")
    }
    fn desugar_variadic_expr(expr: &Spanned<Expr>) -> Option<Spanned<Expr>> {
        let Expr::Call(name, args) = &expr.x else {
            return None;
        };
        let span = expr.span;
        match **name {
            "vec-of" => {
                if args.is_empty() {
                    Some(Spanned::new(
                        Expr::Call(Spanned::new("vec-empty", name.span), vec![]),
                        span,
                    ))
                } else {
                    let mut acc = Spanned::new(
                        Expr::Call(
                            Spanned::new("vec-singleton", name.span),
                            vec![args[0].clone()],
                        ),
                        span,
                    );
                    for arg in &args[1..] {
                        acc = Spanned::new(
                            Expr::Call(Spanned::new("vec-push", name.span), vec![acc, arg.clone()]),
                            span,
                        );
                    }
                    Some(acc)
                }
            }
            "set-of" => {
                if args.is_empty() {
                    Some(Spanned::new(
                        Expr::Call(Spanned::new("set-empty", name.span), vec![]),
                        span,
                    ))
                } else {
                    let mut acc = Spanned::new(
                        Expr::Call(
                            Spanned::new("set-singleton", name.span),
                            vec![args[0].clone()],
                        ),
                        span,
                    );
                    for arg in &args[1..] {
                        acc = Spanned::new(
                            Expr::Call(
                                Spanned::new("set-insert", name.span),
                                vec![acc, arg.clone()],
                            ),
                            span,
                        );
                    }
                    Some(acc)
                }
            }
            _ => None,
        }
    }
    fn eval_toplevel_expr(&mut self, expr: Spanned<Expr>) -> MResult<(GlobalId, TypeId)> {
        self.eval_toplevel_expr_typed(expr, None)
    }
    fn eval_toplevel_expr_typed(
        &mut self,
        expr: Spanned<Expr>,
        expected_ty: Option<TypeId>,
    ) -> MResult<(GlobalId, TypeId)> {
        if let Some(desugared) = Self::desugar_variadic_expr(&expr) {
            return self.eval_toplevel_expr_typed(desugared, expected_ty);
        }
        Ok(match expr.x {
            Expr::Literal(x) => {
                let compute = ComputeMethod::Literal(*x);
                let ty = self.literal_type(*x);

                (self.add_global(ty, compute), ty)
            }
            Expr::Var(x) => {
                if let Some(&(ty, rel_id)) = self.extern_consts.get(&x) {
                    let id = self.add_global(
                        ty,
                        ComputeMethod::Function {
                            function: rel_id,
                            args: vec![],
                        },
                    );
                    (id, ty)
                } else {
                    let id = self.global_variable_names.lookup(x, "global variable")?;
                    (id, self.global_variables[id].ty)
                }
            }
            Expr::BestCall(name, _) => {
                return err_!(name.span, "`:best` is only valid in rule premises");
            }
            Expr::Call(name, args) => {
                let possible_ids = self.function_possible_ids.lookup(name, "function")?;
                // Compute per-argument expected type if all arity/output-compatible candidates agree.
                let candidates: Vec<RelationId> = possible_ids
                    .iter()
                    .copied()
                    .filter(|id| {
                        let f = &self.lang_relations[id];
                        f.inputs.len() == args.len()
                            && expected_ty.is_none_or(|exp| f.output == exp)
                    })
                    .collect();
                let arg_expected: Vec<Option<TypeId>> = (0..args.len())
                    .map(|i| {
                        let first = candidates
                            .first()
                            .map(|id| self.lang_relations[id].inputs[ColumnId(i)])?;
                        candidates
                            .iter()
                            .all(|id| self.lang_relations[id].inputs[ColumnId(i)] == first)
                            .then_some(first)
                    })
                    .collect();

                let (args, arg_ty): (Vec<_>, Vec<_>) = args
                    .into_iter()
                    .zip(arg_expected)
                    .map(|(expr, exp)| self.eval_toplevel_expr_typed(expr, exp))
                    .collect::<MResult<_>>()?;

                let arg_ty_opt: Vec<_> = arg_ty.iter().copied().map(Some).collect();

                let ids: Vec<_> = possible_ids
                    .iter()
                    .copied()
                    .filter(|id| self.lang_relations[id].check_compatible(&arg_ty_opt, expected_ty))
                    .collect();

                let inputs_ty_s = arg_ty
                    .iter()
                    .map(|ty| *self.types[ty].name)
                    .collect::<Vec<_>>()
                    .join(" ");

                match ids.as_slice() {
                    [id] => {
                        let compute = ComputeMethod::Function {
                            function: *id,
                            args,
                        };
                        let ty = self.lang_relations[id].output;
                        (self.add_global(ty, compute), ty)
                    }
                    [] => {
                        let mut err = bare_!(
                            name.span,
                            "{name} has no variant for fn({inputs_ty_s}) -> _"
                        );
                        for id in possible_ids {
                            self.err_function_defined_here(id, &mut err);
                        }
                        return Err(err);
                    }
                    _ => {
                        let mut err = bare_!(
                            name.span,
                            "{name} multiple possible variants for fn({inputs_ty_s}) -> _"
                        );
                        for id in ids {
                            self.err_function_defined_here(id, &mut err);
                        }
                        return Err(err);
                    }
                }
            }
        })
    }
    fn resolve_toplevel_table_call(
        &mut self,
        table: Str,
        args: Vec<Spanned<Expr>>,
    ) -> MResult<(RelationId, Vec<GlobalId>)> {
        let possible_ids = self.function_possible_ids.lookup(table, "table")?;
        let (arg_globals, arg_ty): (Vec<_>, Vec<_>) = args
            .into_iter()
            .map(|expr| self.eval_toplevel_expr(expr))
            .collect::<MResult<_>>()?;
        let arg_ty_opt: Vec<_> = arg_ty.iter().copied().map(Some).collect();
        let ids: Vec<_> = possible_ids
            .iter()
            .copied()
            .filter(|id| self.lang_relations[id].check_compatible(&arg_ty_opt, None))
            .collect();
        match ids.as_slice() {
            [id] => Ok((*id, arg_globals)),
            [] => Err(bare_!(table.span, "{table} has no matching variant")),
            _ => Err(bare_!(table.span, "{table} has multiple matching variants")),
        }
    }
    fn lower_schedule(
        &mut self,
        schedule: egglog_ast::Schedule,
        span: Option<QSpan>,
    ) -> MResult<lir::Schedule> {
        register_span!(span);
        Ok(match schedule {
            egglog_ast::Schedule::Run(egglog_ast::RunConfig { ruleset, until }) => {
                if let Some(rs) = ruleset {
                    if !self.rulesets.contains_key(&rs) {
                        return err!("unknown ruleset");
                    }
                }
                let until_id = match until {
                    Some(facts) => Some(self.add_check_query(facts, span)?),
                    None => None,
                };
                lir::Schedule::Run {
                    ruleset: ruleset.map(|x| *x),
                    until: until_id,
                }
            }
            egglog_ast::Schedule::Repeat(count, inner) => {
                let inner = self.lower_schedule(*inner, span)?;
                lir::Schedule::Repeat(count, Box::new(inner))
            }
            egglog_ast::Schedule::Saturate(inner) => {
                let inner = self.lower_schedule(*inner, span)?;
                lir::Schedule::Saturate(Box::new(inner))
            }
            egglog_ast::Schedule::Sequence(items) => {
                let mut seq = Vec::with_capacity(items.len());
                for item in items {
                    seq.push(self.lower_schedule(item.x, item.span)?);
                }
                lir::Schedule::Seq(seq)
            }
            egglog_ast::Schedule::Clear(names) => {
                let mut rels = Vec::with_capacity(names.len());
                for name in names {
                    let Some(cands) = self.function_possible_ids.get(&name) else {
                        return err_!(name.span, "unknown relation {name} in clear");
                    };
                    let mut table_ids = cands.iter().copied().filter(|&id| {
                        matches!(self.hir_relations[id].kind, hir::RelationTy::Table)
                    });
                    let Some(_rel_id) = table_ids.next() else {
                        return err_!(name.span, "{name} is not a table relation");
                    };
                    if table_ids.next().is_some() {
                        return err_!(name.span, "ambiguous relation {name} in clear");
                    }
                    rels.push(*name);
                }
                lir::Schedule::Clear(rels)
            }
        })
    }
    fn add_check_query(
        &mut self,
        facts: Vec<Spanned<egglog_ast::Fact>>,
        span: Option<QSpan>,
    ) -> MResult<usize> {
        let rule = compile_rule::build_check_rule(self, facts, span)?;
        let id = self.check_rules.len();
        self.check_rules.push(rule);
        Ok(id)
    }
    fn add_toplevel_binding(
        &mut self,
        binding_name: Option<Str>,
        expr: Spanned<Expr>,
    ) -> MResult<()> {
        let (id, _ty) = self.eval_toplevel_expr(expr)?;
        if let Some(binding_name) = binding_name {
            self.add_global_binding(binding_name, id)?;
        }
        Ok(())
    }

    fn err_function_defined_here(&mut self, id: RelationId, err: &mut MError) {
        let function = &self.lang_relations[&id];
        let inputs_ty_s = function
            .inputs
            .iter()
            .map(|ty| *self.types[ty].name)
            .collect::<Vec<_>>()
            .join(" ");
        let output_ty_s = *self.types[&function.output].name;
        let name = &function.name;
        err.push(bare_!(
            name.span,
            "{name} defined here fn({inputs_ty_s}) -> {output_ty_s}"
        ));
    }

    fn type_name(&self, ty: TypeId) -> Str {
        self.types[&ty].name
    }
    pub(crate) fn parse_primitives(&mut self, prim_funcs: TokenStream) -> MResult<()> {
        let primitive_functions =
            primitive::parse_prim_funcs(prim_funcs, |s| self.type_ids.lookup(s))?;

        for primitive_function in primitive_functions {
            self.add_function(FunctionKind::Primitive(primitive_function))?;
        }
        Ok(())
    }
}

fn expand_any_of(facts: Vec<Spanned<egglog_ast::Fact>>) -> Vec<Vec<Spanned<egglog_ast::Fact>>> {
    let mut acc: Vec<Vec<Spanned<egglog_ast::Fact>>> = vec![vec![]];
    for fact in facts {
        match fact.x {
            egglog_ast::Fact::AnyOf(branches) => {
                let mut expanded_branches: Vec<Vec<Spanned<egglog_ast::Fact>>> = Vec::new();
                for branch in branches {
                    expanded_branches.extend(expand_any_of(branch));
                }
                let mut next = Vec::with_capacity(acc.len() * expanded_branches.len());
                for prefix in &acc {
                    for branch in &expanded_branches {
                        let mut combined = Vec::with_capacity(prefix.len() + branch.len());
                        combined.extend(prefix.iter().cloned());
                        combined.extend(branch.iter().cloned());
                        next.push(combined);
                    }
                }
                acc = next;
            }
            _ => {
                for prefix in &mut acc {
                    prefix.push(fact.clone());
                }
            }
        }
    }
    acc
}

mod compile_rule {
    use super::{
        ComputeMethod, Expr, MError, MResult, MapExt as _, Parser, QSpan, Spanned, Str, TYPE_UNIT,
        bare_, egglog_ast, register_span, span,
    };

    use std::collections::{BTreeMap, BTreeSet};

    use crate::{
        hir,
        ids::{RelationId, TypeId, VariableId},
        typed_vec::TVec,
        union_find::UFData,
    };

    fn type_mismatch_msg(parser: &Parser, loc: Option<QSpan>, a: TypeId, b: TypeId) -> MError {
        let a = parser.type_name(a);
        let b = parser.type_name(b);

        let mut err = bare_!(loc, "Type mismatch: {a} != {b}");
        err.push(bare_!(a.span, "{a} defined here:"));
        err.push(bare_!(b.span, "{b} defined here:"));
        err
    }

    fn no_possible_function_msg(
        parser: &Parser,
        name: Str,
        input: &[Option<TypeId>],
        output: Option<TypeId>,
    ) -> MError {
        let input: Vec<_> = input
            .iter()
            .copied()
            .map(|x| x.map_or("?", |x| *parser.type_name(x)))
            .collect();
        let output = output.map_or("?", |x| *parser.type_name(x));
        bare_!(
            name.span,
            "No function named {name} can be used here with input {input:?} and output {output:?}"
        )
    }

    fn ambigious_call_msg(
        parser: &Parser,
        name: Str,
        ids: &[RelationId],
        args: &[VariableId],
        type_uf: &Types,
        i: VariableId,
    ) -> MError {
        let input: Vec<_> = args
            .iter()
            .map(|&x| type_uf.0[x].map_or("?", |x| *parser.type_name(x)))
            .collect();
        let output = type_uf.0[i].map_or("?", |x| *parser.type_name(x));
        let possible_function_names = ids.iter().map(|&x| parser.lang_relations[&x].name);
        let mut err = bare_!(
            name.span,
            "ambigious call to {name}, with input {input:?} and output {output:?}"
        );
        for name in possible_function_names {
            err.push(bare_!(name.span, "{name} defined here"));
        }
        err
    }

    #[derive(Debug)]
    enum FlatExpr {
        Call(Str, Vec<VariableId>),
        Possible(Str, Vec<RelationId>, Vec<VariableId>),
        Resolved(RelationId, Vec<VariableId>),
        Var,
    }

    struct Flatten<'a> {
        parser: &'a mut Parser,
        flattened: TVec<VariableId, FlatExpr>,
        spans: TVec<VariableId, Option<QSpan>>,
        labels: TVec<VariableId, &'static str>,
        symbols: BTreeMap<Str, VariableId>,
        best_calls: BTreeSet<VariableId>,
        type_uf: Types,
    }
    impl Flatten<'_> {
        fn flatten(&mut self, expr: &Spanned<Expr>) -> VariableId {
            if let Some(desugared) = Parser::desugar_variadic_expr(expr) {
                return self.flatten(&desugared);
            }
            let span = expr.span;
            match &expr.x {
                Expr::Literal(x) => {
                    let global_id = self
                        .parser
                        .add_global(self.parser.literal_type(**x), ComputeMethod::Literal(**x));
                    let global = &self.parser.global_variables[&global_id];
                    let relation_id = global.relation_id;
                    let ty = global.ty;
                    let _: VariableId = self.type_uf.0.push(Some(ty));
                    let _: VariableId = self.spans.push(span);
                    let _: VariableId = self.labels.push("");
                    self.flattened.push(FlatExpr::Possible(
                        Spanned::new("literal", x.span),
                        vec![relation_id],
                        vec![],
                    ))
                }
                Expr::Var(s) => {
                    if let Some(&(ty, relation_id)) = self.parser.extern_consts.get(s) {
                        let _: VariableId = self.type_uf.0.push(Some(ty));
                        let _: VariableId = self.spans.push(span);
                        let _: VariableId = self.labels.push(**s);
                        self.flattened.push(FlatExpr::Possible(
                            Spanned::new("extern-const", span),
                            vec![relation_id],
                            vec![],
                        ))
                    } else if let Some(&global_id) = self.parser.global_variable_names.get(s) {
                        let global = &self.parser.global_variables[&global_id];
                        let relation_id = global.relation_id;
                        let ty = global.ty;
                        let _: VariableId = self.type_uf.0.push(Some(ty));
                        let _: VariableId = self.spans.push(span);
                        let _: VariableId = self.labels.push(**s);
                        self.flattened.push(FlatExpr::Possible(
                            Spanned::new("global", span),
                            vec![relation_id],
                            vec![],
                        ))
                    } else if **s == "_" {
                        let _: VariableId = self.type_uf.0.push(None);
                        let _: VariableId = self.spans.push(span);
                        let _: VariableId = self.labels.push("");
                        self.flattened.push(FlatExpr::Var)
                    } else {
                        *self.symbols.entry(*s).or_insert_with(|| {
                            let _: VariableId = self.type_uf.0.push(None);
                            let _: VariableId = self.spans.push(span);
                            let _: VariableId = self.labels.push(**s);
                            self.flattened.push(FlatExpr::Var)
                        })
                    }
                }
                Expr::Call(name, args) => {
                    let args: Vec<VariableId> =
                        args.iter().map(|expr| self.flatten(expr)).collect();
                    let _: VariableId = self.type_uf.0.push(None);
                    let _: VariableId = self.spans.push(span);
                    let _: VariableId = self.labels.push("");
                    self.flattened.push(FlatExpr::Call(*name, args))
                }
                Expr::BestCall(name, args) => {
                    let args: Vec<VariableId> =
                        args.iter().map(|expr| self.flatten(expr)).collect();
                    let _: VariableId = self.type_uf.0.push(None);
                    let _: VariableId = self.spans.push(span);
                    let _: VariableId = self.labels.push("");
                    let id = self.flattened.push(FlatExpr::Call(*name, args));
                    self.best_calls.insert(id);
                    id
                }
            }
        }
    }

    struct Types(UFData<VariableId, Option<TypeId>>);
    impl Types {
        fn set_type(
            &mut self,
            parser: &Parser,
            spans: &TVec<VariableId, Option<QSpan>>,
            i: VariableId,
            t: TypeId,
        ) -> MResult<()> {
            let entry = &mut self.0[i];
            match *entry {
                Some(old) if old == t => Ok(()),
                None => {
                    *entry = Some(t);
                    Ok(())
                }
                Some(old) => Err(type_mismatch_msg(parser, spans[i], old, t)),
            }
        }
        fn merge(
            &mut self,
            parser: &Parser,
            a: VariableId,
            b: VariableId,
            span: Option<QSpan>,
        ) -> MResult<()> {
            self.0
                .try_union_merge(a, b, |&a, &b| match (a, b) {
                    (None, None) => Ok(None),
                    (None, Some(x)) | (Some(x), None) => Ok(Some(x)),
                    (Some(a), Some(b)) if a == b => Ok(Some(a)),
                    (Some(a), Some(b)) => Err(type_mismatch_msg(parser, span, a, b)),
                })
                .map(|_| ())
        }
    }

    pub(crate) fn build_check_rule(
        parser: &mut Parser,
        facts: Vec<span::Spanned<egglog_ast::Fact>>,
        span: Option<QSpan>,
    ) -> MResult<hir::SymbolicRule> {
        build_rule_inner(parser, None, None, facts, Vec::new(), true, span)
    }

    pub(crate) fn add_rule(
        parser: &mut Parser,
        name: Option<Str>,
        ruleset: Option<Str>,
        facts: Vec<span::Spanned<egglog_ast::Fact>>,
        actions: Vec<span::Spanned<egglog_ast::Action>>,
        span: Option<QSpan>,
    ) -> MResult<()> {
        let rule = build_rule_inner(parser, name, ruleset, facts, actions, false, span)?;
        parser.symbolic_rules.push(rule);
        Ok(())
    }

    fn build_rule_inner(
        parser: &mut Parser,
        name: Option<Str>,
        ruleset: Option<Str>,
        facts: Vec<span::Spanned<egglog_ast::Fact>>,
        actions: Vec<span::Spanned<egglog_ast::Action>>,
        check_match: bool,
        span: Option<QSpan>,
    ) -> MResult<hir::SymbolicRule> {
        if let Some(rs) = ruleset {
            if !parser.rulesets.contains_key(&rs) {
                let name = *rs;
                return Err(bare_!(rs.span, "unknown ruleset `{name}`"));
            }
        }

        let mut flat = Flatten {
            flattened: TVec::new(),
            spans: TVec::new(),
            labels: TVec::new(),
            symbols: BTreeMap::new(),
            best_calls: BTreeSet::new(),
            parser,
            type_uf: Types(UFData::new()),
        };

        let mut to_merge = vec![];
        for fact in facts {
            register_span!(fact.span);
            match fact.x {
                egglog_ast::Fact::Eq(e1, e2) => {
                    let e1 = flat.flatten(&e1);
                    let e2 = flat.flatten(&e2);
                    to_merge.push((e1, e2, span!()));
                }
                egglog_ast::Fact::Expr(expr) => {
                    let _: VariableId = flat.flatten(&expr);
                }
                egglog_ast::Fact::AnyOf(_) => {
                    unreachable!("any-of facts are expanded before build_rule_inner");
                }
            }
        }
        let n_fact = flat.flattened.len();
        let mut action_union = vec![];
        let mut promote_insert = BTreeSet::new();
        let mut subsume_actions = BTreeSet::new();
        let mut delete_actions = BTreeSet::new();
        let mut action_panics = vec![];
        for action in actions {
            register_span!(action.span);
            match action.x {
                egglog_ast::Action::Let { name, expr } => {
                    let id = flat.flatten(&expr);
                    let _: VariableId =
                        flat.symbols
                            .insert_unique(name, id, "variable/let binding")?;
                }
                egglog_ast::Action::Set {
                    table,
                    args,
                    result,
                } => {
                    let id: VariableId = flat.flatten(&spanned!(Expr::Call(table, args.clone())));
                    // set means insert, so we promote it to insert after typechecking.
                    promote_insert.insert(id);
                    let res = flat.flatten(&result);
                    to_merge.push((id, res, span!()));
                }
                egglog_ast::Action::Panic { message } => {
                    action_panics.push(*message);
                }
                egglog_ast::Action::Union { lhs, rhs } => {
                    let lhs = flat.flatten(&lhs);
                    let rhs = flat.flatten(&rhs);
                    action_union.push((lhs, rhs, span!()));
                }
                egglog_ast::Action::Expr(expr) => {
                    let _: VariableId = flat.flatten(&expr);
                }
                egglog_ast::Action::Change {
                    table,
                    args,
                    change,
                } => {
                    let id: VariableId = flat.flatten(&spanned!(Expr::Call(table, args.clone())));
                    match change {
                        egglog_ast::Change::Subsume => {
                            subsume_actions.insert(id);
                        }
                        egglog_ast::Change::Delete => {
                            delete_actions.insert(id);
                        }
                    }
                }
                egglog_ast::Action::Extract { .. } => {
                    return err!("extract action will not be implemented");
                }
            }
        }
        let Flatten {
            mut flattened,
            spans,
            labels,
            symbols: _,
            best_calls,
            parser: _,
            mut type_uf,
        } = flat;
        let n = flattened.len();
        for (a, b, span) in action_union.iter().copied().chain(to_merge.iter().copied()) {
            type_uf.merge(parser, a, b, span)?;
        }
        loop {
            let mut progress = false;
            for (i, x) in flattened.iter_enumerate_mut() {
                match x {
                    FlatExpr::Resolved(..) | FlatExpr::Var => {}
                    FlatExpr::Call(name, args) => {
                        let ids = parser
                            .function_possible_ids
                            .lookup(*name, "function call")?;

                        *x = FlatExpr::Possible(*name, ids, args.clone());
                        progress = true;
                    }
                    FlatExpr::Possible(name, ids, args) => {
                        let inputs: Vec<_> = args.iter().copied().map(|i| type_uf.0[i]).collect();
                        let output = type_uf.0[i];
                        ids.retain(|id| {
                            // id can be missing from lang_relations for global.
                            parser
                                .lang_relations
                                .get(id)
                                .is_none_or(|f| f.check_compatible(&inputs, output))
                        });

                        match ids.as_slice() {
                            [_, _, ..] => {}
                            [] => {
                                return Err(no_possible_function_msg(
                                    parser, *name, &inputs, output,
                                ));
                            }
                            &[id] => {
                                if let Some(function) = parser.lang_relations.get(&id) {
                                    // non-lang relations already enforced their types.
                                    for (&i, &t) in args.iter().zip(function.inputs.iter()) {
                                        type_uf.set_type(parser, &spans, i, t)?;
                                    }
                                    type_uf.set_type(parser, &spans, i, function.output)?;
                                }
                                *x = FlatExpr::Resolved(id, args.clone());
                                progress = true;
                            }
                        }
                    }
                }
            }
            if !progress {
                break;
            }
        }

        let mut raw_conjunctive = Vec::new();
        foreach_resolved(parser, &flattened, &type_uf, 0..n_fact, |i, f, args| {
            raw_conjunctive.push((f, args.clone(), i));
        })?;
        let mut conjunctive_query = Vec::with_capacity(raw_conjunctive.len());
        for (f, args, i) in raw_conjunctive {
            let rel = if best_calls.contains(&i) {
                parser.ensure_best_rel(f, spans[i])?
            } else {
                f
            };
            conjunctive_query.push((rel, args, i));
        }
        let mut action_inserts = Vec::new();
        let mut action_subsumes = Vec::new();
        let mut action_deletes = Vec::new();
        let mut bad_best_span: Option<Option<QSpan>> = None;
        foreach_resolved(parser, &flattened, &type_uf, n_fact..n, |i, f, args| {
            if best_calls.contains(&i) {
                bad_best_span = Some(spans[i]);
            } else if subsume_actions.contains(&i) {
                action_subsumes.push((f, args.clone(), spans[i]));
            } else if delete_actions.contains(&i) {
                action_deletes.push((f, args.clone(), spans[i]));
            } else {
                action_inserts.push((f, args.clone(), i));
            }
        })?;
        if let Some(sp) = bad_best_span {
            return Err(bare_!(sp, "`:best` is only valid in rule premises"));
        }
        for &(relation, _, span) in &action_subsumes {
            let rel = &parser.hir_relations[relation];
            if !matches!(rel.kind, hir::RelationTy::Table) || rel.implicit_rules.len() == 0 {
                return Err(bare_!(
                    span,
                    "subsume is only supported on constructors and functions"
                ));
            }
        }
        for &(relation, _, span) in &action_deletes {
            let rel = &parser.hir_relations[relation];
            if !matches!(rel.kind, hir::RelationTy::Table) {
                return Err(bare_!(span, "delete is only supported on table relations"));
            }
        }

        let rule = hir::RuleArgs {
            name: name.map(|x| *x),
            ruleset: ruleset.map(|x| *x),
            // TODO: do forall for these.
            // sort_vars: (0..n_fact).map(VariableId).collect(),
            variables: (0..n)
                .map(VariableId)
                .map(|x| (type_uf.0[x].expect("unresolved type"), labels[x]))
                .collect(),
            premise: conjunctive_query
                .into_iter()
                .map(|(relation, mut args, ret)| {
                    if type_uf.0[ret].expect("unresolved type") != TYPE_UNIT {
                        args.push(ret);
                    }
                    (relation, args)
                })
                .collect(),
            merge_variables: to_merge.iter().map(|&(a, b, _)| (a, b)).collect(),
            action: action_inserts
                .into_iter()
                .map(|(relation, mut args, ret)| {
                    if type_uf.0[ret].expect("unresolved type") == TYPE_UNIT {
                        (relation, args, false)
                    } else {
                        args.push(ret);
                        // to test without entry: matches!(parser.relations_hir_and_func[relation].0.ty, hir::RelationTy::Global { .. })
                        let is_entry_ok = parser
                            .lang_relations
                            .get(&relation)
                            .is_none_or(|x| !x.insert_only);
                        (relation, args, is_entry_ok)
                    }
                })
                .collect(),
            action_unify: action_union.iter().map(|&(a, b, _)| (a, b)).collect(),
            action_subsume: action_subsumes
                .into_iter()
                .map(|(relation, args, _)| (relation, args))
                .collect(),
            action_delete: action_deletes
                .into_iter()
                .map(|(relation, args, _)| (relation, args))
                .collect(),
            action_panics,
            check_match,
            src: span.map_or("", |x| x.text_compact),
        }
        .build();

        Ok(rule)
    }

    fn foreach_resolved(
        parser: &Parser,
        flattened: &TVec<VariableId, FlatExpr>,
        type_uf: &Types,
        i: std::ops::Range<usize>,
        mut f: impl FnMut(VariableId, RelationId, &Vec<VariableId>),
    ) -> Result<(), span::MagicError> {
        for i in i.map(VariableId) {
            match &flattened[i] {
                FlatExpr::Var => {}
                FlatExpr::Call(..) => unreachable!(),
                FlatExpr::Possible(name, ids, args) => {
                    return Err(ambigious_call_msg(parser, *name, ids, args, type_uf, i));
                }
                FlatExpr::Resolved(relation_id, args) => f(i, *relation_id, args),
            }
        }
        Ok(())
    }
}
