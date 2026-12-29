//! AST that matches egglog exactly, so it includes things not supported by oatlog.
use crate::frontend::{
    Literal, MError, MResult, QSpan, Sexp, SexpSpan, Spanned, Str, VecExtClone as _, err_,
    register_span,
};
use std::{cell::RefCell, fmt::Display};

use itertools::Itertools as _;

// TODO: fuzz testing by generating egglog programs.
// manually introduce defects in codegen to see if tests can catch it.

pub(crate) use ast::*;
pub(crate) use shrink::Shrink;

pub(crate) use arbitrary::generate;

pub(crate) fn parse_program(x: Vec<SexpSpan>) -> MResult<Vec<Spanned<Statement>>> {
    x.into_iter().map(parse_statement).collect()
}

mod ast {
    use super::*;
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) struct Program {
        pub(crate) statements: Vec<Spanned<Statement>>,
    }
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum Expr {
        /// A literal.
        /// ```egglog
        /// 3
        /// ```
        Literal(Spanned<Literal>),
        /// A variable.
        /// ```egglog
        /// a
        /// ```
        Var(Str),
        /// A call expression.
        /// ```egglog
        /// (Add a (Const 3))
        /// ```
        /// Note that `=` and `!=` are considered functions.
        Call(Str, Vec<Spanned<Self>>),
        /// Constructor match restricted to the e-class's current best enode (`(Ctor :best args...)`).
        BestCall(Str, Vec<Spanned<Self>>),
    }

    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum Action {
        /// Let expressions get or insert into the database and bind the result.
        /// ```egglog
        /// (let x (Add (Const 1) (Const 2)))
        /// ```
        /// becomes
        /// ```ignore
        /// let t0 = const_get_or_make(1);
        /// let t1 = const_get_or_make(2);
        /// let t2 = add_get_or_make(t0, t1);
        ///
        /// if toplevel {
        ///     // insert into delta
        ///     set_global("x", t2);
        /// } else {
        ///     set_local("x", t2);
        /// }
        /// ```
        ///
        /// If at toplevel, it desugars to a function from unit to an expr.
        Let { name: Str, expr: Spanned<Expr> },
        /// Set expressions perform inserts in the database.
        /// This is needed for functions that do not return eqsorts.
        /// ```egglog
        /// ; (let a (Const 2))
        ///
        /// (set (evals-to a) 2)
        /// ```
        ///
        /// ```ignore
        /// // insert into delta
        /// evals_to_insert(a, 2);
        /// ```
        Set {
            table: Str,
            args: Vec<Spanned<Expr>>,
            result: Spanned<Expr>,
        },
        /// Panic expressions just panic with a message.
        /// ```egglog
        /// (panic "invariant broken")
        /// ```
        ///
        /// ```ignore
        /// panic!("invariant broken")
        /// ```
        Panic { message: Str },
        /// Union expressions make two expressions equal in the global equality relation.
        /// ```egglog
        /// (union (Const 1) (Const 2))
        /// ```
        ///
        /// ```ignore
        /// let t0 = const_get_or_make(1);
        /// let t1 = const_get_or_make(2);
        /// uf_math.union(t0, t1);
        /// ```
        Union {
            lhs: Spanned<Expr>,
            rhs: Spanned<Expr>,
        },
        /// Expr just means to insert the expression into the database.
        /// ```egglog
        /// (Const 1)
        /// ```
        ///
        /// ```ignore
        /// const_get_or_make(1);
        /// ```
        ///
        Expr(Spanned<Expr>),
        /// Unsupported.
        Change {
            table: Str,
            args: Vec<Spanned<Expr>>,
            change: Change,
        },
        /// Unsupported.
        Extract { expr: Spanned<Expr>, variants: u64 },
    }
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum Change {
        Delete,
        Subsume,
    }
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum Statement {
        /// Unsupported.
        SetOption { name: Str, value: Spanned<Expr> },
        /// Declare a new sort.
        /// ```egglog
        /// (sort Math)
        /// (sort MathVec (Vec Math))
        /// ```
        Sort {
            name: Str,
            primitive: Option<(Str, Vec<Spanned<Expr>>)>,
            slotted: bool,
        },
        /// Declare an external `Copy + Eq + Ord + Hash + RelationElement` primitive sort.
        /// ```egglog
        /// (extern-sort Band "crate::optimize::native::Band")
        /// (extern-sort TyId "TyId" :repr-u32)
        /// ```
        ExternSort {
            name: Str,
            type_path: Str,
            repr_u32: bool,
        },
        /// Declare a compile-time inline Rust constant for a primitive or extern sort.
        /// ```egglog
        /// (extern-const $Add u32 "code(Name::Add)")
        /// ```
        ExternConst { name: Str, ty: Str, expr: Str },
        /// Declare a user context type passed as `ctx: &mut Ctx` into theory methods and `#[prim_func]`s.
        /// ```egglog
        /// (extern-context "SearchInterner")
        /// ```
        ExternContext { type_path: Str },
        /// Omit budgeted/stats rule-application methods (`*_budgeted`, `*_with_stats`,
        /// `run_*_with_budget`) to reduce generated code size and compile time.
        /// ```egglog
        /// (no-budget)
        /// ```
        NoBudget,
        /// Declare a datatype.
        /// ```egglog
        /// (datatype Math
        ///     (Add Math Math)
        ///     (Mul Math Math)
        ///     (Const i64)
        /// )
        /// ```
        /// Desugars to:
        /// ```egglog
        /// (sort Math)
        /// (constructor Add (Math Math))
        /// (constructor Mul (Math Math))
        /// (constructor Const (i64))
        /// ```
        Datatype {
            name: Str,
            slotted: bool,
            variants: Vec<Spanned<Variant>>,
        },
        /// Create a set of mutually recursive datatypes.
        /// ```egglog
        /// (datatype*
        ///     (Math
        ///         (Add Math Math)
        ///         (Sum MathVec)
        ///         (B Bool)
        ///     )
        ///     (sort MathVec (Vec Math))
        ///     (Bool
        ///         (True)
        ///         (False)
        ///     )
        /// )
        /// ```
        /// Desugars to (ignoring mutual recursion):
        /// ```egglog
        /// (datatype Math
        ///     (Add (Math Math))
        ///     (Sum MathVec)
        ///     (B Bool)
        /// )
        /// (sort MathVec (Vec Math))
        /// (datatype Bool
        ///     (True)
        ///     (False)
        /// )
        /// ```
        /// Desugars to (ignoring mutual recursion):
        /// ```egglog
        /// (sort Math)
        /// (constructor Add (Math Math))
        /// (constructor Sum MathVec)
        /// (constructor B Bool)
        ///
        /// (sort MathVec (Vec Math))
        /// (sort Bool)
        /// (constructor True Bool)
        /// (constructor False Bool)
        /// ```
        Datatypes {
            datatypes: Vec<Spanned<(Str, SubDatatypes)>>,
        },
        /// Declare a constructor.
        /// ```egglog
        /// (constructor Add (Math Math) Math)
        /// (constructor Add (Math Math) Math :commutative)
        /// ```
        Constructor {
            name: Str,
            input: Vec<Str>,
            bound_slots: Vec<usize>,
            output: Str,
            /// None => can not extract.
            cost: Option<u64>,
            commutative: bool,
        },
        /// Declare a relation.
        /// ```egglog
        /// (relation Add (Math Math Math))
        /// ```
        Relation { name: Str, input: Vec<Str> },
        /// Declare a function.
        /// ```egglog
        /// (function lower-bound (Math) i64 :merge (max old new))
        /// ```
        ///
        /// For deterministic results, the merge function must form a semilattice, meaning:
        ///
        /// ```ignore
        /// f(x, y) = f(y, x)
        /// f(x, f(y, z)) = f(f(x, y), z)
        /// f(x, x) = x
        /// ```
        ///
        /// In other words, merges can occur in any order and possibly repeat.
        ///
        /// Some examples include:
        /// * max/min
        /// * bitand/bitor
        /// * set union/set intersection
        /// * a tuple where all fields are merged according to a lattice.
        ///
        Function {
            name: Str,
            input: Vec<Str>,
            output: Str,
            merge: Option<Spanned<Expr>>,
        },
        /// Declare an eager e-class analysis populated automatically during `canonicalize`.
        /// ```egglog
        /// (analysis meta (Term) Meta
        ///     :merge (merge-meta old new)
        ///     :on-insert ((Const make-const) (Add make-add)))
        /// ```
        Analysis {
            name: Str,
            sort: Str,
            output: Str,
            merge: Option<Spanned<Expr>>,
            on_insert: Vec<(Str, Str)>,
        },
        /// Declare eager confluent simplification hooks run inside `canonicalize()`.
        /// ```egglog
        /// (confluent Term
        ///     :analysis term-meta
        ///     :on-insert (
        ///         (Binary simplify-binary-term -> id)
        ///         (Binary simplify-binary-const -> Const)
        ///     ))
        /// ```
        Confluent {
            sort: Str,
            analysis: Str,
            on_insert: Vec<(Str, Str, Option<Str>)>,
        },
        /// Declare an incremental grouped aggregate or top-K / bottom-K selection relation
        /// maintained automatically inside `canonicalize()`.
        Aggregate {
            name: Str,
            keys: Vec<(Str, Str)>,
            out_items: Vec<(Str, Str)>,
            out_sort: Option<Str>,
            from_rel: Str,
            from_vars: Vec<Str>,
            op: AggregateOp,
        },
        /// Declare incremental best-enode tracking for an e-class sort, maintained
        /// automatically inside `canonicalize()`, enabling `(:best ...)` premises.
        BestEnode {
            sort: Str,
            analysis: Option<Str>,
            cost_fn: Option<Str>,
        },
        /// Register a custom Rust rule function `fn(&mut Theory, TimeStamp[, &mut Context])`
        /// inside a ruleset (optionally gated by trigger relation modification timestamps).
        CustomRule {
            fn_path: Str,
            ruleset: Option<Str>,
            triggers: Vec<Str>,
        },
        /// Declare a ruleset.
        /// ```egglog
        /// (ruleset foo)
        /// (ruleset simplify :confluent)
        /// ```
        AddRuleSet { name: Str, confluent: bool },
        /// Unimplemented
        /// Declare a ruleset as the union of other rulesets.
        /// ```egglog
        /// (unstable-combined-ruleset foo child1 child2)
        /// ```
        UnstableCombinedRuleset(Str, Vec<Str>),
        /// Declare a rule
        /// ```egglog
        /// (rule ((= e (Add a b))) ((union e (Add a b))))
        /// ```
        /// If the lhs matches the database, the actions in the rhs are run.
        Rule {
            name: Option<Str>,
            ruleset: Option<Str>,
            rule: Rule,
        },
        /// Declare a rewrite
        /// ```egglog
        /// (rewrite (Add a b) (Add b a))
        /// ```
        /// If the lhs matches the database, the rhs is inserted and equated with lhs
        ///
        /// Note that this is a *directional* rewrite, it will never rewrite the rhs to the lhs.
        Rewrite {
            ruleset: Option<Str>,
            rewrite: Rewrite,
            subsume: bool,
        },
        /// Declare a bi-rewrite
        /// ```egglog
        /// (bi-rewrite (Mul (Add a b) c) (Add (Mul a c) (Mul b c)))
        /// ```
        /// Desugars to:
        /// ```egglog
        /// (rewrite (Mul (Add a b) c) (Add (Mul a c) (Mul b c)))
        /// (rewrite (Add (Mul a c) (Mul b c)) (Mul (Add a b) c))
        /// ```
        BiRewrite {
            ruleset: Option<Str>,
            rewrite: Rewrite,
        },
        /// Run an arbitrary action
        /// ```egglog
        /// (let one (Const 1))
        /// (let two (Const 2))
        /// (union one two)
        /// ```
        Action(Spanned<Action>),
        /// Run a schedule
        /// ```egglog
        /// (run 5)
        /// ```
        RunSchedule(Spanned<Schedule>),
        /// Define a compiled named schedule callable as `theory.run_<name>() -> bool`.
        /// ```egglog
        /// (schedule settle (saturate (seq (saturate types) (saturate ranges))))
        /// ```
        NamedSchedule {
            name: Str,
            schedule: Spanned<Schedule>,
        },
        /// Unsupported.
        PrintOverallStatistics,
        /// Unsupported.
        Simplify {
            expr: Spanned<Expr>,
            schedule: Spanned<Schedule>,
        },
        /// Unsupported.
        QueryExtract { variants: u64, expr: Spanned<Expr> },
        /// Check if facts match database, otherwise panic.
        /// ```egglog
        /// (let one (Const 1))
        /// (let two (Const 2))
        /// (union one two)
        /// (run 5)
        /// (check (= one two))
        /// ```
        Check(Vec<Spanned<Fact>>),
        /// Unsupported.
        PrintFunction(Str, u64),
        /// Unsupported
        PrintSize(Option<Str>),
        /// Unsupported.
        Input { table: Str, file: Str },
        /// Unsupported.
        Output {
            file: Str,
            exprs: Vec<Spanned<Expr>>,
        },
        /// Unsupported.
        /// (could easily add support for this by cloning the E-graph)
        Push(u64),
        /// Unsupported.
        /// (could easily add support for this by cloning the E-graph)
        Pop(u64),
        /// Unsupported.
        Fail(Box<Spanned<Statement>>),
        /// Parse a file as a series of expressions.
        /// ```egglog
        /// (include "path.egg")
        /// ```
        /// Include is not performed eagerly to make the call tree match the include tree
        /// to add context for errors.
        /// The only difference between just including the file contents is the error messages.
        Include(Str),
    }

    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum AggregateOp {
        Count,
        Sum(Str),
        Min(Str),
        Max(Str),
        TopK {
            k: u64,
            by: Vec<Str>,
            min_score: Option<i64>,
            ascending: bool,
        },
    }
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum Schedule {
        /// Run schedule until saturation.
        Saturate(Box<Schedule>),
        /// Run schedule a number of times.
        Repeat(u64, Box<Schedule>),
        /// Run ruleset until condition
        Run(RunConfig),
        /// Run a sequence of schedules.
        Sequence(Vec<Spanned<Schedule>>),
        /// Clear and release heap storage for the named relations/functions.
        Clear(Vec<Str>),
    }
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) struct RunConfig {
        pub(crate) ruleset: Option<Str>,
        pub(crate) until: Option<Vec<Spanned<Fact>>>,
    }
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum Fact {
        /// The following expressions are equal.
        /// ```egglog
        /// (= a b)
        /// ```
        Eq(Spanned<Expr>, Spanned<Expr>),
        /// The following expression exists in the database.
        /// ```egglog
        /// (Add a b)
        /// ```
        Expr(Spanned<Expr>),
        /// Compile-time disjunctive premise sugar: expands into the Cartesian product of rules.
        /// ```egglog
        /// (any-of ((= t (Add a $zero))) ((= t (Add $zero a))))
        /// ```
        AnyOf(Vec<Vec<Spanned<Fact>>>),
    }
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) struct Rule {
        /// When all facts match the database, the rule is triggered.
        pub(crate) facts: Vec<Spanned<Fact>>,
        /// When triggered, perform the following actions.
        pub(crate) actions: Vec<Spanned<Action>>,
    }
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) struct Rewrite {
        pub(crate) lhs: Spanned<Expr>,
        pub(crate) rhs: Spanned<Expr>,
        pub(crate) conditions: Vec<Spanned<Fact>>,
    }
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum SubDatatypes {
        Variants {
            slotted: bool,
            variants: Vec<Spanned<Variant>>,
        },
        NewSort(Str, Vec<Spanned<Expr>>),
    }
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) struct Variant {
        pub(crate) name: Str,
        pub(crate) types: Vec<Str>,
        pub(crate) bound_slots: Vec<usize>,
        pub(crate) cost: Option<u64>,
        pub(crate) commutative: bool,
    }
}

mod parse {
    use super::*;

    /// Attach usage information context while allowing early return.
    /// Moving usage to the start of the block makes it more usable as documentation.
    macro_rules! usage {
        ($($usage:literal,)* $body:block) => {{
            #[allow(clippy::redundant_closure_call)]
            let tmp: MResult<_> = (|| Ok(spanned!($body)))();
            tmp.map_err(|err| {
                let usages = [$($usage),*];
                err.concat(
                    if usages.len() == 1 {
                        bare!("usage: {}", (usages[0]))
                    } else {
                        let usage = usages.join(" OR\n    ");
                        bare!("usage:\n    {}", usage)
                    }
                )
            })
        }};
    }

    // (|x: SexpSpan| x.uint("count"))
    macro_rules! pattern {
        ($list:expr, $([$($pattern:tt),*] => $body:block)*) => {
            match $list {
                $(
                    #[allow(clippy::redundant_at_rest_pattern)]
                    [$(pattern!(,$pattern)),*] => {
                        $(pattern!(,,$pattern);)*
                        $body
                    }
                )*
                #[allow(unreachable_patterns)]
                _ => return err!("syntax error"),
            }
        };
        ($list:expr, [$($pattern:tt),*]) => {
            #[allow(irrefutable_let_patterns)]
            #[allow(clippy::redundant_at_rest_pattern)]
            let [$(pattern!(,$pattern)),*] = $list else {
                return err!("syntax error");
            };
            $( pattern!(,,$pattern); )*
        };
        (, (Uint $ident:ident)) => {
            Spanned {
                x: Sexp::Literal(Spanned {
                    x: Literal::I64($ident),
                    ..
                }),
                ..
            }
        };
        (,, (Uint $ident:ident)) => {
            let $ident = spanned!(u64::try_from(*$ident).map_err(|_| bare!("expected positive int"))?);
        };
        (, (String $ident:ident)) => {
            Spanned {
                x: Sexp::Literal(Spanned {
                    x: Literal::String($ident),
                    ..
                }),
                ..
            }
        };
        (,, (String $ident:ident)) => {
            let $ident = spanned!(*$ident);
        };
        (, (String $ident:literal)) => {
            Spanned {
                x: Sexp::Literal(Spanned {
                    x: Literal::String($ident),
                    ..
                }),
                ..
            }
        };
        (,, (String $ident:literal)) => {
        };
        (, (Atom $ident:literal)) => {
            Spanned {
                x: Sexp::Atom(Spanned {
                    x: $ident,
                    ..
                }),
                ..
            }
        };
        (,, (Atom $ident:literal)) => { };
        (, (Atom $ident:ident)) => {
            Spanned {
                x: Sexp::Atom($ident),
                ..
            }
        };
        (,, (Atom $ident:ident)) => {
            let $ident = *$ident;
        };
        (, (List $ident:ident $($func:expr)?)) => {
            Spanned {
                x: Sexp::List($ident),
                ..
            }
        };
        (,, (List $ident:ident $($func:expr)?)) => {
            $(
                let $ident: Vec<_> = $ident.mapf($func)?;
            )?
        };
        (, ($ident:ident $($func:expr)?)) => {
            $ident
        };
        (,, ($ident:ident $($func:expr)?)) => {
            $( let $ident = $func(*$ident)?; )?
        };
        (, ($ident:ident @ .. $($func:expr)?)) => {
            $ident @ ..
        };
        (,, ($ident:ident @ .. $($func:expr)?)) => {
            $(
                let $ident: Vec<_> = $ident.mapf($func)?;
            )?
        };
    }

    macro_rules! options {
        ($options:expr, $($pat:pat => $block:block)*) => {
            for (opt, exprs) in parse_options(span!(), $options)?.x {
                match (*opt, exprs.as_slice()) {
                    $( $pat => $block )*
                    _ => { return err_!(opt.span, "unknown option {opt}"); }
                }
            }
        }
    }

    pub(super) fn parse_statement(x: SexpSpan) -> MResult<Spanned<Statement>> {
        register_span!(x.span);
        let (function_name, args) = x.call("statement")?;
        match *function_name {
            "set-option" => usage!("(set-option <name> <value>)", {
                pattern!(args, [(Atom name), (value parse_expr)]);
                Statement::SetOption { name, value }
            }),
            "sort" => usage!(
                "(sort <name> <:slotted>? | (<container sort> <argument sort>*))",
                {
                    pattern!(args,
                        [(Atom name)] => { Statement::Sort { name, primitive: None, slotted: false } }
                        [(Atom name), (Atom ":slotted")] => { Statement::Sort { name, primitive: None, slotted: true } }
                        [(Atom name), (List primitive)] => {
                            pattern!(primitive, [(Atom primitive), (args @ .. parse_expr)]);
                            Statement::Sort { name, primitive: Some((primitive, args)), slotted: false }
                        }
                    )
                }
            ),
            "extern-sort" => usage!(
                "(extern-sort <name> \"<rust::path::Type>\" <:repr-u32>?)",
                {
                    pattern!(args, [(Atom name), (String type_path), (options @ ..)]);
                    let mut repr_u32 = false;
                    options!(options,
                        (":repr-u32", []) => { repr_u32 = true; }
                    );
                    Statement::ExternSort {
                        name,
                        type_path,
                        repr_u32,
                    }
                }
            ),
            "extern-const" => usage!("(extern-const <name> <type> \"<rust_const_expr>\")", {
                pattern!(args, [(Atom name), (Atom ty), (String expr)]);
                Statement::ExternConst { name, ty, expr }
            }),
            "extern-context" => usage!("(extern-context \"<rust::path::Ctx>\")", {
                pattern!(args, [(String type_path)]);
                Statement::ExternContext { type_path }
            }),
            "no-budget" => usage!("(no-budget)", {
                pattern!(args, []);
                Statement::NoBudget
            }),
            "datatype" => usage!("(datatype name <:slotted>? <variant>*)", {
                pattern!(args,
                    [(Atom name), (Atom ":slotted"), (variants @ .. parse_variant)] => {
                        Statement::Datatype { name, slotted: true, variants }
                    }
                    [(Atom name), (variants @ .. parse_variant)] => {
                        Statement::Datatype { name, slotted: false, variants }
                    }
                )
            }),
            "datatype*" => usage!("(datatype* <datatypes>*)", {
                pattern!(args, [(datatypes @ ..parse_subvariant)]);
                Statement::Datatypes { datatypes }
            }),
            "function" => usage!(
                "(function <name> (<input sorts>*) <output sort> :merge <expr>)",
                "(function <name> (<input sorts>*) <output sort> :no-merge)",
                {
                    pattern!(args, [(Atom name), (List input (|x| x.atom("sort"))), (Atom output), (options @ ..)]);
                    let mut merge = None;
                    options!(options,
                        (":merge", [x]) => { merge = Some(parse_expr(*x)?); }
                        (":no-merge", []) => {}
                    );
                    Statement::Function {
                        name,
                        input,
                        output,
                        merge,
                    }
                }
            ),
            "analysis" => usage!(
                "(analysis <name> (<sort>) <output sort> :merge <expr> :on-insert ((<ctor> <make-fn>)*))",
                "(analysis <name> (<sort>) <output sort> :no-merge :on-insert ((<ctor> <make-fn>)*))",
                {
                    pattern!(args, [(Atom name), (List input (|x| x.atom("sort"))), (Atom output), (options @ ..)]);
                    let [sort] = input.as_slice() else {
                        return err!("analysis expects exactly one input sort");
                    };
                    let sort = *sort;
                    let mut merge = None;
                    let mut on_insert = Vec::new();
                    options!(options,
                        (":merge", [x]) => { merge = Some(parse_expr(*x)?); }
                        (":no-merge", []) => {}
                        (":on-insert", [x]) => {
                            let Sexp::List(pairs) = **x else {
                                return err_!(x.span, "expected list of (<ctor> <make-fn>) pairs for :on-insert");
                            };
                            for pair in pairs {
                                let Sexp::List(items) = **pair else {
                                    return err_!(pair.span, "expected (<ctor> <make-fn>) pair");
                                };
                                pattern!(items, [(Atom ctor), (Atom make_fn)]);
                                on_insert.push((ctor, make_fn));
                            }
                        }
                    );
                    Statement::Analysis {
                        name,
                        sort,
                        output,
                        merge,
                        on_insert,
                    }
                }
            ),
            "confluent" => usage!(
                "(confluent <sort> :analysis <analysis> :on-insert ((<ctor> <fn> -> id|<target-ctor>)*))",
                {
                    pattern!(args, [(Atom sort), (options @ ..)]);
                    let mut analysis = None;
                    let mut on_insert = Vec::new();
                    options!(options,
                        (":analysis", [x]) => { analysis = Some(x.atom("analysis")?); }
                        (":on-insert", [x]) => {
                            let Sexp::List(entries) = **x else {
                                return err_!(x.span, "expected list of (<ctor> <fn> -> id|<target-ctor>) entries for :on-insert");
                            };
                            for entry in entries {
                                let Sexp::List(items) = **entry else {
                                    return err_!(entry.span, "expected (<ctor> <fn> -> id|<target-ctor>) entry");
                                };
                                pattern!(items, [(Atom ctor), (Atom hook_fn), (Atom arrow), (Atom target)]);
                                if *arrow != "->" {
                                    return err_!(arrow.span, "expected `->` before confluent target");
                                }
                                let target_opt = if *target == "id" { None } else { Some(target) };
                                on_insert.push((ctor, hook_fn, target_opt));
                            }
                        }
                    );
                    let Some(analysis) = analysis else {
                        return err!("confluent requires `:analysis <name>`");
                    };
                    Statement::Confluent {
                        sort,
                        analysis,
                        on_insert,
                    }
                }
            ),
            "aggregate" => usage!(
                "(aggregate <name> ((<kvar> <KSort>)*) <ValSort>|(<ivar> <ISort>)|((<ivar> <ISort>)+) :from (<SrcRel> <col>*) :count | :sum <v> | :min <v> | :max <v> | (:top-k|:bottom-k) <N> :by <score>|(<score>+) (:min-score <M>)?)",
                {
                    pattern!(args, [(Atom name), (List raw_keys), (out_sexp), (options @ ..)]);
                    let mut keys = Vec::with_capacity(raw_keys.len());
                    for entry in *raw_keys {
                        let Sexp::List(pair) = **entry else {
                            return err_!(
                                entry.span,
                                "expected (<var> <Sort>) in aggregate key list"
                            );
                        };
                        pattern!(pair, [(Atom kvar), (Atom ksort)]);
                        keys.push((kvar, ksort));
                    }
                    let (out_items, out_sort) = match **out_sexp {
                        Sexp::Atom(sort) => (Vec::new(), Some(sort)),
                        Sexp::List(items) => {
                            if let [a, b] = items
                                && let (Sexp::Atom(ivar), Sexp::Atom(isort)) = (&**a, &**b)
                            {
                                (vec![(*ivar, *isort)], None)
                            } else if !items.is_empty()
                                && items.iter().all(|e| matches!(**e, Sexp::List(_)))
                            {
                                let mut parsed = Vec::with_capacity(items.len());
                                for entry in items {
                                    let Sexp::List(pair) = **entry else {
                                        unreachable!()
                                    };
                                    pattern!(pair, [(Atom ivar), (Atom isort)]);
                                    parsed.push((ivar, isort));
                                }
                                (parsed, None)
                            } else {
                                return err_!(
                                    out_sexp.span,
                                    "expected `<ValSort>`, `(<item_var> <ItemSort>)`, or `((<item_var> <ItemSort>)+)`"
                                );
                            }
                        }
                        _ => {
                            return err_!(
                                out_sexp.span,
                                "expected output sort or `(<item_var> <ItemSort>)`"
                            );
                        }
                    };
                    let mut from_spec: Option<(Str, Vec<Str>)> = None;
                    let mut op: Option<AggregateOp> = None;
                    let mut top_k: Option<(u64, bool)> = None;
                    let mut by_vars: Option<Vec<Str>> = None;
                    let mut min_score: Option<i64> = None;
                    options!(options,
                        (":from", [x]) => {
                            let Sexp::List(items) = **x else {
                                return err_!(x.span, "expected (<SrcRel> <var>*) for :from");
                            };
                            pattern!(items, [(Atom rel), (vars @ ..(|v| v.atom("column variable")))]);
                            from_spec = Some((rel, vars));
                        }
                        (":count", []) => {
                            op = Some(AggregateOp::Count);
                        }
                        (":sum", [x]) => {
                            op = Some(AggregateOp::Sum(x.atom("sum variable")?));
                        }
                        (":min", [x]) => {
                            op = Some(AggregateOp::Min(x.atom("min variable")?));
                        }
                        (":max", [x]) => {
                            op = Some(AggregateOp::Max(x.atom("max variable")?));
                        }
                        (":top-k", [x]) => {
                            let Sexp::Literal(lit) = **x else {
                                return err_!(x.span, "expected non-negative integer for :top-k");
                            };
                            let Literal::I64(n) = *lit else {
                                return err_!(x.span, "expected non-negative integer for :top-k");
                            };
                            let Ok(n) = u64::try_from(n) else {
                                return err_!(x.span, ":top-k must be non-negative");
                            };
                            top_k = Some((n, false));
                        }
                        (":bottom-k", [x]) => {
                            let Sexp::Literal(lit) = **x else {
                                return err_!(x.span, "expected non-negative integer for :bottom-k");
                            };
                            let Literal::I64(n) = *lit else {
                                return err_!(x.span, "expected non-negative integer for :bottom-k");
                            };
                            let Ok(n) = u64::try_from(n) else {
                                return err_!(x.span, ":bottom-k must be non-negative");
                            };
                            top_k = Some((n, true));
                        }
                        (":by", [x]) => {
                            match **x {
                                Sexp::Atom(v) => by_vars = Some(vec![v]),
                                Sexp::List(items) if !items.is_empty() => {
                                    let mut vs = Vec::with_capacity(items.len());
                                    for item in items {
                                        vs.push(item.atom("score variable")?);
                                    }
                                    by_vars = Some(vs);
                                }
                                _ => {
                                    return err_!(
                                        x.span,
                                        "expected `<score_var>` or `(<score_var>+)` for :by"
                                    );
                                }
                            }
                        }
                        (":min-score", [x]) => {
                            let Sexp::Literal(lit) = **x else {
                                return err_!(x.span, "expected integer for :min-score");
                            };
                            let Literal::I64(n) = *lit else {
                                return err_!(x.span, "expected integer for :min-score");
                            };
                            min_score = Some(n);
                        }
                    );
                    let Some((from_rel, from_vars)) = from_spec else {
                        return err!("aggregate requires `:from (<SrcRel> <var>*)`");
                    };
                    let final_op = if let Some((k, ascending)) = top_k {
                        if op.is_some() {
                            return err!(
                                "cannot combine `:top-k`/`:bottom-k` with `:count`/`:sum`/`:min`/`:max`"
                            );
                        }
                        let Some(by) = by_vars else {
                            return err!("`:top-k`/`:bottom-k` requires `:by <score_var>`");
                        };
                        if out_items.is_empty() {
                            return err!(
                                "`:top-k`/`:bottom-k` aggregate output must be `(<item_var> <ItemSort>)` or `((<item_var> <ItemSort>)+)`"
                            );
                        }
                        AggregateOp::TopK {
                            k,
                            by,
                            min_score,
                            ascending,
                        }
                    } else if let Some(scalar_op) = op {
                        if by_vars.is_some() || min_score.is_some() {
                            return err!(
                                "`:by` and `:min-score` are only valid with `:top-k`/`:bottom-k`"
                            );
                        }
                        if out_sort.is_none() {
                            return err!(
                                "scalar aggregate output must be `<ValSort>`, not `(<var> <Sort>)`"
                            );
                        }
                        scalar_op
                    } else {
                        return err!(
                            "aggregate requires one of `:count`, `:sum`, `:min`, `:max`, `:top-k`, or `:bottom-k`"
                        );
                    };
                    Statement::Aggregate {
                        name,
                        keys,
                        out_items,
                        out_sort,
                        from_rel,
                        from_vars,
                        op: final_op,
                    }
                }
            ),
            "best-enode" => usage!(
                "(best-enode <Sort> (:analysis <AnalysisRel>)? (:cost \"<rust_fn>\")?)",
                {
                    pattern!(args, [(Atom sort), (options @ ..)]);
                    let mut analysis: Option<Str> = None;
                    let mut cost_fn: Option<Str> = None;
                    options!(options,
                        (":analysis", [x]) => {
                            analysis = Some(x.atom("analysis relation")?);
                        }
                        (":cost", [x]) => {
                            let Sexp::Literal(lit) = **x else {
                                return err_!(x.span, "expected string literal for :cost");
                            };
                            let Literal::String(s) = *lit else {
                                return err_!(x.span, "expected string literal for :cost");
                            };
                            cost_fn = Some(Spanned::new(s, x.span));
                        }
                    );
                    Statement::BestEnode {
                        sort,
                        analysis,
                        cost_fn,
                    }
                }
            ),
            "custom-rule" => usage!(
                "(custom-rule \"<rust_fn>\" (:ruleset <name>)? (:triggers (<Rel>*))?)",
                {
                    pattern!(args, [(lit_fn), (options @ ..)]);
                    let Sexp::Literal(lit) = **lit_fn else {
                        return err_!(
                            lit_fn.span,
                            "expected string literal for custom-rule fn path"
                        );
                    };
                    let Literal::String(s) = *lit else {
                        return err_!(
                            lit_fn.span,
                            "expected string literal for custom-rule fn path"
                        );
                    };
                    let fn_path = Spanned::new(s, lit_fn.span);
                    let mut ruleset: Option<Str> = None;
                    let mut triggers: Vec<Str> = Vec::new();
                    options!(options,
                        (":ruleset", [x]) => {
                            ruleset = Some(x.atom("ruleset name")?);
                        }
                        (":triggers", [x]) => {
                            let Sexp::List(list) = **x else {
                                return err_!(x.span, "expected list of trigger relations");
                            };
                            for item in list {
                                triggers.push(item.atom("trigger relation")?);
                            }
                        }
                    );
                    Statement::CustomRule {
                        fn_path,
                        ruleset,
                        triggers,
                    }
                }
            ),
            "constructor" => usage!(
                "(constructor <name> (<input sort>*) <output sort>)",
                "(constructor <name> (<input sort>*) <output sort> :cost <cost>)",
                "(constructor <name> (<input sort>*) <output sort> :unextractable)",
                "(constructor <name> (<input sort>*) <output sort> :commutative)",
                {
                    pattern!(args, [(Atom name), (List raw_input), (Atom output), (options @ ..)]);
                    let (input, bound_slots) = parse_ctor_input_types(raw_input)?;
                    let mut cost = Some(1);
                    let mut commutative = false;
                    options!(options,
                        (":cost", [x]) => { cost = Some(x.uint("cost")?); }
                        (":unextractable", []) => { cost = None; }
                        (":commutative", []) => { commutative = true; }
                    );
                    Statement::Constructor {
                        name,
                        input,
                        bound_slots,
                        output,
                        cost,
                        commutative,
                    }
                }
            ),
            "relation" => usage!("(relation <name> (<input sort>*))", {
                pattern!(args, [(Atom name), (List input (|x| x.atom("sort")))]);
                Statement::Relation { name, input }
            }),
            "ruleset" => usage!("(ruleset <name> <:confluent>?)", {
                pattern!(args, [(Atom name), (options @ ..)]);
                let mut confluent = false;
                options!(options,
                    (":confluent", []) => { confluent = true; }
                );
                Statement::AddRuleSet { name, confluent }
            }),
            "unstable-combined-ruleset" => {
                usage!("(unstable-combined-ruleset <name> <child ruleset>*)", {
                    pattern!(args, [(Atom name), (subrulesets @ ..(|x| x.atom("child ruleset")))]);
                    Statement::UnstableCombinedRuleset(name, subrulesets)
                })
            }
            "rule" => usage!(
                "(rule (<fact>*) (<action>*) <option>*) where option = :ruleset <name>, :name <name>",
                {
                    pattern!(args, [(List facts parse_fact), (List actions parse_action), (options @ ..)]);
                    let mut ruleset = None;
                    let mut name = None;
                    options!(options,
                        (":ruleset", [x]) => { ruleset = Some(x.atom("ruleset")?); }
                        (":name", [x]) => { name = Some(x.str("name")?); }
                    );
                    Statement::Rule {
                        name,
                        ruleset,
                        rule: Rule { facts, actions },
                    }
                }
            ),
            "rewrite" => usage!(
                "(rewrite <from expr> <to expr> <option>*) where option = :ruleset <name> :subsume, :when (<cond>*)",
                {
                    pattern!(args, [(lhs parse_expr), (rhs parse_expr), (options @ ..)]);
                    let mut conditions = vec![];
                    let mut subsume = false;
                    let mut ruleset = None;
                    options!(options,
                        (":ruleset", [x]) => { ruleset = Some(x.atom("ruleset")?); }
                        (":subsume", []) => { subsume = true; }
                        (":when", conds) => {
                            pattern!(conds, [(List conds parse_fact)]);
                            conditions.extend(conds);
                        }
                    );
                    let rewrite = Rewrite {
                        lhs,
                        rhs,
                        conditions,
                    };

                    Statement::Rewrite {
                        ruleset,
                        rewrite,
                        subsume,
                    }
                }
            ),
            "birewrite" => usage!(
                "(birewrite <from/to expr> <from/to expr> <option>*) where option = :ruleset <name>, :when <cond>*",
                {
                    pattern!(args, [(lhs parse_expr), (rhs parse_expr), (options @ ..)]);
                    let mut conditions = vec![];
                    let mut ruleset = None;
                    options!(options,
                        (":ruleset", [x]) => { ruleset = Some(x.atom("ruleset")?); }
                        (":when", conds) => {
                            pattern!(conds, [(List conds parse_fact)]);
                            conditions.extend(conds);
                        }
                    );
                    let rewrite = Rewrite {
                        lhs,
                        rhs,
                        conditions,
                    };
                    Statement::BiRewrite { ruleset, rewrite }
                }
            ),
            "run" => usage!("(run <ruleset>? <repeat> <:until (<fact>*)>?", {
                let schedule = parse_run(span!(), args)?;
                Statement::RunSchedule(schedule)
            }),
            "run-schedule" => usage!("(run-schedule <schedule>*)", {
                let schedules: Vec<_> = args.mapf(parse_schedule)?;
                Statement::RunSchedule(spanned!(Schedule::Sequence(schedules)))
            }),
            "schedule" => usage!("(schedule <name> <schedule>+)", {
                pattern!(args, [(Atom name), (schedules @ ..parse_schedule)]);
                if schedules.is_empty() {
                    return err!("schedule requires at least one sub-schedule");
                }
                let schedule = if schedules.len() == 1 {
                    schedules.into_iter().next().unwrap()
                } else {
                    spanned!(Schedule::Sequence(schedules))
                };
                Statement::NamedSchedule { name, schedule }
            }),
            "simplify" => usage!("(simplify <schedule> <expr>)", {
                pattern!(args, [(schedule parse_schedule), (expr parse_expr)]);
                Statement::Simplify { expr, schedule }
            }),
            "query-extract" => usage!("(query-extract <:variants <uint>>? <expr>)", {
                pattern!(args,
                    [(Atom ":variants"), (Uint count), (expr parse_expr)] => {
                        Statement::QueryExtract { variants: *count, expr }
                    }
                    [(expr parse_expr)] => {
                        Statement::QueryExtract { variants: 1, expr }
                    }
                )
            }),
            "check" => usage!("(check <fact>*)", {
                pattern!(args, [(facts @ ..parse_fact)]);
                Statement::Check(facts)
            }),
            "push" => usage!("(push <count>?)", {
                pattern!(args,
                    [(Uint count)] => {Statement::Push(*count)}
                    [] => {Statement::Push(1)}
                )
            }),
            "pop" => usage!("(pop <count>?)", {
                pattern!(args,
                    [(Uint count)] => {Statement::Pop(*count)}
                    [] => {Statement::Pop(1)}
                )
            }),
            "print-stats" => usage!("(print-stats)", { Statement::PrintOverallStatistics }),
            "print-function" => usage!("(print-function <table name> <number of rows>)", {
                pattern!(args, [(Atom table_name), (Uint rows)]);
                Statement::PrintFunction(table_name, *rows)
            }),
            "print-size" => usage!("(print-size <table name>?)", {
                pattern!(args,
                     [(Atom table)] => { Statement::PrintSize(Some(table)) }
                     [] => { Statement::PrintSize(None) }
                )
            }),
            "input" => usage!("(input <table name> \"<file name>\")", {
                pattern!(args, [(Atom table), (String file)]);
                Statement::Input { table, file }
            }),
            "output" => usage!("(output \"<file name>\" <expr>)", {
                pattern!(args, [(String file), (exprs @ ..)]);
                let exprs = exprs.mapf(parse_expr)?;
                Statement::Output { file, exprs }
            }),
            "include" => usage!("(include \"<file name>\"", {
                pattern!(args, [(String filename)]);
                Statement::Include(filename)
            }),
            "fail" => usage!("(fail <command>)", {
                pattern!(args, [(statement parse_statement)]);
                Statement::Fail(Box::new(statement))
            }),
            _ => {
                let action = parse_action(x)?;
                Ok(spanned!(Statement::Action(action)))
            }
        }
    }
    fn parse_action(x: SexpSpan) -> MResult<Spanned<Action>> {
        register_span!(x.span);
        let (function_name, args) = x.call("action")?;
        match *function_name {
            "let" => usage!("(let <name> <expr>)", {
                pattern!(args, [(Atom name), (expr parse_expr)]);
                Action::Let { name, expr }
            }),
            "set" => usage!("(set (<table name> <expr>*) <expr>)", {
                pattern!(args, [(List table_expr), (result parse_expr)]);
                pattern!(table_expr, [(Atom table), (args @ .. parse_expr)]);

                Action::Set {
                    table,
                    args,
                    result,
                }
            }),
            "delete" => usage!("(delete (<table name> <expr>*))", {
                pattern!(args, [(List args)]);
                pattern!(args, [(Atom table), (args @ .. parse_expr)]);
                Action::Change {
                    table,
                    args,
                    change: Change::Delete,
                }
            }),
            "subsume" => usage!("(subsume (<table name> <expr>*))", {
                pattern!(args, [(List args)]);
                pattern!(args, [(Atom table), (args @ .. parse_expr)]);
                Action::Change {
                    table,
                    args,
                    change: Change::Subsume,
                }
            }),
            "union" => usage!("(union <expr> <expr>)", {
                pattern!(args, [(lhs parse_expr), (rhs parse_expr)]);
                Action::Union { lhs, rhs }
            }),
            "panic" => usage!("(panic \"<message\")", {
                pattern!(args, [(String message)]);
                Action::Panic { message }
            }),
            "extract" => usage!("(extract <expr> <num variants>?)", {
                // extract as an action?
                pattern!(args,
                    [(expr parse_expr), (Uint variants)] => { Action::Extract { expr, variants: *variants } }
                    [(expr parse_expr)] => { Action::Extract { expr, variants: 1 } }
                )
            }),
            "define" => usage!("(define <expr>)", {
                pattern!(args, [(expr parse_expr)]);
                Action::Expr(expr)
            }),
            _ => usage!("(<expr>)", {
                let expr = parse_expr(x)?;
                Action::Expr(expr)
            }),
        }
    }
    fn parse_expr(x: SexpSpan) -> MResult<Spanned<Expr>> {
        register_span!(x.span);
        Ok(spanned!(match *x {
            Sexp::Literal(literal) => Expr::Literal(literal),
            Sexp::Atom(atom) => Expr::Var(atom),
            Sexp::List(list) => {
                if let [first, second, rest @ ..] = list
                    && let (Sexp::Atom(function_name), Sexp::Atom(flag)) = (&**first, &**second)
                    && **flag == ":best"
                {
                    let args = rest.mapf(parse_expr)?;
                    Expr::BestCall(*function_name, args)
                } else {
                    pattern!(list,
                        [(Atom function_name), (args @ .. parse_expr)] => { Expr::Call(function_name, args) }
                        [] => { Expr::Literal(spanned!(Literal::Unit)) }
                    )
                }
            }
        }))
    }
    fn parse_options(
        span: Option<QSpan>,
        x: &[SexpSpan],
    ) -> MResult<Spanned<Vec<(Str, Vec<SexpSpan>)>>> {
        register_span!(span);
        usage!("<:<option> <argument>*>*", {
            let mut res: Vec<(Str, Vec<SexpSpan>)> = vec![];
            for x in x {
                match **x {
                    Sexp::Atom(x) if x.starts_with(':') => {
                        res.push((x, vec![]));
                    }
                    _ => {
                        let Some(last) = res.last_mut() else {
                            return err!("syntax error");
                        };
                        last.1.push(*x);
                    }
                }
            }
            res
        })
    }
    fn parse_fact(x: SexpSpan) -> MResult<Spanned<Fact>> {
        register_span!(x.span);
        let (function_name, args) = x.call("fact")?;

        match *function_name {
            "=" => {
                usage!("(= <expr> <expr>)", {
                    pattern!(args, [(lhs parse_expr), (rhs parse_expr)]);
                    Fact::Eq(lhs, rhs)
                })
            }
            "forall" => {
                usage!("(forall <expr>)", {
                    pattern!(args, [(e parse_expr)]);
                    Fact::Expr(e)
                })
            }
            "any-of" => {
                usage!("(any-of (<fact>*)+)", {
                    if args.is_empty() {
                        return err!("any-of requires at least one branch");
                    }
                    let branches = args.mapf(|branch| {
                        let Sexp::List(list) = *branch else {
                            return err_!(branch.span, "expected list of facts in any-of branch");
                        };
                        list.mapf(parse_fact)
                    })?;
                    Fact::AnyOf(branches)
                })
            }
            _ => {
                usage!("(<expr>)", { Fact::Expr(parse_expr(x)?) })
            }
        }
    }
    fn parse_ctor_input_types(items: &[SexpSpan]) -> MResult<(Vec<Str>, Vec<usize>)> {
        let mut types = Vec::with_capacity(items.len());
        let mut bound_slots = Vec::new();
        for (idx, item) in items.iter().enumerate() {
            match **item {
                Sexp::Atom(a) if *a == "BindSlot" => {
                    types.push(Spanned::new("Slot", a.span));
                    bound_slots.push(idx);
                }
                Sexp::Atom(a) => {
                    types.push(a);
                }
                Sexp::List(list) => {
                    if let [first, second] = list
                        && let Sexp::Atom(kw) = **first
                        && *kw == "bind"
                        && let Sexp::Atom(sort) = **second
                        && *sort == "Slot"
                    {
                        types.push(sort);
                        bound_slots.push(idx);
                    } else {
                        return err_!(
                            item.span,
                            "expected sort name, `BindSlot`, or `(bind Slot)`"
                        );
                    }
                }
                Sexp::Literal(_) => {
                    return err_!(item.span, "expected sort name");
                }
            }
        }
        Ok((types, bound_slots))
    }
    fn parse_variant(x: SexpSpan) -> MResult<Spanned<Variant>> {
        register_span!(x.span);
        usage!(
            "(<name> <args>* <:cost <cost>>? <:unextractable>? <:commutative>?)",
            {
                let (name, tail) = x.call("variant")?;
                let opt_start = tail
                    .iter()
                    .position(|s| matches!(**s, Sexp::Atom(a) if a.starts_with(':')))
                    .unwrap_or(tail.len());
                let (types, bound_slots) = parse_ctor_input_types(&tail[..opt_start])?;
                let mut cost = Some(1);
                let mut commutative = false;
                options!(&tail[opt_start..],
                    (":cost", [c]) => { cost = Some(c.uint("cost")?); }
                    (":unextractable", []) => { cost = None; }
                    (":commutative", []) => { commutative = true; }
                );
                Variant {
                    name,
                    types,
                    bound_slots,
                    cost,
                    commutative,
                }
            }
        )
    }
    fn parse_subvariant(x: SexpSpan) -> MResult<Spanned<(Str, SubDatatypes)>> {
        register_span!(x.span);
        let (function_name, args) = x.call("datatype")?;

        match *function_name {
            "sort" => {
                usage!("(sort <name> (<container sort> <argument sort>*))", {
                    pattern!(args,
                        [(Atom name), (List primitive)] => {
                            pattern!(primitive, [(Atom primitive), (args @ .. parse_expr)]);
                            (name, SubDatatypes::NewSort(primitive, args))
                        }
                    )
                })
            }
            _ => {
                pattern!(args,
                    [(Atom ":slotted"), (variants @ ..parse_variant)] => {
                        Ok(spanned!((function_name, SubDatatypes::Variants { slotted: true, variants })))
                    }
                    [(variants @ ..parse_variant)] => {
                        Ok(spanned!((function_name, SubDatatypes::Variants { slotted: false, variants })))
                    }
                )
            }
        }
    }
    fn parse_schedule(x: SexpSpan) -> MResult<Spanned<Schedule>> {
        register_span!(x.span);
        usage!(
            "(saturate <schedule>*)",
            "(seq <schedule>*)",
            "(repeat <count> <schedule>*)",
            "(run <ruleset>? <count>? <:until <facts>*>?)",
            "<ruleset>",
            {
                if let Sexp::Atom(ruleset) = *x {
                    Schedule::Run(RunConfig {
                        ruleset: Some(ruleset),
                        until: None,
                    })
                } else {
                    let (function_name, args) = x.call("schedule")?;
                    match *function_name {
                        "saturate" => {
                            usage!("(saturate <schedule>*)", {
                                pattern!(args, [(schedules @ ..parse_schedule)]);
                                Schedule::Saturate(Box::new(Schedule::Sequence(schedules)))
                            })?
                            .x
                        }
                        "seq" => {
                            usage!("(seq <schedule>*)", {
                                pattern!(args, [(schedules @ ..parse_schedule)]);
                                Schedule::Sequence(schedules)
                            })?
                            .x
                        }
                        "repeat" => {
                            usage!("(repeat <count> <schedule>*)", {
                                pattern!(args, [(Uint count), (schedules @ .. parse_schedule)]);
                                Schedule::Repeat(*count, Box::new(Schedule::Sequence(schedules)))
                            })?
                            .x
                        }
                        "run" => {
                            usage!("(run <ruleset>? <count> <:until <facts>*>?)", {
                                parse_run(span!(), args)?.x
                            })?
                            .x
                        }
                        "clear" => {
                            usage!("(clear <relation>+)", {
                                if args.is_empty() {
                                    return err!("clear requires at least one relation name");
                                }
                                let mut rels = Vec::with_capacity(args.len());
                                for arg in args {
                                    match **arg {
                                        Sexp::Atom(name) => rels.push(name),
                                        _ => return err_!(arg.span, "expected relation name"),
                                    }
                                }
                                Schedule::Clear(rels)
                            })?
                            .x
                        }
                        _ => return err!("syntax error"),
                    }
                }
            }
        )
    }
    fn parse_run(span: Option<QSpan>, args: &[SexpSpan]) -> MResult<Spanned<Schedule>> {
        register_span!(span);
        let schedule = pattern!(args,
            [(Atom ruleset), (Uint repeat), (Atom ":until"), (until @ .. parse_fact)] => {
                Schedule::Repeat(*repeat, Box::new(Schedule::Run(RunConfig { ruleset: Some(ruleset), until: Some(until) })))
            }
            [                (Uint repeat), (Atom ":until"), (until @ .. parse_fact)] => {
                Schedule::Repeat(*repeat, Box::new(Schedule::Run(RunConfig { ruleset: None, until: Some(until) })))
            }
            [(Atom ruleset),                (Atom ":until"), (until @ .. parse_fact)] => {
                Schedule::Run(RunConfig { ruleset: Some(ruleset), until: Some(until) })
            }
            [                               (Atom ":until"), (until @ .. parse_fact)] => {
                Schedule::Run(RunConfig { ruleset: None, until: Some(until) })
            }
            [(Atom ruleset), (Uint repeat)                                          ] => {
                Schedule::Repeat(*repeat, Box::new(Schedule::Run(RunConfig { ruleset: Some(ruleset), until: None })))
            }
            [                (Uint repeat)                                          ] => {
                Schedule::Repeat(*repeat, Box::new(Schedule::Run(RunConfig { ruleset: None, until: None })))
            }
            [(Atom ruleset)                                                         ] => {
                Schedule::Run(RunConfig { ruleset: Some(ruleset), until: None })
            }
            [                                                                       ] => {
                Schedule::Run(RunConfig { ruleset: None, until: None })
            }
        );
        Ok(spanned!(schedule))
    }
}
use parse::parse_statement;

mod roundtrip {
    use super::*;
    fn comma<A: IntoIterator<Item = B>, B: Display>(x: A) -> String {
        x.into_iter().map(|x| x.to_string()).join(" ")
    }
    impl Display for Program {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            let s = self
                .statements
                .iter()
                .map(std::string::ToString::to_string)
                .join("\n");
            s.fmt(f)
        }
    }
    impl Display for Expr {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match self {
                Expr::Literal(x) => x.fmt(f),
                Expr::Var(x) => x.fmt(f),
                Expr::Call(x, args) => {
                    let args = comma(args);
                    write!(f, "({x} {args})")
                }
                Expr::BestCall(x, args) => {
                    let args = comma(args);
                    write!(f, "({x} :best {args})")
                }
            }
        }
    }
    impl Display for Action {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match self {
                Action::Let { name, expr } => write!(f, "(let {name} {expr})"),
                Action::Set {
                    table,
                    args,
                    result,
                } => {
                    let args = comma(args);
                    write!(f, "(set ({table} {args}) {result})")
                }
                Action::Panic { message } => write!(f, "(panic {message:?})"),
                Action::Union { lhs, rhs } => write!(f, "(union {lhs} {rhs})"),
                Action::Expr(expr) => expr.fmt(f),
                Action::Change {
                    table,
                    args,
                    change,
                } => {
                    let args = comma(args);
                    match change {
                        Change::Delete => write!(f, "(delete ({table} {args}))"),
                        Change::Subsume => write!(f, "(subsume ({table} {args}))"),
                    }
                }
                Action::Extract { expr, variants } => {
                    write!(f, "(extract {expr} {variants})")
                }
            }
        }
    }
    impl Display for Statement {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match self {
                Statement::SetOption { name, value } => write!(f, "(set-option {name} {value})"),
                Statement::Sort {
                    name,
                    primitive: _,
                    slotted,
                } => {
                    if *slotted {
                        write!(f, "(sort {name} :slotted)")
                    } else {
                        write!(f, "(sort {name})")
                    }
                }
                Statement::ExternSort {
                    name,
                    type_path,
                    repr_u32,
                } => {
                    if *repr_u32 {
                        write!(f, "(extern-sort {name} \"{type_path}\" :repr-u32)")
                    } else {
                        write!(f, "(extern-sort {name} \"{type_path}\")")
                    }
                }
                Statement::ExternConst { name, ty, expr } => {
                    write!(f, "(extern-const {name} {ty} \"{expr}\")")
                }
                Statement::ExternContext { type_path } => {
                    write!(f, "(extern-context \"{type_path}\")")
                }
                Statement::NoBudget => write!(f, "(no-budget)"),
                Statement::Datatype {
                    name,
                    slotted,
                    variants,
                } => {
                    let variants = comma(variants);
                    if *slotted {
                        write!(f, "(datatype {name} :slotted {variants})")
                    } else {
                        write!(f, "(datatype {name} {variants})")
                    }
                }
                Statement::Datatypes { datatypes: _ } => {
                    panic!();
                }
                Statement::Constructor {
                    name,
                    input,
                    bound_slots: _,
                    output,
                    cost: _,
                    commutative,
                } => {
                    let input = comma(input);
                    if *commutative {
                        write!(f, "(constructor {name} ({input}) {output} :commutative)")
                    } else {
                        write!(f, "(constructor {name} ({input}) {output})")
                    }
                }
                Statement::Relation { name, input } => {
                    let input = comma(input);
                    write!(f, "(relation {name} ({input}))")
                }
                Statement::Function {
                    name,
                    input,
                    output,
                    merge,
                } => {
                    let merge = match merge {
                        Some(expr) => {
                            format!(":merge {expr}")
                        }
                        None => ":no-merge".to_string(),
                    };
                    let input = comma(input);
                    write!(f, "(function {name} ({input}) {output} {merge})")
                }
                Statement::Analysis {
                    name,
                    sort,
                    output,
                    merge,
                    on_insert,
                } => {
                    let merge = match merge {
                        Some(expr) => format!(":merge {expr}"),
                        None => ":no-merge".to_string(),
                    };
                    let hooks = on_insert
                        .iter()
                        .map(|(ctor, make_fn)| format!("({ctor} {make_fn})"))
                        .join(" ");
                    write!(
                        f,
                        "(analysis {name} ({sort}) {output} {merge} :on-insert ({hooks}))"
                    )
                }
                Statement::Confluent {
                    sort,
                    analysis,
                    on_insert,
                } => {
                    let hooks = on_insert
                        .iter()
                        .map(|(ctor, hook_fn, target)| match target {
                            Some(t) => format!("({ctor} {hook_fn} -> {t})"),
                            None => format!("({ctor} {hook_fn} -> id)"),
                        })
                        .join(" ");
                    write!(
                        f,
                        "(confluent {sort} :analysis {analysis} :on-insert ({hooks}))"
                    )
                }
                Statement::Aggregate {
                    name,
                    keys,
                    out_items,
                    out_sort,
                    from_rel,
                    from_vars,
                    op,
                } => {
                    let keys_s = keys.iter().map(|(v, s)| format!("({v} {s})")).join(" ");
                    let out_s = if let Some(s) = out_sort {
                        format!("{s}")
                    } else if out_items.len() == 1 {
                        format!("({} {})", out_items[0].0, out_items[0].1)
                    } else {
                        format!(
                            "({})",
                            out_items
                                .iter()
                                .map(|(v, s)| format!("({v} {s})"))
                                .join(" ")
                        )
                    };
                    let from_s = from_vars.iter().join(" ");
                    let op_s = match op {
                        AggregateOp::Count => ":count".to_owned(),
                        AggregateOp::Sum(v) => format!(":sum {v}"),
                        AggregateOp::Min(v) => format!(":min {v}"),
                        AggregateOp::Max(v) => format!(":max {v}"),
                        AggregateOp::TopK {
                            k,
                            by,
                            min_score,
                            ascending,
                        } => {
                            let kw = if *ascending { ":bottom-k" } else { ":top-k" };
                            let by_s = if by.len() == 1 {
                                format!("{}", by[0])
                            } else {
                                format!("({})", by.iter().join(" "))
                            };
                            match min_score {
                                Some(m) => format!("{kw} {k} :by {by_s} :min-score {m}"),
                                None => format!("{kw} {k} :by {by_s}"),
                            }
                        }
                    };
                    write!(
                        f,
                        "(aggregate {name} ({keys_s}) {out_s} :from ({from_rel} {from_s}) {op_s})"
                    )
                }
                Statement::BestEnode {
                    sort,
                    analysis,
                    cost_fn,
                } => {
                    write!(f, "(best-enode {sort}")?;
                    if let Some(a) = analysis {
                        write!(f, " :analysis {a}")?;
                    }
                    if let Some(c) = cost_fn {
                        write!(f, " :cost {c:?}")?;
                    }
                    write!(f, ")")
                }
                Statement::CustomRule {
                    fn_path,
                    ruleset,
                    triggers,
                } => {
                    write!(f, "(custom-rule {fn_path:?}")?;
                    if let Some(rs) = ruleset {
                        write!(f, " :ruleset {rs}")?;
                    }
                    if !triggers.is_empty() {
                        let trigs = comma(triggers);
                        write!(f, " :triggers ({trigs})")?;
                    }
                    write!(f, ")")
                }
                Statement::AddRuleSet { name, confluent } => {
                    if *confluent {
                        write!(f, "(ruleset {name:?} :confluent)")
                    } else {
                        write!(f, "(ruleset {name:?})")
                    }
                }
                Statement::UnstableCombinedRuleset(spanned, vec) => {
                    let vec = comma(vec);
                    write!(f, "(unstable-combined-ruleset {spanned} {vec})")
                }
                Statement::Rule {
                    name: _,
                    ruleset: _,
                    rule,
                } => {
                    let Rule { facts, actions } = rule;
                    let facts = comma(facts);
                    let actions = comma(actions);
                    write!(f, "(rule ({facts}) ({actions}))")
                }
                Statement::Rewrite {
                    ruleset: _,
                    rewrite,
                    subsume: _,
                } => {
                    let Rewrite {
                        lhs,
                        rhs,
                        conditions: _,
                    } = rewrite;
                    write!(f, "(rewrite {lhs} {rhs})")
                }
                Statement::BiRewrite {
                    ruleset: _,
                    rewrite,
                } => {
                    let Rewrite {
                        lhs,
                        rhs,
                        conditions: _,
                    } = rewrite;
                    write!(f, "(birewrite {lhs} {rhs})")
                }
                Statement::Action(x) => x.fmt(f),
                Statement::RunSchedule(x) => x.fmt(f),
                Statement::NamedSchedule { name, schedule } => {
                    write!(f, "(schedule {name} {schedule})")
                }
                Statement::PrintOverallStatistics => write!(f, "(print-stats)"),
                Statement::Simplify { expr, schedule } => write!(f, "(simplify {schedule} {expr})"),

                Statement::QueryExtract { variants, expr } => {
                    write!(f, "(query-extract :variants {variants} {expr})")
                }
                Statement::Check(facts) => {
                    let facts = comma(facts);
                    write!(f, "(check {facts})")
                }
                Statement::PrintFunction(name, rows) => write!(f, "(print-function {name} {rows})"),
                Statement::PrintSize(name) => {
                    let name = name.map(|x| *x).unwrap_or("");
                    write!(f, "(print-size {name})")
                }
                Statement::Input { table, file } => write!(f, "(input {table} {file:?})"),
                Statement::Output { file, exprs } => {
                    let exprs = comma(exprs);
                    write!(f, "(output {file:?} {exprs})")
                }
                Statement::Push(count) => write!(f, "(push {count})"),
                Statement::Pop(count) => write!(f, "(pop {count})"),
                Statement::Fail(stmt) => write!(f, "(fail {stmt})"),
                Statement::Include(path) => write!(f, "(include {path:?})"),
            }
        }
    }
    impl Display for Variant {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            let Variant {
                name,
                types,
                bound_slots: _,
                cost: _,
                commutative,
            } = self;
            let types = comma(types);
            if *commutative {
                write!(f, "({name} {types} :commutative)")
            } else {
                write!(f, "({name} {types})")
            }
        }
    }
    impl Display for Fact {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match self {
                Fact::Eq(e1, e2) => write!(f, "(= {e1} {e2})"),
                Fact::Expr(e) => e.fmt(f),
                Fact::AnyOf(branches) => {
                    let bs = branches.iter().map(|b| format!("({})", comma(b))).join(" ");
                    write!(f, "(any-of {bs})")
                }
            }
        }
    }
    impl Display for Schedule {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match self {
                Schedule::Saturate(schedule) => write!(f, "(saturate {schedule})"),
                Schedule::Repeat(n, schedule) => write!(f, "(repeat {n} {schedule})"),
                Schedule::Run(run_config) => {
                    let RunConfig { ruleset, until } = run_config;
                    let ruleset = ruleset.map(|x| *x).unwrap_or("");
                    let _: &Option<Vec<Spanned<Fact>>> = until;
                    write!(f, "(run {ruleset})")
                }
                Schedule::Sequence(x) => match x.as_slice() {
                    [x] => x.fmt(f),
                    [] => panic!(),
                    _ => {
                        let x = comma(x);
                        write!(f, "(seq {x})")
                    }
                },
                Schedule::Clear(rels) => {
                    let x = comma(rels);
                    write!(f, "(clear {x})")
                }
            }
        }
    }
}

thread_local! {
    static RNG: RefCell<oorandom::Rand64> = RefCell::new(oorandom::Rand64::new({
        let mut bytes = [0_u8; 16];
        getrandom::fill(&mut bytes).expect("seeding rng");
        u128::from_le_bytes(bytes)
    }));
}
mod shrink {
    use super::{
        Action, Expr, Fact, Program, RNG, Rewrite, Rule, Schedule, Spanned, Statement, Variant,
    };
    type It<T> = Box<dyn Iterator<Item = T>>;
    pub(crate) trait Shrink: Eq + Ord + Clone + 'static {
        #[deprecated = "use shrink"]
        fn impl_shrink(&self) -> Box<dyn Iterator<Item = Self>>;

        // writing bad shrink impls is easier and this just makes sure that the shrinks are unique and
        // distinct from self.
        fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
            let this = self.clone();
            #[allow(deprecated)]
            let mut iter = self.impl_shrink();
            use std::collections::BTreeSet;
            let mut dedup = BTreeSet::new();
            Box::new(std::iter::from_fn(move || {
                #[allow(clippy::while_let_on_iterator)]
                while let Some(nxt) = iter.next() {
                    if dedup.insert(nxt.clone()) && nxt != this {
                        return Some(nxt);
                    }
                }
                None
            }))
        }
    }

    pub(crate) trait ShuffleExt<T>: Iterator<Item = T> + Sized + 'static {
        fn chain_rand(self, other: impl Iterator<Item = T> + 'static) -> impl Iterator<Item = T> {
            let mut lhs: Box<dyn Iterator<Item = T>> = Box::new(self);
            let mut rhs: Box<dyn Iterator<Item = T>> = Box::new(other);
            std::iter::from_fn(move || {
                if RNG.with_borrow_mut(|rng| rng.rand_u64() & 1 == 0) {
                    std::mem::swap(&mut lhs, &mut rhs);
                }
                lhs.next().or_else(|| rhs.next())
            })
        }
        fn shuffle(self) -> impl Iterator<Item = T> {
            let mut elems: Vec<_> = self.collect();
            // Shuffle
            if !elems.is_empty() {
                RNG.with_borrow_mut(|rng| {
                    let n = elems.len() as u64;
                    for i in 0..(n - 1) {
                        elems.swap(i as usize, rng.rand_range(i..n) as usize);
                    }
                });
            }
            elems.into_iter()
        }
    }
    impl<T, X: Iterator<Item = T> + Sized + 'static> ShuffleExt<T> for X {}

    impl<T: Shrink + Clone + 'static> Shrink for Vec<T> {
        fn impl_shrink(&self) -> It<Self> {
            let d = self.clone();
            let n = d.len();
            let remove_one: It<Self> = Box::new((0..n).shuffle().map(move |i| {
                let mut d = d.clone();
                d.remove(i);
                d
            }));
            let d = self.clone();
            let shrink_one: It<Self> = Box::new((0..n).shuffle().flat_map(move |i| {
                let d = d.clone();
                d[i].shrink().map(move |e| {
                    let mut d = d.clone();
                    d[i] = e;
                    d
                })
            }));
            Box::new(remove_one.chain_rand(shrink_one))
        }
    }
    impl Shrink for Program {
        fn impl_shrink(&self) -> It<Self> {
            Box::new(self.statements.shrink().map(|x| Program { statements: x }))
        }
    }
    impl<T: Shrink> Shrink for Spanned<T> {
        fn impl_shrink(&self) -> It<Self> {
            let span = self.span;
            Box::new(self.x.shrink().map(move |x| Spanned::new(x, span)))
        }
    }
    impl Shrink for Expr {
        fn impl_shrink(&self) -> It<Self> {
            let none = Box::new(None.into_iter());
            match self {
                Expr::Literal(_) => none,
                Expr::Var(_) => none,
                Expr::Call(name, args) => Box::new(
                    args.clone()
                        .into_iter()
                        .chain_rand(args.shrink().flatten())
                        .map(move |x| x.x.clone())
                        .chain_rand({
                            let name = *name;
                            args.shrink().map(move |args| Expr::Call(name, args))
                        }),
                ),
                Expr::BestCall(name, args) => Box::new(
                    args.clone()
                        .into_iter()
                        .chain_rand(args.shrink().flatten())
                        .map(move |x| x.x.clone())
                        .chain_rand({
                            let name = *name;
                            args.shrink().map(move |args| Expr::BestCall(name, args))
                        }),
                ),
            }
        }
    }
    impl Shrink for Statement {
        fn impl_shrink(&self) -> It<Self> {
            let none = Box::new(None.into_iter());
            match self {
                Statement::SetOption { name: _, value: _ } => none,
                Statement::Sort {
                    name: _,
                    primitive: _,
                    slotted: _,
                }
                | Statement::ExternSort {
                    name: _,
                    type_path: _,
                    repr_u32: _,
                }
                | Statement::ExternConst {
                    name: _,
                    ty: _,
                    expr: _,
                }
                | Statement::ExternContext { type_path: _ }
                | Statement::NoBudget => none,
                Statement::Datatype {
                    name,
                    slotted,
                    variants,
                } => {
                    let name = *name;
                    let slotted = *slotted;
                    Box::new(
                        variants
                            .clone()
                            .shrink()
                            .map(move |variants| Statement::Datatype {
                                name,
                                slotted,
                                variants,
                            }),
                    )
                }
                Statement::Datatypes { datatypes: _ } => none,
                Statement::Constructor {
                    name: _,
                    input: _,
                    bound_slots: _,
                    output: _,
                    cost: _,
                    commutative: _,
                } => none,
                Statement::Relation { name: _, input: _ } => none,
                Statement::Function {
                    name: _,
                    input: _,
                    output: _,
                    merge: _,
                }
                | Statement::Analysis {
                    name: _,
                    sort: _,
                    output: _,
                    merge: _,
                    on_insert: _,
                }
                | Statement::Confluent {
                    sort: _,
                    analysis: _,
                    on_insert: _,
                }
                | Statement::Aggregate { .. }
                | Statement::BestEnode { .. }
                | Statement::CustomRule { .. } => none,
                Statement::AddRuleSet { .. } => none,
                Statement::UnstableCombinedRuleset(_name, _vec) => none,
                Statement::Rule {
                    name,
                    ruleset,
                    rule,
                } => {
                    let name = *name;
                    let ruleset = *ruleset;
                    Box::new(rule.shrink().map(move |rule| Statement::Rule {
                        name,
                        ruleset,
                        rule,
                    }))
                }
                Statement::Rewrite {
                    ruleset,
                    rewrite,
                    subsume,
                } => {
                    let ruleset = *ruleset;
                    let subsume = *subsume;
                    Box::new(rewrite.shrink().map(move |rewrite| Statement::Rewrite {
                        ruleset,
                        rewrite,
                        subsume,
                    }))
                }
                Statement::BiRewrite { ruleset, rewrite } => {
                    let ruleset = *ruleset;
                    Box::new(
                        rewrite
                            .shrink()
                            .map(move |rewrite| Statement::BiRewrite { ruleset, rewrite }),
                    )
                }
                Statement::Action(action) => Box::new(action.shrink().map(Statement::Action)),
                Statement::RunSchedule(schedule) => {
                    Box::new(schedule.shrink().map(Statement::RunSchedule))
                }
                Statement::NamedSchedule { .. } => none,
                Statement::PrintOverallStatistics => none,
                Statement::Simplify {
                    expr: _,
                    schedule: _,
                } => none,
                Statement::QueryExtract {
                    variants: _,
                    expr: _,
                } => none,
                Statement::Check(_facts) => none,
                Statement::PrintFunction(_relation_name, _) => none,
                Statement::PrintSize(_relation_name) => none,
                Statement::Input { table: _, file: _ } => none,
                Statement::Output { file: _, exprs: _ } => none,
                Statement::Push(_) => none,
                Statement::Pop(_) => none,
                Statement::Fail(_inner) => none,
                Statement::Include(_path) => none,
            }
        }
    }
    impl Shrink for Rule {
        fn impl_shrink(&self) -> It<Self> {
            let Rule { facts, actions } = self.clone();
            let shrink_fact = facts.shrink().map(move |facts| Rule {
                facts,
                actions: actions.clone(),
            });

            let Rule { facts, actions } = self.clone();
            let shrink_action = actions.shrink().map(move |actions| Rule {
                facts: facts.clone(),
                actions,
            });

            Box::new(shrink_fact.chain_rand(shrink_action))
        }
    }
    impl Shrink for Fact {
        fn impl_shrink(&self) -> It<Self> {
            match self {
                Fact::Eq(e1, e2) => Box::new(
                    ({
                        let e2 = e2.clone();
                        Box::new(e1.clone().shrink().map(move |e1| Fact::Eq(e1, e2.clone())))
                    })
                    .chain_rand({
                        let e1 = e1.clone();
                        Box::new(e2.clone().shrink().map(move |e2| Fact::Eq(e1.clone(), e2)))
                    }),
                ),
                Fact::Expr(e) => Box::new(e.clone().shrink().map(Fact::Expr)),
                Fact::AnyOf(_) => Box::new(std::iter::empty()),
            }
        }
    }
    impl Shrink for Rewrite {
        fn impl_shrink(&self) -> It<Self> {
            let conditions = self.conditions.clone();
            let rhs = self.rhs.clone();
            let shrink_lhs = self.lhs.shrink().map(move |lhs| Rewrite {
                lhs,
                rhs: rhs.clone(),
                conditions: conditions.clone(),
            });

            let conditions = self.conditions.clone();
            let lhs = self.lhs.clone();
            let shrink_rhs = self.rhs.shrink().map(move |rhs| Rewrite {
                lhs: lhs.clone(),
                rhs,
                conditions: conditions.clone(),
            });
            Box::new(shrink_lhs.chain_rand(shrink_rhs))
        }
    }
    impl Shrink for Action {
        fn impl_shrink(&self) -> It<Self> {
            let none = Box::new(None.into_iter());
            match self {
                Action::Let { name, expr } => {
                    let name = *name;
                    Box::new(expr.shrink().map(move |expr| Action::Let { name, expr }))
                }
                Action::Set {
                    table,
                    args,
                    result,
                } => {
                    let table = *table;
                    Box::new(
                        ({
                            let result = result.clone();
                            args.shrink().map(move |args| Action::Set {
                                table,
                                args,
                                result: result.clone(),
                            })
                        })
                        .chain_rand({
                            let args = args.clone();
                            result.shrink().map(move |result| Action::Set {
                                table,
                                args: args.clone(),
                                result,
                            })
                        }),
                    )
                }
                Action::Panic { message: _ } => none,
                Action::Union { lhs, rhs } => Box::new(
                    lhs.clone()
                        .shrink()
                        .chain_rand(rhs.clone().shrink())
                        .map(Action::Expr)
                        .chain_rand({
                            let lhs = lhs.clone();
                            rhs.shrink().map(move |rhs| Action::Union {
                                lhs: lhs.clone(),
                                rhs,
                            })
                        })
                        .chain_rand({
                            let rhs = rhs.clone();
                            lhs.shrink().map(move |lhs| Action::Union {
                                lhs,
                                rhs: rhs.clone(),
                            })
                        }),
                ),
                Action::Expr(expr) => Box::new(expr.shrink().map(Action::Expr)),
                Action::Change {
                    table: _,
                    args: _,
                    change: _,
                } => none,
                Action::Extract {
                    expr: _,
                    variants: _,
                } => none,
            }
        }
    }
    macro_rules! no_op_shrink { ($($ident:ident)*) => { $( impl Shrink for $ident { fn impl_shrink(&self) -> It<Self> { Box::new(None.into_iter()) } })* } }
    no_op_shrink!(Variant Schedule);
}

// TODO: Metamorphic testing of Datalog engines https://dl.acm.org/doi/abs/10.1145/3468264.3468573
mod arbitrary {
    use super::*;

    fn gen_range<T>(range: std::ops::Range<T>) -> T
    where
        T: TryFrom<u64> + TryInto<u64>,
        <T as TryInto<u64>>::Error: std::fmt::Debug,
        <T as TryFrom<u64>>::Error: std::fmt::Debug,
    {
        RNG.with_borrow_mut(|rng| {
            rng.rand_range(range.start.try_into().unwrap()..range.end.try_into().unwrap())
                .try_into()
                .unwrap()
        })
    }

    fn select_1_slice<T>(x: &[T]) -> &T {
        &x[gen_range(0..x.len())]
    }

    fn select_n_slice<T: Clone>(mut x: Vec<T>, n: usize) -> Vec<T> {
        let mut out = vec![];

        while out.len() < n && x.len() > 0 {
            out.push(x.swap_remove(gen_range(0..x.len())));
        }
        out
    }

    use std::collections::BTreeMap;

    /// generate arbitrary programs of the *core* language.
    pub(crate) fn generate() -> String {
        use std::fmt::Write;
        let mut out = String::new();

        macro_rules! wln {
            ($($arg:tt)*) => {
                writeln!(&mut out, $($arg)*).unwrap()
            };
        }

        let sort_names = vec!["Math", "Mem", "Token"];
        for &sort in &sort_names {
            wln!("(sort {sort})");
        }
        wln!();
        let primitive_types = vec!["i64"];
        let all_types: Vec<_> = sort_names
            .iter()
            .copied()
            .chain(primitive_types.iter().copied())
            .collect();

        let constructors: Vec<_> = ["Add", "Mul", "And", "Or", "Abs", "Pointer", "Fma"]
            .iter()
            .copied()
            .map(|name| {
                let args: Vec<_> = (0..gen_range(1..5))
                    .map(|_| *select_1_slice(&all_types))
                    .collect();
                (name, args, Some(*select_1_slice(&sort_names)))
            })
            .chain(
                [
                    ("ConstMath", vec!["i64"], Some("Math")),
                    ("ConstMem", vec!["i64"], Some("Mem")),
                    ("ConstToken", vec!["i64"], Some("Token")),
                ]
                .into_iter(),
            )
            .collect();

        let relations: Vec<_> = ["edge", "path", "points-to", "known-bits"]
            .iter()
            .copied()
            .map(|name| {
                let args: Vec<_> = (0..gen_range(1..5))
                    .map(|_| *select_1_slice(&all_types))
                    .collect();
                (name, args, Some(*select_1_slice(&sort_names)))
            })
            .collect();

        for (name, args, out) in constructors.iter().chain(relations.iter()) {
            let args = args.iter().copied().join(" ");
            match out {
                Some(ty) => wln!("(constructor {name} ({args}) {ty})"),
                None => wln!("(relation {name} ({args}))"),
            }
        }
        wln!();

        let variable_names = vec!["a", "b", "c", "x", "y", "z"];

        #[derive(Debug, Clone)]
        enum Expr {
            Var(&'static str),
            Literal(i64),
            Call(&'static str, Vec<Expr>),
        }
        impl Expr {
            fn size(&self) -> usize {
                match self {
                    Expr::Var(_) => 1,
                    Expr::Literal(_) => 1,
                    Expr::Call(_, x) => 1 + x.iter().map(|x| x.size()).sum::<usize>(),
                }
            }
            fn extract_vars(
                &self,
                premise_ty: &BTreeMap<&'static str, &'static str>,
                action_ty: &mut Vec<(&'static str, &'static str)>,
            ) {
                match self {
                    Expr::Var(x) => {
                        action_ty.push((x, premise_ty[x]));
                    }
                    Expr::Literal(_) => (),
                    Expr::Call(_, x) => {
                        for x in x {
                            x.extract_vars(premise_ty, action_ty);
                        }
                    }
                }
            }
            fn serialize(&self, out: &mut String) {
                match self {
                    Expr::Var(x) => write!(out, "{x}").unwrap(),
                    Expr::Literal(x) => write!(out, "{x}").unwrap(),
                    Expr::Call(name, x) => {
                        write!(out, "({name}").unwrap();
                        for x in x {
                            write!(out, " ").unwrap();
                            x.serialize(out);
                        }
                        write!(out, ")").unwrap();
                    }
                }
            }
        }

        let budget = 20;

        let mut toplevel_expressions: BTreeMap<Option<&'static str>, Vec<Expr>> = BTreeMap::new();

        for _ in 0..20 {
            toplevel_expressions
                .entry(Some("i64"))
                .or_default()
                .push(Expr::Literal(gen_range(0..100)));
        }

        let toplevel_callable: Vec<_> = constructors
            .iter()
            .cloned()
            .chain(relations.iter().cloned())
            .collect();

        for _ in 0..200 {
            let (name, args, rty) = select_1_slice(&toplevel_callable);

            if args
                .iter()
                .copied()
                .map(Some)
                .any(|x| toplevel_expressions.get(&x).is_none_or(|x| x.is_empty()))
            {
                continue;
            }

            let args: Vec<_> = args
                .iter()
                .copied()
                .map(Some)
                .map(|x| select_1_slice(&*toplevel_expressions[&x]).clone())
                .collect();

            let expr = Expr::Call(*name, args);

            if expr.size() > budget {
                continue;
            }

            toplevel_expressions.entry(*rty).or_default().push(expr);
        }

        let mut action_callable = toplevel_callable.clone();
        action_callable.push(("union", vec!["Math", "Math"], None));
        action_callable.push(("union", vec!["Mem", "Mem"], None));
        action_callable.push(("union", vec!["Token", "Token"], None));

        let mut premise_callable = toplevel_callable.clone();
        // potentially unsound
        // premise_callable.push(("=", vec!["i64", "i64"], None));
        premise_callable.push(("=", vec!["Math", "Math"], None));
        premise_callable.push(("=", vec!["Mem", "Mem"], None));
        premise_callable.push(("=", vec!["Token", "Token"], None));

        for _ in 0..20 {
            let mut action_expressions: BTreeMap<Option<&'static str>, Vec<Expr>> = BTreeMap::new();
            let mut premise_expressions: BTreeMap<Option<&'static str>, Vec<Expr>> =
                BTreeMap::new();

            for _ in 0..20 {
                premise_expressions
                    .entry(Some("i64"))
                    .or_default()
                    .push(Expr::Literal(gen_range(0..100)));
                action_expressions
                    .entry(Some("i64"))
                    .or_default()
                    .push(Expr::Literal(gen_range(0..100)));
            }

            let mut premise_var_ty = BTreeMap::new();
            for v in variable_names.iter().copied() {
                let ty = *select_1_slice(&all_types);
                premise_expressions
                    .entry(Some(ty))
                    .or_default()
                    .push(Expr::Var(v));
                premise_var_ty.insert(v, ty);
            }

            for _ in 0..20 {
                let (name, args, rty) = select_1_slice(&premise_callable);

                if args
                    .iter()
                    .copied()
                    .map(Some)
                    .any(|x| premise_expressions.get(&x).is_none_or(|x| x.is_empty()))
                {
                    continue;
                }

                let args: Vec<_> = args
                    .iter()
                    .copied()
                    .map(Some)
                    .map(|x| select_1_slice(&*premise_expressions[&x]).clone())
                    .collect();

                let expr = Expr::Call(*name, args);

                if expr.size() > budget {
                    continue;
                }

                premise_expressions.entry(*rty).or_default().push(expr);
            }

            let premise_expressions: Vec<_> = premise_expressions
                .into_iter()
                .flat_map(|(_, x)| x)
                .filter(|x| match x {
                    Expr::Var(..) => false,
                    Expr::Literal(..) => false,
                    Expr::Call("=", exprs) => match exprs.as_slice() {
                        [Expr::Var(_), Expr::Var(_)] => false,
                        [..] => true,
                    },
                    Expr::Call(..) => true,
                })
                .collect();

            let premise_expressions = select_n_slice(premise_expressions, gen_range(1..3));

            let mut action_var_ty = vec![];

            for x in &premise_expressions {
                x.extract_vars(&premise_var_ty, &mut action_var_ty);
            }

            for (v, ty) in action_var_ty {
                action_expressions
                    .entry(Some(ty))
                    .or_default()
                    .push(Expr::Var(v));
            }

            for _ in 0..20 {
                let (name, args, rty) = select_1_slice(&action_callable);

                if args
                    .iter()
                    .copied()
                    .map(Some)
                    .any(|x| action_expressions.get(&x).is_none_or(|x| x.is_empty()))
                {
                    continue;
                }

                let args: Vec<_> = args
                    .iter()
                    .copied()
                    .map(Some)
                    .map(|x| select_1_slice(&*action_expressions[&x]).clone())
                    .collect();

                let expr = Expr::Call(*name, args);

                if expr.size() > budget {
                    continue;
                }

                action_expressions.entry(*rty).or_default().push(expr);
            }

            let action_expressions: Vec<_> = action_expressions
                .into_iter()
                .flat_map(|(_, x)| x)
                .filter(|x| !matches!(x, Expr::Var(_) | Expr::Literal(_)))
                .collect();

            let action_expressions = select_n_slice(action_expressions, gen_range(1..8));

            wln!("(rule (");
            for expr in &premise_expressions {
                expr.serialize(&mut out);
                wln!();
            }
            wln!(") (");
            for expr in &action_expressions {
                expr.serialize(&mut out);
                wln!();
            }
            wln!("))");
            wln!();
        }

        let toplevel_expressions: Vec<_> = toplevel_expressions
            .into_iter()
            .flat_map(|(_, x)| x)
            .filter(|x| !matches!(x, Expr::Var(_) | Expr::Literal(_)))
            .collect();

        let n = gen_range(0..toplevel_expressions.len());
        for expr in select_n_slice(toplevel_expressions, n) {
            expr.serialize(&mut out);
            wln!();
        }

        out
    }
}
