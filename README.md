# Oatlog

Oatlog is an ahead-of-time compiled e-graph engine implementing a subset of
the [egglog](https://github.com/egraphs-good/egglog) language. It compiles a
statically known schema and rewrite theory into Rust code instead of
interpreting rules at runtime. Its original design targets efficient
relational equality saturation for optimizing compilers, symbolic computation,
and program synthesis.

**This fork integrates eager normalization, semantic analysis, slotted
e-graphs, incremental aggregates, best-enode tracking, relational reasoning,
and exploratory equality saturation in one compiled engine.**
Rather than running normalization, analysis, and extraction as separate
compiler passes, applications can declare them alongside exploratory rewrite
rules so simplifications, analysis facts, and cost updates feed directly into
subsequent rewriting.

This is an extended fork of [upstream Oatlog](https://github.com/oatlog/oatlog).
The original design and evaluation are described in:

- [Master's thesis](https://github.com/oatlog/oatlog/releases/download/masters-thesis/oatlog_thesis.pdf)
- [Master's thesis presentation](https://www.youtube.com/watch?v=hWBs1nQXGXg)
- [E-graphs workshop video](https://www.youtube.com/watch?v=Me-sxQcfnQQ)

## Integrated optimization

A conventional equality-saturation rule adds an equivalent alternative to the
e-graph and leaves extraction to choose between alternatives. Not every
transformation needs that treatment: a compiler may prefer to eliminate
redundant forms immediately, compute analysis metadata as soon as a term
exists, or gate expensive rewrites on the current best representation.

This fork provides complementary mechanisms within the same theory:

- **Eager e-class analysis** (`analysis`): compute and merge metadata during
  `canonicalize()` (such as constant values, types, or ranges) and expose it
  to rules and cost functions.
- **Confluent rulesets** (`:confluent`): automatically settle designated
  structural simplifications during `canonicalize()`, using non-poisoning
  subsumption so live equivalent nodes win on cross-key collisions.
- **Commutative constructors** (`:commutative`): canonicalize operand ordering
  in both standard and slotted sorts without storing both permutations.
- **Exploratory rules**: retain competing implementations for cost-based
  extraction, with relational premises that can join against analysis facts,
  aggregates, and current best e-nodes.

For example, the following declarations define commutative arithmetic
constructors and a confluent ruleset that settles identities during
canonicalization:

```lisp
(datatype Expr
    (Num i64)
    (Var i64)
    (Add Expr Expr :commutative)
    (Mul Expr Expr :commutative)
    (Neg Expr))

(let $zero (Num 0))
(let $one (Num 1))

(ruleset simplify :confluent)

(rewrite (Add a $zero) a :ruleset simplify)
(rewrite (Add $zero a) a :ruleset simplify)
(rewrite (Mul a $one) a :ruleset simplify)
(rewrite (Mul $one a) a :ruleset simplify)
(rewrite (Neg (Neg a)) a :ruleset simplify)
```

## Major extensions in this fork

| Area | Extensions |
| --- | --- |
| Integrated optimization | Eager `(analysis ...)`, `:confluent` rulesets with non-poisoning subsumption, `:commutative` constructors |
| Slotted e-graphs | `:slotted` datatypes/sorts, `(bind Slot)` binders, `Slot` & `fresh_slot()`, `slot-free-in` / `slot-not-free-in`, alpha-equivalence & symmetry groups |
| Incremental aggregates | Grouped `(aggregate ...)` with `:count`, `:sum`, `:min`, `:max`, `:top-k`, `:bottom-k`, composite `:by (...)`, `:min-score`, multi-column outputs, chaining, and dynamic limits |
| Incremental best-enode | `(best-enode ...)` tracking, `(<Ctor> :best ...)` premises & direct lookups, `best_<sort>`, `pause_best_<sort>` / `resume_best_<sort>`, `subst_best_<sort>` |
| Checkpoints & snapshots | $O(\Delta)$ nestable undo-log `checkpoint()` / `commit_checkpoint()` / `rollback()` alongside full-clone `push()` / `pop()` / `snapshot()` / `restore()` |
| Host extensibility & phase control | `step_<ruleset>()` for Rust-driven passes, `release_*` table reclamation, `extern-sort`, `extern-const`, `extern-context`, `any-of` |
| Extraction & containers | Custom costs, tree & DAG extraction, `:unextractable`, `Vec` / `Set` / `Map` arenas with e-class canonicalization |
| Compile-time & runtime engine | Separate `oatlog-runtime` crate, CGU sharding, non-monomorphized radix sort, outlined cold helpers, incremental chained secondary indexes, $O(\Delta)$ canonicalize & uprooting, dirty-table rule skipping |

### Slotted e-graphs

Adding `:slotted` to a `datatype` or `sort` enables first-class variable
binding and alpha-equivalence via `Slot` parameters and `(bind Slot)` (or
`BindSlot`) binder positions:

```lisp
(datatype Expr :slotted
    (Var Slot)
    (Num i64)
    (Add Expr Expr)
    (Lam (bind Slot) Expr)
    (App Expr Expr))

(rewrite (Lam s (App f (Var s))) f
         :when ((slot-not-free-in f s)))
```

- Allocate slots at runtime with `theory.fresh_slot() -> Slot`.
- Alpha-equivalent terms such as `(Lam x (Var x))` and `(Lam y (Var y))`
  canonicalize to the same e-class without rewrite steps; slot permutations
  induced by rules such as commutativity are tracked as e-class symmetry groups,
  and redundant slots are pruned automatically on union.
- Built-in `slot-free-in` and `slot-not-free-in` premises support
  capture-avoiding substitution and eta-reduction. Slotted sorts interoperate
  with eager `analysis`, `:commutative`, `aggregate`, `best-enode`,
  checkpoints, and optional `serde` serialization.

### Grouped and extended incremental aggregates

`(aggregate ...)` declares a derived relation maintained incrementally inside
`canonicalize()`, automatically pooling groups when e-classes merge:

```lisp
(aggregate BodyWeight ((b Body)) i64
    :from (ClipUse b _clip w)
    :sum w)

(aggregate HotSpec ((b Expr)) ((slot i64) (val i64))
    :from (CandScore b slot val exposure width)
    :top-k 1 :by (exposure width) :min-score 10)
```

- Scalar reductions: `:count`, `:sum`, `:min`, `:max`.
- Selection aggregates: `:top-k` and `:bottom-k` with single or composite
  `:by (...)` sort keys, optional `:min-score` threshold, single- or
  multi-column outputs, and optional global grouping (`()`).
- Aggregates can chain over other aggregates, feed downstream rules, and adjust
  selection bounds at runtime via `set_limit_<name>(k)` and
  `set_min_score_<name>(Option<i64>)`.

### Incremental `best-enode`, `:best` premises, and `subst_best`

Declaring `(best-enode Sort)` (optionally with `:analysis <name>` and
`:cost "<fn>"`) incrementally maintains the minimum-cost finite e-node for each
e-class during `canonicalize()` (safely avoiding infinite cycles):

- **`:best` premises**: writing `(= e (Add :best a b))` matches only when
  `(Add a b)` is currently the best e-node of `e`, using direct `:best` lookup
  joins instead of scanning all alternatives.
- **Query and lifecycle API**: inspect the current winner via `best_<sort>(id)`,
  or temporarily defer maintenance across bulk mutations using
  `pause_best_<sort>()` / `resume_best_<sort>()` (or
  `set_track_best_<sort>(bool)`).
- **Best-DAG substitution**: host Rust code can call
  `theory.subst_best_<sort>(root, &[(from, to)])` to substitute along the
  current best e-nodes while preserving sharing of unchanged subtrees and
  alpha-renaming binders on slotted sorts.

### Undo-log checkpoints vs. full snapshots

Oatlog provides two state-management mechanisms:

- **Full snapshots (always available)**: `push()`, `pop()`, `snapshot()`, and
  `restore()` clone the entire `Theory` struct.
- **$O(\Delta)$ undo-log checkpoints (`checkpoints` feature)**: `checkpoint()`,
  `commit_checkpoint()`, and `rollback()` record fine-grained mutations across
  union-find, standard and slotted tables, secondary indexes, analyses,
  aggregates, and `best-enode` state so speculative search branches can be
  reverted in time proportional to the work performed since the checkpoint.
  Checkpoints can be nested and committed into an enclosing checkpoint.

### Host-driven passes and phase reclamation

- **Interleaving Rust passes with rulesets**: host Rust code can drive
  per-ruleset steps via `theory.step_<ruleset>()` and interleave arbitrary Rust
  passes, `theory.subst_best_<sort>(...)`, and `extern-context` state between
  steps.
- **Phase reclamation (`release_*`)**: host code can reclaim heap memory for
  scratch relations and functions between phases via `theory.release_<rel>()`.
  Released tables remain reusable by subsequent semi-naive steps.

### Compile-time and runtime optimizations

Large compiled theories benefit from several codegen and runtime optimizations:

- **CGU sharding**: theories with many rule branches are automatically split
  across codegen shards (`NUM_CGU_SHARDS`) so `rustc`/LLVM can optimize them in
  parallel.
- **Lean generated code**: non-monomorphized radix sorting, outlined cold
  codegen helpers, and opt-in Cargo features reduce generated code size and
  compile times.
- **Incremental runtime**: $O(\Delta)$ canonicalization and uprooting,
  incremental chained secondary indexes, lazy per-branch index rebuilds,
  active bitmasks, flat `SlotMapArena` storage, and dirty-table early rule
  skipping.

## Opt-in Cargo features

To keep compile times low and avoid hot-loop overhead for unused machinery,
optional capabilities on the `oatlog` crate are **off by default** and enabled
via Cargo features:

| Feature | Enables |
| --- | --- |
| `budgets` | E-node, e-class, and rule-application budget limits (`*_budgeted`, `run_*_with_budget`). Because budgets are opt-in via this feature, `(no-budget)` is no longer needed in theories. |
| `checkpoints` | $O(\Delta)$ undo-log `checkpoint()`, `commit_checkpoint()`, and `rollback()`. |
| `explanations` | Equality proof tracking and explanation extraction (direct, transitive, and congruence steps). |
| `match-cap` | Lightweight per-step match caps (`step_*_capped`). |
| `stats` | Per-rule execution counters and timing (`*_with_stats`). |
| `serde` | `Serialize` / `Deserialize` on generated `Theory` types (including containers, slotted e-graphs, aggregates, and `best-enode`). |
| `debug-invariants` | Additional runtime invariant assertions during canonicalization and table operations. |
| `compiler` | Exposes `oatlog_core` compilation APIs (`compile_str`, `try_compile`). |
| `cli` | Builds the `oatlog` CLI binary (implies `compiler`). |

## How it works

```text
Egglog-style declarations and rules
                |
         Oatlog compiler
                |
       Generated Rust theory
                |
     Facts / terms supplied at runtime
                |
      Rule execution and congruence
        (analysis, normalization,
         aggregates, best-enode,
         exploratory rewriting)
                |
       Queries / extraction
```

The schema and rules are fixed during Rust compilation, while terms and facts
are supplied dynamically at runtime. The procedural macros
`compile_egraph_strict!` and `compile_egraph_relaxed!` emit a Rust `Theory`
specialized to the declarations and rules.

The workspace is split into:

- [`oatlog-core`](oatlog-core): frontend parser, typechecker, query planner,
  index selector, and Rust code generator.
- [`oatlog-macro`](oatlog-macro): procedural macros (`compile_egraph_strict!`,
  `compile_egraph_relaxed!`, `compile_rustdoc!`).
- [`oatlog-runtime`](oatlog-runtime): shared runtime primitives (union-find,
  slotted e-graph storage, containers, undo logs, radix sort).
- [`oatlog`](oatlog): top-level crate re-exporting the macros, runtime, and
  optional compiler/CLI features.

## Usage

The [extraction example](examples/extract-demo/src/main.rs) defines an
arithmetic language with algebraic rewrites and fused multiply alternatives,
runs rewrite steps, and extracts representative expressions:

```sh
cargo run --release -p extract-demo
```

Other examples include [Boolean adders](examples/boolean-adder),
[symbolic integration](examples/partial-integration),
[quadratic formula extraction](examples/quadratic-formula-extract), and
[lambda calculus](examples/lambda).

- Language syntax: [frontend AST](oatlog-core/src/frontend/egglog_ast.rs)
- Generated code snapshots: [expect tests](oatlog-core/src/expect_tests.rs)
- End-to-end feature tests: [oatlog-test](oatlog-test/src/lib.rs)

## Semantics and trade-offs

For pure monotonic theories without fork-specific non-monotonic constructs:

- **`compile_egraph_strict!`** matches egglog's nondeterministic mode closely:
  within each `(run 1)` step, e-class IDs are assigned in an unspecified order
  and rules may interleave (typically unobservable without unsound `:merge`
  functions).
- **`compile_egraph_relaxed!`** allows rules to observe updates earlier within
  a step (closer to Datalog evaluation). For theories satisfying the original
  monotonicity assumptions, the reached fixpoint matches
  `compile_egraph_strict!`.

**Trade-offs of non-monotonic extensions:**

- The engine does **not** prove that a `:confluent` ruleset is confluent or
  terminating.
- Subsumption, deletion, `release_*`, `:best` premises, `subst_best_*`,
  non-monotonic aggregates (`:top-k`, `:bottom-k`, `:count`, `:sum`), and
  host-driven Rust passes break pure monotonic egglog semantics:
  subsuming or pruning a term can hide patterns from other rules, and execution
  order can become observable.
- Reserve eager normalization and pruning mechanisms for forms that are safe
  to discard or summarize relative to your optimization objective.

## Limitations

Oatlog requires schemas and rewrite rules to be known at compile time. Not all
egglog features are implemented; missing or limited functionality includes some
primitive types (such as arbitrary-precision integers) and interpreter-oriented
features such as CSV input/output. The generated Rust API and language
extensions are not drop-in interchangeable with the egglog interpreter.

## Benchmarking

`oatlog-bench` includes both comparative benchmarks against the egglog
interpreter (math, fueled math, and boolean adders) and Oatlog extension
benchmarks (slotted lambda calculus and analysis-driven arithmetic):

```sh
cargo run --release -p oatlog-bench
```

Criterion microbenchmarks can be run with:

```sh
cargo bench -p oatlog-bench
```

The largest comparative step counts may require substantial RAM; iteration
limits can be adjusted in [oatlog-bench/src/lib.rs](oatlog-bench/src/lib.rs).
The original upstream evaluation used relaxed Oatlog for saturating workloads
and strict Oatlog for combinatorially exploding workloads.
