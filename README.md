# Oatlog

Oatlog is an ahead-of-time compiled e-graph engine implementing a subset of
the [egglog](https://github.com/egraphs-good/egglog) language. It compiles a
statically known schema and rewrite theory into Rust code instead of
interpreting the rules at runtime. Its original design targets efficient
relational equality saturation, including use cases such as optimizing
compilers, symbolic computation and program synthesis.

This is an extended fork of [upstream Oatlog](https://github.com/oatlog/oatlog).
The original design and evaluation are described in:

- [Master's thesis](https://github.com/oatlog/oatlog/releases/download/masters-thesis/oatlog_thesis.pdf)
- [Master's thesis presentation](https://www.youtube.com/watch?v=hWBs1nQXGXg)
- [E-graphs workshop video](https://www.youtube.com/watch?v=Me-sxQcfnQQ)

## Extensions in this fork

The fork retains the AOT compilation model while extending the language,
generated Rust API, extraction and execution control.

| Area | Extensions |
| --- | --- |
| Language and host integration | External sorts (`extern-sort`), external constants (`extern-const`), host context, named rulesets, subsumption, and `any-of` |
| Generated API | Typed e-nodes and relation access, snapshots, cloning, and optional Serde support |
| Extraction | Custom costs, expression and DAG extraction, and support for unextractable alternatives |
| Execution control | Schedules, budgets, checks, deletion, and rule execution statistics |
| Explanations | Equality explanations including transitive and congruence steps |
| Containers | Vector, set, and map arenas with e-class canonicalization |
| Engine | Separate runtime crate, lazy secondary-index maintenance, and indexing/dispatch optimizations |

These extensions are exercised in the
[engine tests](oatlog-test/src/lib.rs). They are not a claim of full egglog
language compatibility.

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
                |
       Queries / extraction
```

The schema and rules are fixed during Rust compilation, but the terms and
facts supplied to the generated theory can vary at runtime. The Rust procedural
macros `compile_egraph_strict!` and `compile_egraph_relaxed!` generate a theory
specialized to the declarations and rules. Applications can populate it, run
rules, query relations and extract expressions using its generated API.

The workspace separates the [compiler](oatlog-core), [procedural macros](oatlog-macro)
and [runtime](oatlog-runtime). The `oatlog` crate exposes the macros and runtime;
the optional `compiler` feature exposes compilation functions, and the `cli`
feature enables the command-line binary. Optional `serde`, `stats` and
`debug-invariants` features provide serialization, statistics and additional
invariant checking.

## Usage

The [extraction example](examples/extract-demo/src/main.rs) defines a small
arithmetic language with algebraic rewrites and alternatives for fused
multiply operations. It inserts terms into the generated Rust theory,
executes rewrite steps, and extracts representative expressions.

From the repository root:

```sh
cargo run --release -p extract-demo
```

Other examples include [Boolean adders](examples/boolean-adder),
[symbolic integration](examples/partial-integration) and
[quadratic formula extraction](examples/quadratic-formula-extract).

- The language syntax is described by the
  [frontend AST](oatlog-core/src/frontend/egglog_ast.rs).
- Generated code examples are in
  [expect tests](oatlog-core/src/expect_tests.rs).
- Tests covering custom costs, snapshots, schedules, containers, typed APIs
  and explanations are in [oatlog-test](oatlog-test/src/lib.rs).

## Limitations

Oatlog requires that schemas and rewrite rules are known at compile time.
Optimizing compilers are a typical use case, but the engine is not tied to any
specific domain or IR.

Not all egglog features are implemented. Missing or limited functionality
includes some primitive types (such as arbitrary-precision integers) and
interpreter-oriented features such as CSV input. The generated Rust API and
supported language constructs are not necessarily interchangeable with the
egglog interpreter.

## Semantics

The semantics of Oatlog when using `oatlog::compile_egraph_strict` are similar
to but slightly weaker than egglog's nondeterministic mode.

Within every step (`(run 1)`):

- E-class IDs are assigned in an unspecified order (like egglog nondeterministic).
- Rules are run in an unspecified or interleaved order (unlike egglog, but
  typically unobservable without unsound `:merge` rules).

When using `oatlog::compile_egraph_relaxed`, optimizations effectively run some
rules more often, relaxing the precise definition of a step. In this sense,
the execution is closer to Datalog semantics. For theories satisfying the
original engine's assumptions, the reached fixpoint is the same as with
`compile_egraph_strict`.

## Benchmarking

The upstream evaluation found that the AOT approach can outperform the egglog
interpreter on its benchmark workloads. Performance depends on the theory,
data, execution mode and hardware.

Run the benchmark suite with:

```sh
cargo run --release -p oatlog-bench
```

This may require 64 GB or more of memory. The largest test instances can be
reduced in [oatlog-bench/src/lib.rs](oatlog-bench/src/lib.rs).
The original evaluation used relaxed Oatlog for saturating tests and strict
Oatlog for combinatorially exploding tests.
