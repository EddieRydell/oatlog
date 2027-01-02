mod test {
    #[cfg(test)]
    mod test_simple_math {
        use oatlog::runtime::EclassProvider;

        oatlog::compile_egraph_relaxed!((
            (datatype Math
                 (Mul Math Math)
                 (Add Math Math)
            )
            // implicit functionality
            (rule ((= x (Add a b)) (= y (Add a b))) ((union x y)))
            // commutativity
            (rewrite (Add a b) (Add b a))
        ));

        #[test]
        fn test_implicit_functionality() {
            let mut theory = Theory::new();
            let a = theory.make();
            let b = theory.make();
            let c = theory.make();
            let d = theory.make();
            theory.insert_add((a, b, c));
            theory.insert_add((a, b, d));
            assert_ne!(theory.find(c), theory.find(d));
            theory.step();
            theory.step();
            theory.step();
            theory.step();
            assert_eq!(theory.find(c), theory.find(d));

            assert_ne!(theory.find(a), theory.find(b));
            assert_ne!(theory.find(b), theory.find(c));
        }
        #[test]
        fn test_commutativity() {
            let mut theory = Theory::new();
            let a = theory.make();
            let b = theory.make();
            let c = theory.make();
            let d = theory.make();
            theory.insert_add((a, b, c));
            theory.insert_add((b, a, d));
            assert_ne!(theory.find(c), theory.find(d));
            theory.step();
            theory.step();
            theory.step();
            theory.step();
            assert_eq!(theory.find(c), theory.find(d));

            assert_ne!(theory.find(a), theory.find(b));
            assert_ne!(theory.find(b), theory.find(c));
        }
    }
    mod test_advanced_math {
        oatlog::compile_egraph_relaxed!((
            (datatype Math
                (Diff Math Math)
                (Integral Math Math)

                (Add Math Math)
                (Sub Math Math)
                (Mul Math Math)
                (Div Math Math)
                (Pow Math Math)
                (Ln Math)
                (Sqrt Math)

                (Sin Math)
                (Cos Math)

                (Const i64)
                // (Var String)
            )

            (relation MathU (Math))

            (rule ((= e (Diff x y))) ((MathU e)))
            (rule ((= e (Integral x y))) ((MathU e)))
            (rule ((= e (Add x y))) ((MathU e)))
            (rule ((= e (Sub x y))) ((MathU e)))
            (rule ((= e (Mul x y))) ((MathU e)))
            (rule ((= e (Div x y))) ((MathU e)))
            (rule ((= e (Pow x y))) ((MathU e)))
            (rule ((= e (Ln x))) ((MathU e)))
            (rule ((= e (Sqrt x))) ((MathU e)))
            (rule ((= e (Sin x))) ((MathU e)))
            (rule ((= e (Cos x))) ((MathU e)))
            (rule ((= e (Const x))) ((MathU e)))
            // (rule ((= e (Var x))) ((MathU e)))

            (relation evals-to (Math i64))
            (rule ((= e (Const c))) ((evals-to e c)))
            // (rule ((= e (Add a b)) (evals-to a va) (evals-to b vb)) ((evals-to e (+ va vb))))
            // (rule ((= e (Sub a b)) (evals-to a va) (evals-to b vb)) ((evals-to e (- va vb))))
            // (rule ((= e (Mul a b)) (evals-to a va) (evals-to b vb)) ((evals-to e (* va vb))))
            // (rule ((= e (Div a b)) (evals-to a va) (evals-to b vb) (!= vb 0)) ((evals-to e (/ va vb))))
            // (rule ((evals-to x vx)) ((union x (Const vx))))

            (relation is-const (Math))
            (rule ((evals-to a va)) ((is-const a)))

            // (relation is-sym (Math))
            // (rule ((= e (Var s))) ((is-sym e)))

            // (relation is-not-zero (Math))
            // (rule ((evals-to x vx) (!= vx 0)) ((is-not-zero x)))

            (relation is-const-or-distinct-var-demand (Math Math))
            (relation is-const-or-distinct-var (Math Math))
            (rule ((is-const-or-distinct-var-demand v w) (is-const v)) ((is-const-or-distinct-var v w)))
            // (rule ((is-const-or-distinct-var-demand v w) (= v (Var vv)) (= w (Var vw)) (!= vv vw)) ((is-const-or-distinct-var v w)))

            (rewrite (Add a b) (Add b a))
            (rewrite (Mul a b) (Mul b a))
            (rewrite (Add a (Add b c)) (Add (Add a b) c))
            (rewrite (Mul a (Mul b c)) (Mul (Mul a b) c))

            // (rewrite (Sub a b) (Add a (Mul (Const -1) b))) // TODO: currently fails (parsing error?)
            // (rewrite (Div a b) (Mul a (Pow b (Const -1))) :when ((is-not-zero b)))

            // (rewrite (Add a (Const 0)) a) // TODO: needs globals
            // (rewrite (Mul a (Const 0)) (Const 0))
            // (rewrite (Mul a (Const 1)) a)

            // NOTE: these two rules are different from math.rs, as math.rs does pruning
            // (rule ((MathU a) (!= a (Const 0))) ((union a (Add a (Const 0)))))
            // (rule ((MathU a) (!= a (Const 1))) ((union a (Mul a (Const 1)))))

            // (rewrite (Sub a a) (Const 0))
            // (rewrite (Div a a) (Const 1) :when ((is-not-zero a)))

            (rewrite (Mul a (Add b c)) (Add (Mul a b) (Mul a c)))
            // (rewrite (Add (Mul a b) (Mul a c)) (Mul a (Add b c))) // TODO: macro crashes when encountering this?

            (rewrite (Mul (Pow a b) (Pow a c)) (Pow a (Add b c)))
            /*


            // (rewrite (Pow x (Const 0)) (Const 1) :when ((is-not-zero x)))
            // (rewrite (Pow x (Const 1)) x)
            // (rewrite (Pow x (Const 2)) (Mul x x))
            // (rewrite (Pow x (Const -1)) (Div (Const 1) x) :when ((is-not-zero x)))
            // (rewrite (Mul x (Div (Const 1) x)) (Const 1) :when ((is-not-zero x)))

            // (rewrite (Diff x x) (Const 1) :when ((is-sym x)))
            // (rule ((= e (Diff x c)) (is-sym x)) ((is-const-or-distinct-var-demand c x)))
            // (rewrite (Diff x c) (Const 0) :when ((is-sym x) (is-const-or-distinct-var c x)))

            (rewrite (Diff x (Add a b)) (Add (Diff x a) (Diff x b)))
            (rewrite (Diff x (Mul a b)) (Add (Mul a (Diff x b)) (Mul b (Diff x a))))

            (rewrite (Diff x (Sin x)) (Cos x))
            // (rewrite (Diff x (Cos x)) (Mul (Const -1) (Sin x)))

            // (rewrite (Diff x (Ln x)) (Div (Const 1) x) :when ((is-not-zero x)))

            // (rewrite (Diff x (Pow f g)) (Mul (Pow f g) (Add (Mul (Diff x f) (Div g f)) (Mul (Diff x g) (Ln f)))) :when ((is-not-zero f) (is-not-zero g)))

            // (rewrite (Integral (Const 1) x) x)
            // (rewrite (Integral (Pow x c) x) (Div (Pow x (Add c (Const 1))) (Add c (Const 1))) :when ((is-const c)))
            (rewrite (Integral (Cos x) x) (Sin x))
            // (rewrite (Integral (Sin x) x) (Mul (Const -1) (Cos x)))
            (rewrite (Integral (Add f g) x) (Add (Integral f x) (Integral g x)))
            (rewrite (Integral (Sub f g) x) (Sub (Integral f x) (Integral g x)))
            (rewrite (Integral (Mul a b) x) (Sub (Mul a (Integral b x)) (Integral (Mul (Diff x a) (Integral b x)) x)))


            // (let start-expr2 (Add (Const 1) (Sub (Var "a") (Mul (Sub (Const 2) (Const 1)) (Var "a")))))

            // (run 6)

            // (let end-expr2 (Const 1))

            // (check (= start-expr2 end-expr2))

            // (query-extract start-expr2)
            */

        ));
    }

    #[cfg(test)]
    mod test_extensions {
        use oatlog::runtime::RelationElement;

        #[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, Default)]
        #[cfg_attr(
            feature = "serde",
            derive(oatlog::runtime::serde::Serialize, oatlog::runtime::serde::Deserialize),
            serde(crate = "oatlog::runtime::serde")
        )]
        pub struct Bounds {
            pub lo: i32,
            pub hi: i32,
        }

        impl RelationElement for Bounds {
            const MIN_ID: Self = Bounds {
                lo: i32::MIN,
                hi: i32::MIN,
            };
            const MAX_ID: Self = Bounds {
                lo: i32::MAX,
                hi: i32::MAX,
            };
        }

        mod extern_lattice_and_rulesets {
            use super::Bounds;
            use oatlog::runtime::EclassProvider;

            oatlog::compile_egraph_strict!(
                (
                    (extern-sort Bounds "super::Bounds")
                    (datatype Expr
                        (Num i64)
                        (Var i64)
                        (Add Expr Expr)
                    )
                )
                {
                    #[prim_func(name = "bounds-const")]
                    fn bounds_const(n: i64) -> impl Iterator<Item = (Bounds,)> {
                        let v = n as i32;
                        std::iter::once((Bounds { lo: v, hi: v },))
                    }

                    #[prim_func(name = "bounds-add")]
                    fn bounds_add(a: Bounds, b: Bounds) -> impl Iterator<Item = (Bounds,)> {
                        std::iter::once((Bounds {
                            lo: a.lo.saturating_add(b.lo),
                            hi: a.hi.saturating_add(b.hi),
                        },))
                    }

                    #[prim_func(name = "bounds-meet")]
                    fn bounds_meet(a: Bounds, b: Bounds) -> impl Iterator<Item = (Bounds,)> {
                        std::iter::once((Bounds {
                            lo: a.lo.max(b.lo),
                            hi: a.hi.min(b.hi),
                        },))
                    }

                    #[prim_func(name = "bounds-is-zero")]
                    fn bounds_is_zero(b: Bounds) -> impl Iterator<Item = (bool,)> {
                        std::iter::once((b.lo == 0 && b.hi == 0,))
                    }
                }
                (
                    (function bounds (Expr) Bounds :merge (bounds-meet old new))
                    (function tag (Expr) i64 :no-merge)

                    (ruleset analysis)
                    (ruleset simplify)

                    (rule ((= e (Num n)))
                          ((set (bounds e) (bounds-const n)))
                          :ruleset analysis)
                    (rule ((= e (Add a b)) (= ba (bounds a)) (= bb (bounds b)))
                          ((set (bounds e) (bounds-add ba bb)))
                          :ruleset analysis)

                    // Rewrite x + 0 -> x and subsume (Add x 0)
                    (rewrite (Add a b) a
                             :when ((= bb (bounds b)) (= true (bounds-is-zero bb)))
                             :ruleset simplify
                             :subsume)

                    // Constant fold Add(Num a, Num b) -> Num(a + b) with explicit subsume
                    (rule ((= e (Add a b)) (= a (Num va)) (= b (Num vb)))
                          ((union e (Num (+ va vb)))
                           (subsume (Add a b)))
                          :ruleset simplify)
                )
            );

            #[test]
            fn test_extern_sort_rulesets_and_subsume() {
                let mut t = Theory::new();
                let x = t.make();
                let z = t.make();
                let sum = t.make();
                let c2 = t.make();
                let c3 = t.make();
                let csum = t.make();
                t.insert_var((1, x));
                t.insert_num((0, z));
                t.insert_add((x, z, sum));
                t.insert_num((2, c2));
                t.insert_num((3, c3));
                t.insert_add((c2, c3, csum));
                // Idempotent :no-merge re-insert should succeed
                t.insert_tag((x, 42));
                t.insert_tag((x, 42));
                assert!(t.canonicalize());

                // Run analysis to fixpoint; simplify has not run yet
                let mut steps = 0;
                while t.step_analysis() {
                    steps += 1;
                    assert!(steps < 10, "analysis did not converge");
                }
                assert_ne!(t.find(sum), t.find(x));
                assert_ne!(t.find(csum), t.find(c2));

                // Now simplify runs and must see rows created across multiple analysis steps
                assert!(t.step_simplify());
                assert_eq!(t.find(sum), t.find(x));

                // Check csum == Num(5)
                let c5 = t.make();
                t.insert_num((5, c5));
                t.canonicalize();
                assert_eq!(t.find(csum), t.find(c5));

                // Subsumed Add(x, 0) and Add(2, 3) must NOT appear in serialize()
                let mut enodes = Vec::new();
                t.serialize(&mut enodes);
                assert!(
                    !enodes
                        .iter()
                        .any(|(node, _)| matches!(node, Enode::Add(..))),
                    "subsumed Add enodes leaked into serialize: {enodes:?}"
                );

                // Re-inserting Add(x, 0) preserves congruence closure and does NOT un-subsume it
                let sum2 = t.make();
                t.insert_add((x, z, sum2));
                t.canonicalize();
                assert_eq!(t.find(sum2), t.find(x));

                enodes.clear();
                t.serialize(&mut enodes);
                assert!(
                    !enodes
                        .iter()
                        .any(|(node, _)| matches!(node, Enode::Add(..))),
                    "re-inserted subsumed Add resurrected: {enodes:?}"
                );

                // Further analysis/simplify steps should be at fixpoint
                while t.step_analysis() {}
                assert!(!t.step_simplify());
            }

            #[test]
            #[should_panic(expected = "panic merge")]
            fn test_no_merge_conflict_panics() {
                let mut t = Theory::new();
                let x = t.make();
                t.insert_var((1, x));
                t.insert_tag((x, 10));
                t.canonicalize();
                t.insert_tag((x, 20));
                t.canonicalize();
            }

            #[test]
            fn test_reset_sync_get_and_multi_gap_iter_since() {
                let mut t = Theory::new();
                for _pass in 0..3 {
                    let x = t.make();
                    let z = t.make();
                    let sum = t.make();
                    t.insert_var((7, x));
                    t.insert_num((0, z));
                    t.insert_add((x, z, sum));
                    // Pre-seed bounds on x and z before syncing analysis
                    t.insert_bounds((x, Bounds { lo: -5, hi: 5 }));
                    t.insert_bounds((z, Bounds { lo: 0, hi: 0 }));
                    t.canonicalize();

                    // Verify flat-Vec unary FD `.get()`
                    assert_eq!(t.bounds_.get((x,)), Some(Bounds { lo: -5, hi: 5 }));
                    assert_eq!(t.bounds_.get((z,)), Some(Bounds { lo: 0, hi: 0 }));

                    // Advance analysis past tick 1 so it does not re-visit seeded Num(0),
                    // then insert a brand-new Num(3) on tick 2 and Num(4) on tick 3.
                    t.sync_analysis();
                    let c3 = t.make();
                    t.insert_num((3, c3));
                    t.canonicalize();
                    let c4 = t.make();
                    t.insert_num((4, c4));
                    t.canonicalize();

                    // analysis now has a multi-tick gap (since = 1, latest = 3) -> exercises by_ts
                    assert!(t.step_analysis());
                    assert_eq!(t.bounds_.get((c3,)), Some(Bounds { lo: 3, hi: 3 }));
                    assert_eq!(t.bounds_.get((c4,)), Some(Bounds { lo: 4, hi: 4 }));

                    // simplify has since = 0, latest = 4 -> exercises by_ts across all ticks
                    assert!(t.step_simplify());
                    assert_eq!(t.find(sum), t.find(x));

                    // Stats populated when feature "stats" is enabled
                    assert!(t.stats().canonicalize_calls > 0);
                    assert!(
                        t.stats()
                            .ruleset_steps
                            .get("analysis")
                            .copied()
                            .unwrap_or(0)
                            >= 1
                    );

                    // Reset preserves buffers and clears all state cleanly
                    t.reset();
                    assert_eq!(t.uf.expr_.len(), 0);
                    assert_eq!(t.bounds_.get((x,)), None);
                    assert_eq!(t.stats().canonicalize_calls, 0);
                }
            }
        }

        mod phase1_clone_snapshots_typed_api_strings {
            use oatlog::runtime::EclassProvider;

            oatlog::compile_egraph_strict!((
                (datatype Expr
                    (Num i64)
                    (Var String)
                    (Add Expr Expr)
                )
                (function weight (Expr) i64 :merge (max old new))

                (let x (Var "compile_time_x"))
                (push)
                (let temp (Num 999))
                (pop)
                (let one (Num 1))
                (rewrite (Add a b) (Add b a))
            ));

            #[test]
            fn test_clone_push_pop_and_snapshots() {
                let mut theory = Theory::new();
                // `temp` was popped during Theory::new()
                assert_eq!(theory.iter_num().count(), 1);

                let n10 = theory.make_num(10);
                let n20 = theory.make_num(20);
                let sum = theory.make_add(n10, n20);
                theory.set_weight(sum, 5);
                theory.canonicalize();

                assert_eq!(theory.get_weight(sum), Some(5));
                assert_eq!(theory.get_add(n10, n20), Some(theory.find(sum)));

                // Snapshot + push/pop
                let snap = theory.snapshot();
                theory.push();
                let n30 = theory.make_num(30);
                theory.set_weight(sum, 42);
                theory.canonicalize();
                assert_eq!(theory.get_weight(sum), Some(42));
                assert_eq!(theory.get_num(30), Some(theory.find(n30)));

                assert!(theory.pop());
                assert!(!theory.pop());
                assert_eq!(theory.get_weight(sum), Some(5));
                assert_eq!(theory.get_num(30), None);

                // Clone + restore
                let mut cloned = theory.clone();
                let n77 = cloned.make_num(77);
                cloned.canonicalize();
                assert_eq!(cloned.get_num(77), Some(cloned.find(n77)));
                assert_eq!(theory.get_num(77), None);

                cloned.restore(snap);
                assert_eq!(cloned.get_num(77), None);
                assert_eq!(cloned.get_weight(sum), Some(5));
            }

            #[test]
            fn test_typed_api_and_runtime_strings() {
                let mut t = Theory::new();
                // Compile-time literal is already interned and resolvable
                let ct_id = t.intern_str("compile_time_x");
                assert_eq!(t.resolve_str(ct_id), "compile_time_x");
                assert_eq!(t.try_resolve_str(ct_id), Some("compile_time_x"));
                assert!(t.get_var(ct_id).is_some());

                // Runtime interned string does not collide with compile-time string
                let rt_id = t.intern_str("runtime_y");
                assert_ne!(ct_id, rt_id);
                assert_eq!(t.resolve_str(rt_id), "runtime_y");

                let v = t.make_var(rt_id);
                t.canonicalize();
                assert_eq!(t.get_var(rt_id), Some(t.find(v)));
                assert_eq!(t.iter_var().count(), 2);
            }

            #[cfg(feature = "serde")]
            #[test]
            fn test_serde_json_roundtrip() {
                let mut t = Theory::new();
                let a = t.make_num(7);
                let b = t.make_num(8);
                let sum = t.make_add(a, b);
                t.set_weight(sum, 15);
                t.canonicalize();
                while t.step() {}

                let json = serde_json::to_string(&t).expect("serialize Theory to JSON");
                let mut restored: Theory =
                    serde_json::from_str(&json).expect("deserialize Theory from JSON");
                assert_eq!(restored.get_weight(sum), Some(15));
                assert_eq!(restored.get_add(b, a), Some(restored.find(sum)));
                let ct = restored.intern_str("compile_time_x");
                assert_eq!(restored.resolve_str(ct), "compile_time_x");
            }
        }

        mod phase1_datatypes_panic_f64_i64 {
            use oatlog::runtime::{EclassProvider, OrdF64};

            oatlog::compile_egraph_strict!((
                (datatype*
                    (Expr
                        (FVal f64)
                        (IVal i64)
                        (Block Stmt Expr)
                    )
                    (Stmt
                        (Assign i64 Expr)
                        (Noop)
                    )
                )
                (relation flag (i64))
                (relation trigger-panic (i64))

                (rule ((= e (FVal x)) (< x 0.0))
                      ((union e (FVal (abs x)))))
                (rule ((= e (IVal n)) (< n 0))
                      ((union e (IVal (abs n)))
                       (flag (neg n))))
                (rule ((= e (Block (Assign k (IVal n)) body)) (>= n 10))
                      ((flag (+ k n))))
                (rule ((trigger-panic n))
                      ((panic "triggered rule panic")))
            ));

            #[test]
            fn test_mutually_recursive_datatypes_and_primitives() {
                let mut t = Theory::new();
                let neg_f = t.make_f_val(OrdF64(-3.5));
                let pos_f = t.make_f_val(OrdF64(3.5));
                let neg_i = t.make_i_val(-12);
                let pos_i = t.make_i_val(12);
                let stmt = t.make_assign(5, pos_i);
                let _blk = t.make_block(stmt, pos_f);
                t.canonicalize();

                while t.step() {}
                assert_eq!(t.find(neg_f), t.find(pos_f));
                assert_eq!(t.find(neg_i), t.find(pos_i));
                let flags: Vec<i64> = t.iter_flag().map(|(x,)| x).collect();
                assert!(flags.contains(&12));
                assert!(flags.contains(&17));
            }

            #[test]
            #[should_panic(expected = "triggered rule panic")]
            fn test_rule_panic_action() {
                let mut t = Theory::new();
                t.insert_trigger_panic((1,));
                t.canonicalize();
                t.step();
            }
        }

        mod phase2_costs_and_dag_extraction {
            use oatlog::runtime::{CostFunction, EclassProvider};

            oatlog::compile_egraph_strict!((
                (datatype Expr
                    (Num i64 :cost 1)
                    (Add Expr Expr :cost 2)
                    (Mul Expr Expr :cost 10)
                    (Temp Expr :unextractable)
                )
                // Create a cycle: Add(x, y) == Add(y, x) and Temp(x) == x
                (rewrite (Add a b) (Add b a))
                (rewrite (Mul a (Num 2)) (Add a a))
                (rule ((= e (Temp x))) ((union e x)))
            ));

            struct PreferMulCost;
            impl CostFunction<Enode, Eclass> for PreferMulCost {
                type Cost = u64;
                fn cost(
                    &mut self,
                    enode: Enode,
                    mut costs: impl FnMut(Eclass) -> u64,
                ) -> Option<u64> {
                    use oatlog::runtime::EnodeInputs as _;
                    let base = match enode {
                        Enode::Num(_) | Enode::Mul(_, _) => 1,
                        Enode::Add(_, _) => 100,
                        Enode::Temp(_) => return None,
                    };
                    Some(
                        enode
                            .inputs()
                            .into_iter()
                            .fold(base, |acc, c| acc.saturating_add(costs(c))),
                    )
                }
            }

            #[test]
            fn test_costs_unextractable_custom_cost_and_dag() {
                let mut t = Theory::new();
                let n5 = t.make_num(5);
                let n2 = t.make_num(2);
                let prod = t.make_mul(n5, n2);
                let tmp = t.make_temp(prod);
                let big = t.make_add(tmp, tmp);
                t.canonicalize();
                while t.step() {}

                // Default extraction must pick Add(Num(5), Num(5)) (cost 4) over Mul(Num(5), Num(2)) (cost 12),
                // and must never emit :unextractable Temp.
                let tree = t.extract(prod).expect("extractable");
                assert_eq!(
                    tree,
                    ExtractExpr::Add(Box::new(ExtractExpr::Num(5)), Box::new(ExtractExpr::Num(5)))
                );

                // Custom CostFunction prefers Mul over Add
                let mul_tree = t
                    .extract_with_cost(prod, &mut PreferMulCost)
                    .expect("custom extract");
                assert_eq!(
                    mul_tree,
                    ExtractExpr::Mul(Box::new(ExtractExpr::Num(5)), Box::new(ExtractExpr::Num(2)))
                );

                // DAG extraction deduplicates shared subexpressions:
                // big = Add(tmp, tmp) = Add(Add(5, 5), Add(5, 5)) -> only 3 unique DAG nodes:
                // Num(5), Add(0, 0), Add(1, 1)
                let dag = t.extract_dag(big).expect("dag extract");
                assert_eq!(
                    dag.nodes.len(),
                    3,
                    "expected 3 shared DAG nodes, got {dag:?}"
                );
                assert_eq!(dag.roots.len(), 1);

                // Multi-root DAG extraction shares subgraphs across roots
                let prod_r = t.find(prod);
                let big_r = t.find(big);
                let multi = t
                    .extract_many_dag_with_cost(
                        [Eclass::from(prod_r), Eclass::from(big_r)],
                        &mut oatlog::runtime::DefaultCost,
                    )
                    .expect("multi-root dag");
                assert_eq!(multi.roots.len(), 2);
                assert_eq!(multi.nodes.len(), 3);
            }
        }

        mod phase2_budgets_stats_backoff {
            use oatlog::runtime::{BackoffScheduler, RunBudget, StopReason, TheoryStats};

            oatlog::compile_egraph_strict!((
                (datatype Nat
                    (Zero)
                    (Succ Nat)
                )
                (rule ((= x (Succ y)))
                      ((Succ x))
                      :name "grow")
            ));

            #[test]
            fn test_budget_limits_and_stats() {
                // StepLimit
                let mut t = Theory::new();
                let z = t.make_zero();
                let _s = t.make_succ(z);
                t.canonicalize();
                let rep = t.run_with_budget(&RunBudget::new().with_max_steps(3));
                assert_eq!(rep.stop_reason, StopReason::StepLimit);
                assert_eq!(rep.stats.steps, 3);
                assert!(rep.stats.matches >= 3);
                assert!(rep.stats.rule_matches.get("grow").copied().unwrap_or(0) >= 3);

                // NodeLimit
                let mut t2 = Theory::new();
                let z2 = t2.make_zero();
                let _s2 = t2.make_succ(z2);
                t2.canonicalize();
                let rep2 = t2.run_with_budget(&RunBudget::new().with_max_nodes(5));
                assert_eq!(rep2.stop_reason, StopReason::NodeLimit);

                // MatchLimit
                let mut t3 = Theory::new();
                let z3 = t3.make_zero();
                let _s3 = t3.make_succ(z3);
                t3.canonicalize();
                let rep3 = t3.run_with_budget(&RunBudget::new().with_max_matches(2));
                assert_eq!(rep3.stop_reason, StopReason::MatchLimit);

                // Manual step_with_stats + BackoffScheduler
                let mut stats = TheoryStats::new();
                let mut sched = BackoffScheduler::new(2, 1);
                assert!(sched.should_run("grow"));
                sched.record_matches("grow", 3); // exceeds initial_match_limit (2) -> banned
                sched.next_iteration(); // fast-forwards to unban since "grow" is only tracked ruleset
                assert!(sched.should_run("grow"));
                assert!(sched.iteration() >= 2);
                t3.step_with_stats(&mut stats);
                assert_eq!(stats.steps, 1);
            }
        }

        mod phase2_schedules_checks_actions_delete {
            use oatlog::runtime::EclassProvider;

            oatlog::compile_egraph_strict!((
                (datatype Expr
                    (Num i64)
                    (Add Expr Expr)
                )
                (function score (Expr) i64 :merge (max old new))
                (relation active (Expr))
                (relation done (i64))

                (ruleset grow)
                (ruleset cleanup)

                (rule ((active x) (= x (Num n)) (< n 5))
                      ((let next (Num (+ n 1)))
                       (active next)
                       (delete (active x))
                       (set (score next) (+ n 10)))
                      :ruleset grow)

                (rule ((active x) (= x (Num 5)))
                      ((done 5)
                       (delete (score x)))
                      :ruleset cleanup)

                (let n0 (Num 0))
                (let n0_alias (Num 100))
                (union n0 n0_alias)
                (active n0)
                (set (score n0) 1)

                (run-schedule
                    (seq
                        (saturate (run grow :until (active (Num 5))))
                        (repeat 2 (run cleanup))
                    )
                )

                (check (done 5))
                (check (= (Num 0) (Num 100)))
                (fail (check (active (Num 0))))
                (fail (check (= (score (Num 5)) 15)))
            ));

            #[test]
            fn test_schedules_checks_and_delete() {
                let mut t = Theory::new();
                // All (check ...) and (fail (check ...)) inside Theory::new() already succeeded!
                assert_eq!(t.iter_done().collect::<Vec<_>>(), vec![(5,)]);
                // n0 == n0_alias from top-level (union ...)
                let n0 = t.get_num(0).unwrap();
                let n100 = t.get_num(100).unwrap();
                assert_eq!(t.find(n0), t.find(n100));

                // score(Num(5)) was deleted by cleanup rule; verify re-insertion after delete works!
                let n5 = t.get_num(5).unwrap();
                assert_eq!(t.get_score(n5), None);
                t.set_score(n5, 99);
                t.canonicalize();
                assert_eq!(t.get_score(n5), Some(99));

                // active(Num(0)) was deleted by grow rule; verify re-insertion works!
                t.insert_active((n0,));
                t.canonicalize();
                let n0_root = t.find(n0);
                let active_rows: Vec<_> = t.iter_active().collect();
                assert!(active_rows.into_iter().any(|(e,)| t.find(e) == n0_root));
            }
        }

        mod phase2_failing_check {
            oatlog::compile_egraph_strict!((
                (relation ok (i64))
                (check (ok 42))
            ));

            #[test]
            #[should_panic(expected = "check failed")]
            fn test_check_failure_panics() {
                let _theory: Theory = Theory::new();
            }
        }

        mod phase3_explanations {
            use oatlog::runtime::{EclassProvider, ProofStepReason};

            oatlog::compile_egraph_strict!((
                (datatype Expr
                    (Var i64)
                    (Add Expr Expr)
                    (Mul Expr Expr)
                )
                (rule ((= x (Var 1)) (= y (Var 2)))
                      ((union x y))
                      :name "v1_eq_v2")
                (rule ((= x (Var 2)) (= y (Var 3)))
                      ((union x y))
                      :name "v2_eq_v3")
            ));

            #[test]
            fn test_direct_transitive_and_congruence_explanations() {
                let mut t = Theory::new_with_explanations();
                assert!(t.explanations_enabled());

                let v1 = t.make_var(1);
                let v2 = t.make_var(2);
                let v3 = t.make_var(3);
                let c = t.make_var(10);
                let d = t.make_var(20);

                let add1 = t.make_add(v1, c);
                let add3 = t.make_add(v3, c);
                let mul1 = t.make_mul(add1, d);
                let mul3 = t.make_mul(add3, d);
                t.canonicalize();

                while t.step() {}
                assert_eq!(t.find(v1), t.find(v3));
                assert_eq!(t.find(add1), t.find(add3));
                assert_eq!(t.find(mul1), t.find(mul3));

                // 1. Direct rule proof: v1 == v2
                let ex_direct = t.explain(v1, v2).expect("direct explanation");
                assert_eq!(ex_direct.steps.len(), 1);
                assert_eq!(
                    ex_direct.steps[0].reason,
                    ProofStepReason::Rule("v1_eq_v2".to_owned())
                );

                // 2. Transitive proof: v1 == v3 via v2
                let ex_trans = t.explain(v1, v3).expect("transitive explanation");
                assert_eq!(ex_trans.steps.len(), 2);

                // 3. Nested congruence proof: Mul(Add(v1, c), d) == Mul(Add(v3, c), d)
                let ex_cong = t.explain(mul1, mul3).expect("congruence explanation");
                assert!(ex_cong.steps.len() >= 1);
                let flat = ex_cong.to_flat_string();
                assert!(
                    flat.contains("congruence on Mul"),
                    "expected Mul congruence in:\n{flat}"
                );
                assert!(
                    flat.contains("congruence on Add"),
                    "expected Add congruence in:\n{flat}"
                );
                assert!(
                    flat.contains("v1_eq_v2") && flat.contains("v2_eq_v3"),
                    "expected leaf rule proofs in:\n{flat}"
                );
            }
        }

        mod phase3_containers_vec_set_map {
            use oatlog::runtime::EclassProvider;

            oatlog::compile_egraph_strict!((
                (datatype*
                    (Expr
                        (Num i64)
                        (Call ExprVec)
                    )
                    (sort ExprVec (Vec Expr))
                )
                (sort IntVec (Vec i64))
                (sort IntSet (Set i64))
                (sort ExprSet (Set Expr))
                (sort ExprMap (Map Expr Expr))

                (function live (Expr) IntSet :merge (set-union old new))
                (relation vec-check (i64))
                (relation map-check (Expr))

                // Exercise Vec ops in rules
                (let iv (vec-of 10 20 30))
                (rule ((= n (vec-length iv)) (= first (vec-get iv 0)) (vec-contains iv 20) (vec-not-contains iv 99))
                      ((vec-check (+ n first))))

                // Exercise Set lattice merge
                (let e1 (Num 1))
                (let e2 (Num 2))
                (set (live e1) (set-of 1 2))
                (set (live e1) (set-of 2 3))

                // Exercise symbolic Vec congruence: Call([e1, e2]) vs Call([e3, e2]) when e1 == e3
                (let e3 (Num 3))
                (let ev1 (vec-of e1 e2))
                (let ev2 (vec-of e3 e2))
                (let c1 (Call ev1))
                (let c2 (Call ev2))

                // Exercise symbolic Set canonicalization: {e1, e3} shrinks when e1 == e3
                (let es (set-of e1 e3))
                (let es_single (set-of e1))

                // Exercise symbolic Map canonicalization: {e1 -> v_a, e3 -> v_b} merges keys & unifies v_a == v_b
                (let va (Num 100))
                (let vb (Num 200))
                (let m0 (map-empty))
                (let m1 (map-insert m0 e1 va))
                (let m2 (map-insert m1 e3 vb))

                (rule ((= v (map-get m2 e1)) (map-contains m2 e1))
                      ((map-check v)))
            ));

            #[test]
            fn test_vec_set_map_containers_and_canonicalization() {
                let mut t = Theory::new();
                while t.step() {}

                // Primitive Vec ops ran in rule: length 3 + first 10 == 13
                assert_eq!(t.iter_vec_check().collect::<Vec<_>>(), vec![(13,)]);

                // Set lattice merge: {1, 2} U {2, 3} == {1, 2, 3}
                let e1 = t.get_num(1).unwrap();
                let e2 = t.get_num(2).unwrap();
                let e3 = t.get_num(3).unwrap();
                let live_id = t.get_live(e1).expect("live set");
                assert_eq!(t.get_int_set(live_id), &[1, 2, 3]);

                // Before unioning e1 and e3, Call([e1, e2]) != Call([e3, e2])
                let ev1 = t.intern_expr_vec([e1, e2]);
                let ev2 = t.intern_expr_vec([e3, e2]);
                let c1 = t.get_call(ev1).unwrap();
                let c2 = t.get_call(ev2).unwrap();
                assert_ne!(t.find(ev1), t.find(ev2));
                assert_ne!(t.find(c1), t.find(c2));

                let es = t.intern_expr_set([e1, e3]);
                let es_single = t.intern_expr_set([e1]);
                assert_eq!(t.get_expr_set(es).len(), 2);
                assert_ne!(t.find(es), t.find(es_single));

                let va = t.get_num(100).unwrap();
                let vb = t.get_num(200).unwrap();
                assert_ne!(t.find(va), t.find(vb));
                let m_id = t.intern_expr_map([(e3, vb), (e1, va)]);
                assert_eq!(t.get_expr_map(m_id).len(), 2);

                // Now union e1 == e3 and canonicalize!
                t.union(e1, e3);
                t.canonicalize();

                // 1. Symbolic Vecs canonicalized & unified, propagating congruence to Call!
                assert_eq!(t.find(ev1), t.find(ev2));
                assert_eq!(t.find(c1), t.find(c2));
                let e1_r = t.find(e1);
                let e2_r = t.find(e2);
                assert_eq!(t.get_expr_vec(ev1), &[e1_r, e2_r]);

                // 2. Symbolic Set shrunk from 2 elements to 1 and unified with singleton set!
                assert_eq!(t.find(es), t.find(es_single));
                assert_eq!(t.get_expr_set(es), &[e1_r]);

                // 3. Symbolic Map merged colliding keys e1 & e3 AND unified their symbolic values va == vb!
                let va_r = t.find(va);
                assert_eq!(va_r, t.find(vb));
                assert_eq!(t.get_expr_map(m_id), &[(e1_r, va_r)]);

                // Primitive Rust intern/get API
                let pv = t.intern_int_vec([4, 5, 6]);
                assert_eq!(t.get_int_vec(pv), &[4, 5, 6]);
            }

            #[cfg(feature = "serde")]
            #[test]
            fn test_containers_serde_json_roundtrip() {
                let mut t = Theory::new();
                while t.step() {}
                let e1 = t.get_num(1).unwrap();
                let json = serde_json::to_string(&t).expect("serialize container Theory");
                let mut restored: Theory =
                    serde_json::from_str(&json).expect("deserialize container Theory");
                let live_id = restored.get_live(e1).expect("live set after serde");
                assert_eq!(restored.get_int_set(live_id), &[1, 2, 3]);
            }
        }

        mod unary_rel_clear_and_u32 {
            use oatlog::runtime::{EclassProvider, RelationElement, ReprU32};

            #[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
            #[cfg_attr(
                feature = "serde",
                derive(oatlog::runtime::serde::Serialize, oatlog::runtime::serde::Deserialize),
                serde(crate = "oatlog::runtime::serde")
            )]
            pub struct OpCode(pub u32);

            impl RelationElement for OpCode {
                const MIN_ID: Self = Self(0);
                const MAX_ID: Self = Self(u32::MAX);
            }
            impl ReprU32 for OpCode {
                fn into_u32(self) -> u32 {
                    self.0
                }
            }

            oatlog::compile_egraph_strict!(
                (
                    (extern-sort OpCode "OpCode" :repr-u32)
                    (datatype Node
                        (Leaf u32)
                        (Bin OpCode Node Node)
                    )
                    (relation Mark (Node))
                    (relation Pair (Node Node u32))
                    (ruleset prop)
                    (rule ((= n (Bin op a b)) (Mark a) (Mark b))
                          ((Mark n) (Pair a b (to-u32 1)))
                          :ruleset prop)
                )
            );

            #[test]
            fn test_unary_rel_retain_clear_and_repr_u32() {
                let mut t = Theory::new();
                let a = t.make();
                let b = t.make();
                let c = t.make();
                t.insert_leaf((1u32, a));
                t.insert_leaf((2u32, b));
                t.insert_bin((OpCode(10), a, b, c));
                t.insert_mark((a,));
                t.insert_mark((b,));
                t.canonicalize();

                assert!(t.mark_.contains((a,)));
                assert!(!t.mark_.contains((c,)));
                assert!(t.step_prop());
                assert!(t.mark_.contains((c,)));
                assert!(t.pair_.contains((a, b, 1u32)));

                t.pair_.retain_rows(|(x, _, _)| x != a);
                assert!(!t.pair_.contains((a, b, 1u32)));

                t.mark_.clear_rows();
                assert!(!t.mark_.contains((a,)));
                assert!(!t.mark_.contains((c,)));
            }
        }

        mod phase3_features {
            use oatlog::runtime::{EclassProvider, RelationElement, ReprU32, extract_bellman_ford};

            #[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
            #[cfg_attr(
                feature = "serde",
                derive(oatlog::runtime::serde::Serialize, oatlog::runtime::serde::Deserialize),
                serde(crate = "oatlog::runtime::serde")
            )]
            pub struct Tag(pub u32);
            impl RelationElement for Tag {
                const MIN_ID: Self = Self(0);
                const MAX_ID: Self = Self(u32::MAX);
            }
            impl ReprU32 for Tag {
                fn into_u32(self) -> u32 {
                    self.0
                }
            }

            pub const TAG_ADD: Tag = Tag(1);
            pub const TAG_MUL: Tag = Tag(2);

            #[derive(Default)]
            pub struct MyCtx {
                pub evals: Vec<i64>,
            }
            impl MyCtx {
                fn intern(&mut self, v: i64) -> u32 {
                    if let Some(i) = self.evals.iter().position(|&x| x == v) {
                        return i as u32;
                    }
                    let id = self.evals.len() as u32;
                    self.evals.push(v);
                    id
                }
                fn get(&self, id: u32) -> i64 {
                    self.evals[id as usize]
                }
            }

            oatlog::compile_egraph_strict!(
                (
                    (extern-context "MyCtx")
                    (extern-sort Tag "Tag" :repr-u32)
                    (extern-const $Add Tag "TAG_ADD")
                    (extern-const $Mul Tag "TAG_MUL")
                    (datatype Expr
                        (Val u32)
                        (Bin Tag Expr Expr)
                        (Aux Expr :unextractable)
                    )
                )
                {
                    #[prim_func(name = "eval-bin")]
                    fn eval_bin(ctx: &mut MyCtx, op: Tag, a: u32, b: u32) -> Option<u32> {
                        let va = ctx.get(a);
                        let vb = ctx.get(b);
                        let res = match op {
                            TAG_ADD => va.checked_add(vb)?,
                            TAG_MUL => va.checked_mul(vb)?,
                            _ => return None,
                        };
                        Some(ctx.intern(res))
                    }

                    #[prim_func(name = "is-zero-val")]
                    fn is_zero_val(ctx: &MyCtx, id: u32) -> bool {
                        ctx.get(id) == 0
                    }

                    #[prim_func(name = "zero-id")]
                    fn zero_id(ctx: &mut MyCtx) -> u32 {
                        ctx.intern(0)
                    }
                }
                (
                    (let $zero (Val (zero-id)))
                    (function helper (Expr) Expr :no-merge)
                    (ruleset fold)

                    // Exercises match dispatch on $Add vs $Mul + Option/bool/ctx prim_funcs
                    (rule ((= e (Bin $Add a (Val v))) (is-zero-val v))
                          ((union e a) (subsume (Bin $Add a (Val v))))
                          :ruleset fold)
                    (rule ((= e (Bin $Mul a (Val v))) (is-zero-val v))
                          ((union e $zero) (subsume (Bin $Mul a (Val v))))
                          :ruleset fold)
                    (rule ((= e (Bin op (Val a) (Val b))) (= r (eval-bin op a b)))
                          ((union e (Val r)) (subsume (Bin op (Val a) (Val b))))
                          :ruleset fold)
                )
            );

            #[test]
            fn test_phase3_const_context_typed_enode_and_extract() {
                let mut ctx = MyCtx::default();
                let mut t = Theory::new(&mut ctx);

                let z = t.global_zero();
                let id2 = ctx.intern(2);
                let id3 = ctx.intern(3);
                let c2 = t.make();
                let c3 = t.make();
                let add = t.make();
                let mul0 = t.make();
                let aux = t.make();
                t.insert_val((id2, c2));
                t.insert_val((id3, c3));
                t.insert_bin((TAG_ADD, c2, c3, add));
                t.insert_bin((TAG_MUL, add, z, mul0));
                t.insert_aux((c2, aux));
                t.insert_helper((c2, c3));
                t.canonicalize(&mut ctx);

                while t.step_fold(&mut ctx) {}

                assert_eq!(t.find(mul0), t.find(z));

                // Typed ExprEnode must exclude :unextractable Aux and (function helper)
                let mut enodes: Vec<(ExprEnode, Expr)> = Vec::new();
                t.for_each_expr_enode(|ec, node| {
                    // Exhaustive match over ONLY Val and Bin (Aux and Helper must not exist)
                    match node {
                        ExprEnode::Val(_) | ExprEnode::Bin(_, _, _) => {}
                    }
                    enodes.push((node, ec));
                });
                assert_eq!(enodes.len(), t.expr_enode_count());

                let best =
                    extract_bellman_ford(
                        t.uf.expr_.len(),
                        &enodes,
                        |_ec, node, costs| match node {
                            ExprEnode::Val(_) => Some(1u64),
                            ExprEnode::Bin(_, a, b) => {
                                Some(10u64 + costs[a.0 as usize]? + costs[b.0 as usize]?)
                            }
                        },
                    );
                let add_root = t.find(add);
                let Some((cost, ExprEnode::Val(res_id))) = best[add_root.0 as usize] else {
                    panic!("expected folded Val(5)");
                };
                assert_eq!(cost, 1);
                assert_eq!(ctx.get(res_id), 5);

                // Reset with context
                t.reset(&mut ctx);
                assert_eq!(t.expr_enode_count(), 1); // just global $zero
            }
        }

        mod phase4_features {
            use oatlog::runtime::EclassProvider;

            oatlog::compile_egraph_strict!(
                (
                    (datatype*
                        (Expr
                            (Num i64)
                            (Add Expr Expr)
                            (Sum ExprVec)
                        )
                        (sort ExprVec (Vec Expr))
                    )
                    (let $zero (Num 0))

                    (ruleset simplify)
                    (ruleset vec_rules)

                    // Symmetric premise sugar via `any-of`
                    (rule ((any-of ((= e (Add a $zero))) ((= e (Add $zero a)))))
                          ((union e a))
                          :ruleset simplify)

                    // Vec primitives in rules: singleton Sum([x]) -> x
                    (rule ((= e (Sum xs)) (= 1 (vec-length xs)) (= x (vec-get xs 0)))
                          ((union e x))
                          :ruleset vec_rules)

                    // Compiled named schedule
                    (schedule settle (saturate (seq (saturate simplify) (saturate vec_rules))))
                )
            );

            #[test]
            fn test_phase4_vec_congruence_schedule_and_any_of() {
                let mut t = Theory::new();
                let z = t.global_zero();
                let n5 = t.make();
                let add_l = t.make();
                let add_r = t.make();
                t.insert_num((5, n5));
                t.insert_add((z, n5, add_l));
                t.insert_add((n5, z, add_r));
                t.canonicalize();

                // Intern two vectors whose elements are not yet equal: [add_l, n5] and [add_r, n5]
                let v1 = t.intern_expr_vec([add_l, n5]);
                let v2 = t.intern_expr_vec([add_r, n5]);
                assert_ne!(v1, v2);
                let s1 = t.make();
                let s2 = t.make();
                t.insert_sum((v1, s1));
                t.insert_sum((v2, s2));

                // Singleton vector [add_l] should collapse via vec-length/vec-get rule
                let v_single = t.intern_expr_vec([add_l]);
                let s_single = t.make();
                t.insert_sum((v_single, s_single));
                t.canonicalize();

                assert!(t.run_settle());
                assert!(!t.run_settle());

                // Both `any-of` branches fired
                assert_eq!(t.find(add_l), t.find(n5));
                assert_eq!(t.find(add_r), t.find(n5));
                // Vec congruence merged v1 and v2, and therefore Sum(v1) and Sum(v2)
                assert_eq!(t.find(v1), t.find(v2));
                assert_eq!(t.find(s1), t.find(s2));
                // Stored elements inside VecArena are canonicalized in place
                let canon_n5 = t.find(n5);
                let v1_root = t.find(v1);
                assert_eq!(t.get_expr_vec(v1_root), &[canon_n5, canon_n5]);
                // Singleton Sum([add_l]) simplified to n5
                assert_eq!(t.find(s_single), canon_n5);

                // Reset clears VecArena cleanly
                t.reset();
                let v_after = t.intern_expr_vec([]);
                assert_eq!(t.get_expr_vec(v_after), &[]);
            }
        }

        mod phase5_analysis_and_early_skip {
            use super::Bounds;
            use oatlog::runtime::EclassProvider;

            #[derive(Default)]
            pub struct Ctx {
                pub param_bounds: Vec<Bounds>,
            }

            oatlog::compile_egraph_strict!(
                (
                    (extern-context "Ctx")
                    (extern-sort Bounds "super::Bounds")
                    (datatype Expr
                        (Num i64)
                        (Param i64)
                        (Add Expr Expr)
                        (Mul Expr Expr)
                        (Opaque i64)
                    )
                )
                {
                    #[prim_func(name = "bounds-meet")]
                    fn bounds_meet(a: Bounds, b: Bounds) -> Bounds {
                        Bounds {
                            lo: a.lo.max(b.lo),
                            hi: a.hi.min(b.hi),
                        }
                    }

                    #[prim_func(name = "make-num")]
                    fn make_num(n: i64) -> Bounds {
                        let v = n as i32;
                        Bounds { lo: v, hi: v }
                    }

                    #[prim_func(name = "make-param")]
                    fn make_param(ctx: &Ctx, slot: i64) -> Option<Bounds> {
                        ctx.param_bounds.get(slot as usize).copied()
                    }

                    #[prim_func(name = "make-add")]
                    fn make_add(a: Bounds, b: Bounds) -> Bounds {
                        Bounds {
                            lo: a.lo.saturating_add(b.lo),
                            hi: a.hi.saturating_add(b.hi),
                        }
                    }

                    #[prim_func(name = "make-mul")]
                    fn make_mul(_aid: Expr, a: Bounds, _bid: Expr, b: Bounds) -> Bounds {
                        let p1 = a.lo.saturating_mul(b.lo);
                        let p2 = a.lo.saturating_mul(b.hi);
                        let p3 = a.hi.saturating_mul(b.lo);
                        let p4 = a.hi.saturating_mul(b.hi);
                        Bounds {
                            lo: p1.min(p2).min(p3).min(p4),
                            hi: p1.max(p2).max(p3).max(p4),
                        }
                    }

                    #[prim_func(name = "is-const-zero")]
                    fn is_const_zero(b: Bounds) -> bool {
                        b.lo == 0 && b.hi == 0
                    }

                    #[prim_func(name = "exact-val")]
                    fn exact_val(b: Bounds) -> Option<i64> {
                        (b.lo == b.hi).then_some(i64::from(b.lo))
                    }
                }
                (
                    (analysis bounds (Expr) Bounds
                        :merge (bounds-meet old new)
                        :on-insert (
                            (Num make-num)
                            (Param make-param)
                            (Add make-add)
                            (Mul make-mul)
                        ))

                    (relation tag (Expr))
                    (relation tagged-zero (Expr))

                    (ruleset simplify)
                    (ruleset tagger)

                    // Uses analysis table in semi-naive rule: x + 0 -> x
                    (rule ((= e (Add a b)) (= bb (bounds b)) (is-const-zero bb))
                          ((union e a))
                          :ruleset simplify)

                    // Constant fold any expression whose analysis bounds collapse to a point
                    (rule ((= e (Add a b)) (= be (bounds e)) (= c (exact-val be)))
                          ((union e (Num c)))
                          :ruleset simplify)

                    // Disjoint ruleset that only watches `tag` (exercises dirty-table early skip)
                    (rule ((tag e) (= be (bounds e)) (is-const-zero be))
                          ((tagged-zero e))
                          :ruleset tagger)
                )
            );

            #[test]
            fn test_eager_analysis_union_tightening_and_early_skip() {
                let mut ctx = Ctx {
                    param_bounds: vec![Bounds { lo: -10, hi: 10 }],
                };
                let mut t = Theory::new(&mut ctx);

                // Build nested expression: Mul(Add(Param(0), Num(0)), Num(3))
                let p0 = t.make_param(0);
                let z = t.make_num(0);
                let n3 = t.make_num(3);
                let sum = t.make_add(p0, z);
                let prod = t.make_mul(sum, n3);
                assert!(t.canonicalize(&mut ctx));

                // Eager analysis populated all nodes in one canonicalize() with zero rule steps!
                assert_eq!(
                    t.bounds_.get_analysis(t.uf.expr_.find_imm(p0)),
                    Some(Bounds { lo: -10, hi: 10 })
                );
                assert_eq!(
                    t.bounds_.get_analysis(t.uf.expr_.find_imm(z)),
                    Some(Bounds { lo: 0, hi: 0 })
                );
                assert_eq!(
                    t.bounds_.get_analysis(t.uf.expr_.find_imm(sum)),
                    Some(Bounds { lo: -10, hi: 10 })
                );
                assert_eq!(
                    t.bounds_.get_analysis(t.uf.expr_.find_imm(prod)),
                    Some(Bounds { lo: -30, hi: 30 })
                );

                // `tagger` ruleset only watches `tag` and `bounds`; `tag` is empty so step_tagger returns false.
                assert!(!t.step_tagger(&mut ctx));
                // Calling step_tagger again when nothing changed hits dirty-table early skip.
                assert!(!t.step_tagger(&mut ctx));

                // Simplify collapses Add(p0, 0) -> p0.
                assert!(t.step_simplify(&mut ctx));
                assert_eq!(t.find(sum), t.find(p0));

                // Now union Param(0) with Num(2): tightening must propagate upward to `prod` = 6!
                let n2 = t.make_num(2);
                t.union(p0, n2);
                assert!(t.canonicalize(&mut ctx));
                assert_eq!(
                    t.bounds_.get_analysis(t.uf.expr_.find_imm(p0)),
                    Some(Bounds { lo: 2, hi: 2 })
                );
                assert_eq!(
                    t.bounds_.get_analysis(t.uf.expr_.find_imm(prod)),
                    Some(Bounds { lo: 6, hi: 6 })
                );

                // Test unhooked constructor `Opaque` later unioned with `Num(0)` propagates to parent `Add(Opaque, Num(0))`
                let op = t.make_opaque(99);
                let op_sum = t.make_add(op, z);
                assert!(t.canonicalize(&mut ctx));
                assert_eq!(t.bounds_.get_analysis(t.uf.expr_.find_imm(op)), None);
                assert_eq!(t.bounds_.get_analysis(t.uf.expr_.find_imm(op_sum)), None);

                t.union(op, z);
                assert!(t.canonicalize(&mut ctx));
                assert_eq!(
                    t.bounds_.get_analysis(t.uf.expr_.find_imm(op)),
                    Some(Bounds { lo: 0, hi: 0 })
                );
                assert_eq!(
                    t.bounds_.get_analysis(t.uf.expr_.find_imm(op_sum)),
                    Some(Bounds { lo: 0, hi: 0 })
                );

                // Now insert into `tag` -> dirty-table check sees `tag` modified and fires `tagger`!
                let op_sum_root = t.find(op_sum);
                t.insert_tag((op_sum_root,));
                assert!(t.canonicalize(&mut ctx));
                assert!(t.step_tagger(&mut ctx));
                assert!(t.tagged_zero_.contains((t.uf.expr_.find_imm(op_sum),)));

                // Reset cleanly clears analysis + timestamps
                t.reset(&mut ctx);
                assert_eq!(t.bounds_.get_analysis(p0), None);
                assert!(!t.step_simplify(&mut ctx));
                assert!(!t.step_tagger(&mut ctx));
            }
        }

        mod phase6_confluent_and_commutative {
            use oatlog::compile_egraph_strict;

            compile_egraph_strict!(
                (
                    (datatype Expr
                        (Num i64)
                        (Var i64)
                        (Add Expr Expr :commutative)
                        (Mul Expr Expr :commutative)
                        (Neg Expr)
                    )

                    (let $zero (Num 0))
                    (let $one (Num 1))

                    (ruleset simplify :confluent)

                    // Auto-subsuming rewrites in a :confluent ruleset fire automatically inside canonicalize()
                    (rewrite (Add a $zero) a :ruleset simplify)
                    (rewrite (Add $zero a) a :ruleset simplify)
                    (rewrite (Mul a $one) a :ruleset simplify)
                    (rewrite (Mul $one a) a :ruleset simplify)
                    (rewrite (Neg (Neg a)) a :ruleset simplify)
                    (rule ((= t (Add (Num a) (Num b))))
                          ((union t (Num (+ a b))) (subsume (Add (Num a) (Num b))))
                          :ruleset simplify)
                )
            );

            #[test]
            fn test_confluent_auto_settle_and_commutative_canonicalization() {
                let mut t = Theory::new();

                // Commutative canonicalization: Add(x, y) and Add(y, x) occupy a single canonical row!
                let x = t.make_var(1);
                let y = t.make_var(2);
                let s1 = t.make_add(x, y);
                let s2 = t.make_add(y, x);
                assert!(t.canonicalize());
                assert_eq!(t.find(s1), t.find(s2));
                assert_eq!(t.add_.len(), 1);
                // Both operand orders resolve via typed API get_add
                assert_eq!(t.get_add(x, y), Some(t.find(s1)));
                assert_eq!(t.get_add(y, x), Some(t.find(s1)));

                // Confluent ruleset settles automatically inside canonicalize() — no step_simplify() needed!
                // Mul(Add(Neg(Neg(x)), Num(0)), Num(1)) -> x, with every intermediate enode subsumed!
                let z = t.make_num(0);
                let one = t.make_num(1);
                let nn = t.make_neg(x);
                let nnn = t.make_neg(nn);
                let sum0 = t.make_add(nnn, z);
                let prod1 = t.make_mul(sum0, one);
                assert!(t.canonicalize());
                assert_eq!(t.find(prod1), t.find(x));
                // Subsumed Add(x, 0) and Mul(x, 1) were removed from live tables:
                assert_eq!(t.add_.len(), 1); // only Add(x, y) remains!
                assert_eq!(t.mul_.len(), 0);

                // Constant folding via confluent rule + union chaining:
                // Union y with Num(4) and x with Num(3) -> Add(x, y) folds to Num(7) automatically!
                let n3 = t.make_num(3);
                let n4 = t.make_num(4);
                t.union(x, n3);
                t.union(y, n4);
                assert!(t.canonicalize());
                let n7 = t.get_num(7).expect("confluent rule folded 3 + 4 -> 7");
                assert_eq!(t.find(s1), t.find(n7));
                // Add(3, 4) was subsumed too!
                assert_eq!(t.add_.len(), 0);
                // Calling canonicalize() again does nothing (confluent ruleset skips in O(1))
                assert!(!t.canonicalize());
            }
        }

        mod phase7_eager_confluent_hooks {
            use oatlog::compile_egraph_strict;
            use oatlog::runtime::Relation;

            #[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
            #[cfg_attr(
                feature = "serde",
                derive(oatlog::runtime::serde::Serialize, oatlog::runtime::serde::Deserialize)
            )]
            #[cfg_attr(feature = "serde", serde(crate = "oatlog::runtime::serde"))]
            pub struct ValMeta {
                const_val: Option<i64>,
            }
            impl oatlog::runtime::RelationElement for ValMeta {
                const MIN_ID: Self = Self { const_val: None };
                const MAX_ID: Self = Self {
                    const_val: Some(i64::MAX),
                };
            }

            compile_egraph_strict!(
                (
                    (extern-sort ValMeta "ValMeta")
                    (datatype Expr
                        (Num i64)
                        (Var i64)
                        (Add Expr Expr :commutative)
                        (Mul Expr Expr :commutative)
                    )
                )
                {
                    #[prim_func(name = "merge-val")]
                    fn merge_val(a: ValMeta, b: ValMeta) -> ValMeta {
                        ValMeta {
                            const_val: a.const_val.or(b.const_val),
                        }
                    }

                    #[prim_func(name = "meta-num")]
                    fn meta_num(v: i64) -> ValMeta {
                        ValMeta { const_val: Some(v) }
                    }

                    #[prim_func(name = "meta-var")]
                    fn meta_var(_v: i64) -> ValMeta {
                        ValMeta { const_val: None }
                    }

                    #[prim_func(name = "meta-add")]
                    fn meta_add(a: ValMeta, b: ValMeta) -> ValMeta {
                        ValMeta {
                            const_val: a.const_val.zip(b.const_val).map(|(x, y)| x + y),
                        }
                    }

                    #[prim_func(name = "meta-mul")]
                    fn meta_mul(a: ValMeta, b: ValMeta) -> ValMeta {
                        ValMeta {
                            const_val: a.const_val.zip(b.const_val).map(|(x, y)| x * y),
                        }
                    }

                    #[prim_func(name = "simp-add-id")]
                    fn simp_add_id(a: Expr, ma: ValMeta, b: Expr, mb: ValMeta) -> Option<Expr> {
                        if mb.const_val == Some(0) {
                            return Some(a);
                        }
                        if ma.const_val == Some(0) {
                            return Some(b);
                        }
                        None
                    }

                    #[prim_func(name = "simp-add-const")]
                    fn simp_add_const(ma: ValMeta, mb: ValMeta) -> Option<i64> {
                        ma.const_val.zip(mb.const_val).map(|(x, y)| x + y)
                    }

                    #[prim_func(name = "simp-mul-id")]
                    fn simp_mul_id(a: Expr, ma: ValMeta, b: Expr, mb: ValMeta) -> Option<Expr> {
                        if mb.const_val == Some(1) {
                            return Some(a);
                        }
                        if ma.const_val == Some(1) {
                            return Some(b);
                        }
                        None
                    }

                    #[prim_func(name = "simp-mul-const")]
                    fn simp_mul_const(ma: ValMeta, mb: ValMeta) -> Option<i64> {
                        if ma.const_val == Some(0) || mb.const_val == Some(0) {
                            return Some(0);
                        }
                        ma.const_val.zip(mb.const_val).map(|(x, y)| x * y)
                    }
                }
                (
                    (analysis val-meta (Expr) ValMeta
                        :merge (merge-val old new)
                        :on-insert (
                            (Num meta-num)
                            (Var meta-var)
                            (Add meta-add)
                            (Mul meta-mul)
                        ))

                    (ruleset simplify :confluent)

                    (rule ((= t (Add a b)) (= ma (val-meta a)) (= mb (val-meta b)) (= r (simp-add-id a ma b mb)))
                          ((union t r) (subsume (Add a b)))
                          :ruleset simplify)
                    (rule ((= t (Add a b)) (= ma (val-meta a)) (= mb (val-meta b)) (= c (simp-add-const ma mb)))
                          ((union t (Num c)) (subsume (Add a b)))
                          :ruleset simplify)
                    (rule ((= t (Mul a b)) (= ma (val-meta a)) (= mb (val-meta b)) (= r (simp-mul-id a ma b mb)))
                          ((union t r) (subsume (Mul a b)))
                          :ruleset simplify)
                    (rule ((= t (Mul a b)) (= ma (val-meta a)) (= mb (val-meta b)) (= c (simp-mul-const ma mb)))
                          ((union t (Num c)) (subsume (Mul a b)))
                          :ruleset simplify)
                )
            );

            #[test]
            fn test_eager_confluent_hooks_on_insert_and_tighten() {
                let mut t = Theory::new();

                // Insert Mul(Add(Var(1), Num(0)), Num(1)) — must collapse to Var(1) in ONE canonicalize()
                // with ZERO live rows in Add/Mul!
                let x = t.make_var(1);
                let z = t.make_num(0);
                let one = t.make_num(1);
                let s = t.make_add(x, z);
                let p = t.make_mul(s, one);
                assert!(t.canonicalize());
                assert_eq!(t.find(p), t.find(x));
                assert_eq!(t.add_.len(), 0);
                assert_eq!(t.mul_.len(), 0);

                // Now build Add(Var(2), Num(3)), then union Var(2) with Num(4) -> analysis tightens -> folds to Num(7)!
                let y = t.make_var(2);
                let n3 = t.make_num(3);
                let sum = t.make_add(y, n3);
                assert!(t.canonicalize());
                assert_eq!(t.add_.len(), 1);

                let n4 = t.make_num(4);
                t.union(y, n4);
                assert!(t.canonicalize());
                let n7 = t.get_num(7).expect("confluent rule folded 4 + 3 -> 7");
                assert_eq!(t.find(sum), t.find(n7));
                assert_eq!(t.add_.len(), 0);
            }
        }

        mod schedule_clear_and_release {
            use oatlog::runtime::{EclassProvider, Relation};

            oatlog::compile_egraph_strict!((
                (datatype Expr
                    (Num i64)
                    (Add Expr Expr)
                )
                (ruleset build)
                (ruleset read_scratch)
                (relation Scratch (Expr i64))
                (function tag-of (Expr) i64 :merge (max old new))
                (relation Kept (Expr i64))

                (rule ((= e (Num n)))
                      ((Scratch e n) (set (tag-of e) n))
                      :ruleset build)
                (rule ((Scratch e n) (= t (tag-of e)) (= n t))
                      ((Kept e n))
                      :ruleset read_scratch)

                (schedule run_and_clear
                    (saturate build)
                    (saturate read_scratch))
            ));

            #[test]
            fn test_schedule_clear_and_release() {
                let mut t = Theory::new();
                for i in 0..16 {
                    let _ = t.make_num(i);
                }
                t.canonicalize();
                t.run_run_and_clear();
                t.release_scratch();
                t.release_tag_of();
                assert_eq!(t.kept_.len(), 16);
                assert_eq!(t.scratch_.len(), 0);
                assert_eq!(t.tag_of_.len(), 0);

                // Re-insert into a cleared relation and verify semi-naive picks it up.
                let e = t.make_num(99);
                t.canonicalize();
                t.run_run_and_clear();
                t.release_scratch();
                t.release_tag_of();
                assert_eq!(t.kept_.len(), 17);
                assert_eq!(t.scratch_.len(), 0);
                assert_eq!(t.tag_of_.len(), 0);
                let _ = t.find(e);

                // Direct release helper works too.
                t.release_kept();
                assert_eq!(t.kept_.len(), 0);
            }
        }

        mod phase8_safe_subsumption {
            use oatlog::runtime::{EclassProvider, Relation};

            oatlog::compile_egraph_strict!((
                (datatype Expr
                    (Var i64)
                    (Yes)
                    (No)
                    (Missing)
                    (Wrap Expr)
                    (Choose Expr Expr Expr)
                    (ValueOr Expr Expr)
                )

                (let $yes (Yes))
                (let $no (No))
                (let $missing (Missing))

                (ruleset simplify :confluent)

                // Classic Choose reduction + subsuming ValueOr-over-Choose lift
                (rewrite (Choose $yes a b) a :ruleset simplify)
                (rewrite (Choose $no a b) b :ruleset simplify)
                (rule ((= t (ValueOr (Choose c x $missing) b)) (!= c $yes) (!= c $no))
                      ((let inner (ValueOr x b))
                       (let r (Choose c inner b))
                       (union t r)
                       (subsume (ValueOr (Choose c x $missing) b)))
                      :ruleset simplify)

                // Unary symbolic FD subsumption test
                (rule ((= t (Wrap (Choose c x $missing))) (!= c $yes) (!= c $no))
                      ((let inner (Wrap x))
                       (let r (Choose c inner $missing))
                       (union t r)
                       (subsume (Wrap (Choose c x $missing))))
                      :ruleset simplify)
            ));

            #[test]
            fn test_cross_key_collision_live_wins_both_directions() {
                // Case 1: union(c, $yes) after lift -> Choose(c, x, Missing) merges with x.
                // Regardless of which ID UF chooses as root, live ValueOr(x, b) and Wrap(x) MUST survive!
                for make_choose_first in [true, false] {
                    let mut t = Theory::new();
                    let yes = t.global_yes();
                    let missing = t.global_missing();

                    let (c, _x, b, ch) = if make_choose_first {
                        let ch = t.make();
                        let c = t.make_var(1);
                        let x = t.make_var(2);
                        let b = t.make_var(3);
                        t.insert_choose((c, x, missing, ch));
                        (c, x, b, ch)
                    } else {
                        let c = t.make_var(1);
                        let x = t.make_var(2);
                        let b = t.make_var(3);
                        let ch = t.make_choose(c, x, missing);
                        (c, x, b, ch)
                    };

                    let vo = t.make_value_or(ch, b);
                    let wr = t.make_wrap(ch);
                    t.canonicalize();

                    // Lift fired and subsumed ValueOr(ch, b) & Wrap(ch); live ValueOr(x, b) & Wrap(x) exist.
                    assert_eq!(t.value_or_.len(), 1);
                    assert_eq!(t.wrap_.len(), 1);

                    // Now c simplifies to $yes -> ch unions with x, colliding subsumed (ch, b) with live (x, b).
                    t.union(c, yes);
                    t.canonicalize();

                    // Live ValueOr(x, b) and Wrap(x) MUST still be alive and extractable!
                    assert_eq!(
                        t.value_or_.len(),
                        1,
                        "live ValueOr poisoned (first={make_choose_first})"
                    );
                    assert_eq!(
                        t.wrap_.len(),
                        1,
                        "live Wrap poisoned (first={make_choose_first})"
                    );
                    let vo_expr = t.extract(vo).expect("ValueOr root must remain extractable");
                    assert_eq!(
                        vo_expr,
                        ExtractExpr::ValueOr(
                            Box::new(ExtractExpr::Var(2)),
                            Box::new(ExtractExpr::Var(3))
                        )
                    );
                    let wr_expr = t.extract(wr).expect("Wrap root must remain extractable");
                    assert_eq!(wr_expr, ExtractExpr::Wrap(Box::new(ExtractExpr::Var(2))));
                }
            }

            #[test]
            fn test_same_tick_subsume_insert_and_union() {
                // Both the lift-subsume AND the union(ch, x) + union(c, $yes) happen in the SAME canonicalize() call!
                for root_is_ch in [true, false] {
                    let mut t = Theory::new();
                    let yes = t.global_yes();
                    let missing = t.global_missing();
                    let c = t.make_var(10);
                    let (ch, _x) = if root_is_ch {
                        let ch = t.make();
                        let x = t.make_var(20);
                        t.insert_choose((c, x, missing, ch));
                        (ch, x)
                    } else {
                        let x = t.make_var(20);
                        let ch = t.make_choose(c, x, missing);
                        (ch, x)
                    };
                    let b = t.make_var(30);
                    let vo = t.make_value_or(ch, b);
                    let wr = t.make_wrap(ch);
                    // Only canonicalize_once wouldn't run simplify, so insert without Choose first?
                    // Here `ch` is already in `Choose`, so `t.canonicalize()` runs simplify lift,
                    // OR we test raw same-tick subsume + insert + union on a fresh non-Choose node:
                    let k1 = t.make_var(100);
                    let k2 = t.make_var(200);
                    let (lhs_sub, lhs_live) = if root_is_ch { (k1, k2) } else { (k2, k1) };
                    let vo_sub = t.make_value_or(lhs_sub, b);
                    let wr_sub = t.make_wrap(lhs_sub);
                    t.canonicalize();

                    // Same-tick: subsume (lhs_sub, b), insert live (lhs_live, b), and union(lhs_sub, lhs_live)!
                    let vo_live = t.make_value_or(lhs_live, b);
                    let wr_live = t.make_wrap(lhs_live);
                    t.subsume_value_or((lhs_sub, b));
                    t.subsume_wrap((lhs_sub,));
                    t.union(lhs_sub, lhs_live);
                    // Also trigger c == yes simultaneously on the earlier lifted nodes!
                    t.union(c, yes);
                    t.canonicalize();

                    assert_eq!(t.find(vo_sub), t.find(vo_live));
                    assert_eq!(t.find(wr_sub), t.find(wr_live));
                    assert_eq!(
                        t.value_or_.len(),
                        2,
                        "same-tick live ValueOr poisoned (root_is_ch={root_is_ch})"
                    );
                    assert_eq!(
                        t.wrap_.len(),
                        2,
                        "same-tick live Wrap poisoned (root_is_ch={root_is_ch})"
                    );
                    assert!(t.extract(vo_sub).is_some());
                    assert!(t.extract(wr_sub).is_some());
                    assert!(t.extract(vo).is_some());
                    assert!(t.extract(wr).is_some());
                }
            }
        }

        mod phase9_slotted_egraphs {
            use oatlog::runtime::{EclassProvider, Relation};

            oatlog::compile_egraph_strict!(
                (
                    (datatype Expr :slotted
                        (Var Slot)
                        (Num i64)
                        (Add Expr Expr)
                        (Mul Expr Expr)
                        (Lam (bind Slot) Expr)
                        (App Expr Expr)
                        (Subst Expr (bind Slot) Expr :unextractable)
                    )
                )
                {
                    #[prim_func(name = "meta-num")]
                    fn meta_num(n: i64) -> Option<i64> {
                        Some(n)
                    }

                    #[prim_func(name = "meta-add")]
                    fn meta_add(a: i64, b: i64) -> i64 {
                        a + b
                    }

                    #[prim_func(name = "merge-const")]
                    fn merge_const(a: i64, _b: i64) -> i64 {
                        a
                    }
                }
                (
                    (analysis const-val (Expr) i64
                        :merge (merge-const old new)
                        :on-insert (
                            (Num meta-num)
                            (Add meta-add)
                        ))

                    (let $zero (Num 0))

                    (ruleset simplify :confluent)
                    (ruleset beta)
                    (ruleset comm)

                    // Redundancy: Mul(x, 0) -> 0 drops x's slot!
                    (rewrite (Mul x $zero) $zero :ruleset simplify)
                    // Eta reduction using built-in `slot-not-free-in`:
                    (rewrite (Lam s (App f (Var s))) f
                             :when ((slot-not-free-in f s))
                             :ruleset simplify)

                    // Capture-avoiding beta reduction via Subst
                    (rule ((= e (App (Lam s body) arg)))
                          ((union e (Subst body s arg)))
                          :ruleset beta)
                    (rule ((= e (Subst (Var s) s arg)))
                          ((union e arg) (subsume (Subst (Var s) s arg)))
                          :ruleset beta)
                    (rule ((= e (Subst (Var v) s arg)) (!= v s))
                          ((union e (Var v)) (subsume (Subst (Var v) s arg)))
                          :ruleset beta)
                    (rule ((= e (Subst body s arg)) (slot-not-free-in body s))
                          ((union e body) (subsume (Subst body s arg)))
                          :ruleset beta)
                    (rule ((= e (Subst (Add a b) s arg)) (slot-free-in (Add a b) s))
                          ((union e (Add (Subst a s arg) (Subst b s arg)))
                           (subsume (Subst (Add a b) s arg)))
                          :ruleset beta)
                    // Capture-avoiding push into Lam:
                    // Because `Lam` binds `x` with a fresh slot during slotted join,
                    // `x` is automatically distinct from `s` and all free slots of `arg`!
                    (rule ((= e (Subst (Lam x body) s arg)) (!= x s) (slot-not-free-in arg x))
                          ((union e (Lam x (Subst body s arg)))
                           (subsume (Subst (Lam x body) s arg)))
                          :ruleset beta)

                    // Commutativity creates a symmetry group on Add(Var(s0), Var(s1))!
                    (rewrite (Add a b) (Add b a) :ruleset comm)
                )
            );

            #[test]
            fn test_slotted_alpha_equiv_eta_beta_redundancy_and_symmetry() {
                let mut t = Theory::new();
                let sx = t.fresh_slot();
                let sy = t.fresh_slot();
                let sz = t.fresh_slot();

                // 1. Alpha-equivalence: (Lam x (Var x)) == (Lam y (Var y)) with ZERO rule steps!
                let vx = t.make_var(sx);
                let vy = t.make_var(sy);
                let id_x = t.make_lam(sx, vx);
                let id_y = t.make_lam(sy, vy);
                t.canonicalize();
                assert_eq!(t.find(id_x), t.find(id_y));
                assert_eq!(t.lam_.len(), 1);

                // 2. Eta-reduction: (Lam x (App f (Var x))) -> f when x not free in f!
                let f = t.make_var(sz);
                let app_fx = t.make_app(f, vx);
                let eta_lam = t.make_lam(sx, app_fx);
                t.canonicalize();
                assert_eq!(t.find(eta_lam), t.find(f));

                // 3. Redundancy: Mul(Var(sx), Num(0)) -> Num(0) drops sx from public slots!
                let zero = t.global_zero();
                let mul0 = t.make_mul(vx, zero);
                t.canonicalize();
                assert_eq!(t.find(mul0), t.find(zero));
                assert_eq!(t.find(mul0).map, oatlog::runtime::SlotMapId::EMPTY);

                // 4. Capture-avoiding beta-reduction:
                // (App (Lam x (Lam y (Add (Var x) (Var y)))) (Var y))
                // MUST reduce to (Lam z (Add (Var y) (Var z))), NOT (Lam y (Add (Var y) (Var y)))!
                let add_xy = t.make_add(vx, vy);
                let inner_lam = t.make_lam(sy, add_xy);
                let outer_lam = t.make_lam(sx, inner_lam);
                let redex = t.make_app(outer_lam, vy);
                t.canonicalize();

                let mut steps = 0;
                while t.step_beta() && steps < 10 {
                    steps += 1;
                }

                // Build expected: (Lam sz (Add (Var sy) (Var sz)))
                let vz = t.make_var(sz);
                let add_yz = t.make_add(vy, vz);
                let expected = t.make_lam(sz, add_yz);
                // Build captured (WRONG): (Lam sy (Add (Var sy) (Var sy)))
                let add_yy = t.make_add(vy, vy);
                let captured = t.make_lam(sy, add_yy);
                t.canonicalize();

                assert_eq!(
                    t.find(redex),
                    t.find(expected),
                    "capture-avoiding beta-reduction must match (Lam z (Add y z))"
                );
                assert_ne!(
                    t.find(redex),
                    t.find(captured),
                    "beta-reduction must NOT capture free variable y"
                );

                // 5. Commutativity & symmetry group: Add(Var(sx), Var(sy)) == Add(Var(sy), Var(sx))
                let a_xy = t.make_add(vx, vy);
                let a_yx = t.make_add(vy, vx);
                t.canonicalize();
                assert_ne!(t.find(a_xy), t.find(a_yx));
                while t.step_comm() {}
                assert_eq!(t.find(a_xy), t.find(a_yx));

                // 6. Eager analysis on slotted sort: Num(3) + Num(4) -> 7!
                let n3 = t.make_num(3);
                let n4 = t.make_num(4);
                let sum34 = t.make_add(n3, n4);
                t.canonicalize();
                let sum34_root = t.find(sum34);
                assert_eq!(t.const_val_.get_analysis(sum34_root.id), Some(7));
            }

            #[cfg(feature = "serde")]
            #[test]
            fn test_slotted_serde_roundtrip() {
                let mut t = Theory::new();
                let sx = t.fresh_slot();
                let sy = t.fresh_slot();
                let vx = t.make_var(sx);
                let vy = t.make_var(sy);
                let add_xy = t.make_add(vx, vy);
                let lam = t.make_lam(sx, add_xy);
                t.canonicalize();
                let json = serde_json::to_string(&t).expect("serialize slotted Theory");
                let mut restored: Theory =
                    serde_json::from_str(&json).expect("deserialize slotted Theory");
                let sz = restored.fresh_slot();
                let vz = restored.make_var(sz);
                let add_zy = restored.make_add(vz, vy);
                let lam2 = restored.make_lam(sz, add_zy);
                restored.canonicalize();
                assert_eq!(restored.find(lam), restored.find(lam2));
            }
        }

        mod phase10_grouped_aggregates {
            use oatlog::runtime::{EclassProvider, Relation};

            oatlog::compile_egraph_strict!(
                (
                    (datatype Body :slotted
                        (Param Slot)
                        (Op Body i64)
                    )
                    (relation ClipUse (Body i64 i64))
                    (relation CandScore (Body i64 i64))
                    (relation MarkedHot (Body))
                    (relation PromotedSpec (Body i64))

                    (aggregate BodyWeight ((b Body)) i64
                        :from (ClipUse b _clip w)
                        :sum w)
                    (aggregate BodyCount ((b Body)) i64
                        :from (ClipUse b _clip _w)
                        :count)
                    (aggregate BodyMinW ((b Body)) i64
                        :from (ClipUse b _clip w)
                        :min w)
                    (aggregate BodyMaxW ((b Body)) i64
                        :from (ClipUse b _clip w)
                        :max w)

                    // Chained global Top-K over BodyWeight with :min-score threshold
                    (aggregate HotBody () (b Body)
                        :from (BodyWeight b total)
                        :top-k 2
                        :by total
                        :min-score 5)

                    // Per-group Top-1 candidate per body
                    (aggregate BestCand ((b Body)) (spec i64)
                        :from (CandScore b spec score)
                        :top-k 1
                        :by score
                        :min-score 1)

                    (ruleset promote)
                    (rule ((HotBody b))
                          ((MarkedHot b))
                          :ruleset promote)
                    (rule ((HotBody b) (BestCand b spec))
                          ((PromotedSpec b spec))
                          :ruleset promote)
                )
            );

            #[test]
            fn test_grouped_aggregates_chaining_union_pooling_and_top_k() {
                let mut t = Theory::new();
                let s0 = t.fresh_slot();
                let s1 = t.fresh_slot();
                let p0 = t.make_param(s0);
                let p1 = t.make_param(s1);
                let b1 = t.make_op(p0, 1);
                let b2 = t.make_op(p1, 2);
                let b3 = t.make_op(p0, 3);
                let b4 = t.make_op(p0, 4);

                // b1 has weight 3, b2 has weight 4 (both < min-score 5),
                // b3 has weight 10 (clips 6 + 4), b4 has weight 6.
                t.insert_clip_use((b1, 100, 3));
                t.insert_clip_use((b2, 101, 4));
                t.insert_clip_use((b3, 102, 6));
                t.insert_clip_use((b3, 103, 4));
                t.insert_clip_use((b4, 104, 6));

                // Candidates for b1/b2/b3
                t.insert_cand_score((b1, 11, 50));
                t.insert_cand_score((b2, 22, 80));
                t.insert_cand_score((b3, 33, 20));
                t.insert_cand_score((b3, 34, 90));
                t.canonicalize();

                assert_eq!(t.get_body_weight(b1), Some(3));
                assert_eq!(t.get_body_weight(b2), Some(4));
                assert_eq!(t.get_body_weight(b3), Some(10));
                assert_eq!(t.get_body_count(b3), Some(2));
                assert_eq!(t.get_body_min_w(b3), Some(4));
                assert_eq!(t.get_body_max_w(b3), Some(6));

                // Global top-2 hot bodies with weight >= 5: b3 (10) and b4 (6)
                t.step_promote();
                let b1_r = t.find(b1);
                let b3_r = t.find(b3);
                let b4_r = t.find(b4);
                assert_eq!(t.hot_body_.len(), 2);
                assert!(t.marked_hot_.iter_all().any(|(b,)| b.id == b3_r.id));
                assert!(t.marked_hot_.iter_all().any(|(b,)| b.id == b4_r.id));
                assert!(!t.marked_hot_.iter_all().any(|(b,)| b.id == b1_r.id));
                // BestCand for b3 is spec 34 (score 90 > 20)
                assert!(
                    t.promoted_spec_
                        .iter_all()
                        .any(|(b, spec)| b.id == b3_r.id && spec == 34)
                );
                assert!(
                    !t.promoted_spec_
                        .iter_all()
                        .any(|(b, spec)| b.id == b3_r.id && spec == 33)
                );

                // Now union b1 (weight 3) and b2 (weight 4) with matching slot s0!
                // Combined weight = 7 > b4 (6), so unified (b1 == b2) MUST enter top-2
                // and evict b4, while BestCand pools candidates {11:50, 22:80} -> picks 22!
                let b2_s0 = t.make_op(p0, 2);
                t.union(b1, b2_s0);
                t.canonicalize();

                let unified = t.find(b1);
                assert_eq!(t.get_body_weight(unified), Some(7));
                assert_eq!(t.get_body_count(unified), Some(2));
                assert_eq!(t.hot_body_.len(), 2);
                assert!(t.hot_body_.iter_all().any(|(b,)| b.id == unified.id));
                assert!(!t.hot_body_.iter_all().any(|(b,)| b.id == b4_r.id));

                // Demand-gated promote rule fires for the newly-pooled hot body!
                t.step_promote();
                assert!(t.marked_hot_.iter_all().any(|(b,)| b.id == unified.id));
                assert!(
                    t.promoted_spec_
                        .iter_all()
                        .any(|(b, spec)| b.id == unified.id && spec == 22)
                );
            }

            #[cfg(feature = "serde")]
            #[test]
            fn test_aggregates_serde_roundtrip() {
                let mut t = Theory::new();
                let s0 = t.fresh_slot();
                let p0 = t.make_param(s0);
                let b1 = t.make_op(p0, 1);
                t.insert_clip_use((b1, 1, 7));
                t.canonicalize();
                let json = serde_json::to_string(&t).expect("serialize aggregate Theory");
                let mut restored: Theory =
                    serde_json::from_str(&json).expect("deserialize aggregate Theory");
                assert_eq!(restored.get_body_weight(b1), Some(7));
                assert_eq!(restored.hot_body_.len(), 1);
            }
        }

        mod phase11_extended_aggregates {
            use oatlog::runtime::Relation;

            oatlog::compile_egraph_strict!(
                (
                    (datatype Expr :slotted
                        (Leaf i64)
                        (FastBig Expr)
                        (SlowSmall Expr)
                        (Pair Expr Expr)
                    )
                    (relation CandScore (Expr i64 i64 i64 i64))
                    // Multi-column output ((slot i64) (val i64)) + composite score :by (exposure width)
                    (aggregate HotSpec ((b Expr)) ((slot i64) (val i64))
                        :from (CandScore b slot val exposure width)
                        :top-k 1 :by (exposure width) :min-score 10)
                    // :bottom-k picks smallest cost first
                    (aggregate CheapSpec ((b Expr)) ((slot i64) (val i64))
                        :from (CandScore b slot val exposure width)
                        :bottom-k 1 :by (exposure width))
                )
            );

            #[test]
            fn test_extended_aggregates() {
                let mut t = Theory::new();
                let x = t.make_leaf(1);
                let fast = t.make_fast_big(x);
                let slow = t.make_slow_small(x);
                t.union(fast, slow);
                let pair = t.make_pair(fast, slow);

                // Tie on exposure=20, broken by width (5 > 2); also a sub-threshold score=5.
                t.insert_cand_score((pair, 0, 100, 20, 2));
                t.insert_cand_score((pair, 1, 200, 20, 5));
                t.insert_cand_score((pair, 2, 300, 5, 9));
                t.canonicalize();

                let pair_r = t.find(pair);
                // Top-1 with min-score 10 -> (slot=1, val=200)
                let hot: Vec<_> = t.hot_spec_.iter_all().collect();
                assert_eq!(hot.len(), 1);
                assert_eq!((hot[0].0.id, hot[0].1, hot[0].2), (pair_r.id, 1, 200));

                // Bottom-1 (no min-score) -> (slot=2, val=300) with exposure=5
                let cheap: Vec<_> = t.cheap_spec_.iter_all().collect();
                assert_eq!(cheap.len(), 1);
                assert_eq!((cheap[0].0.id, cheap[0].1, cheap[0].2), (pair_r.id, 2, 300));

                // Dynamically raise limit to 2 and lower min-score to 0 -> both (1,200) and (0,100)
                t.set_limit_hot_spec(2);
                t.set_min_score_hot_spec(Some(0));
                assert!(t.canonicalize());
                let hot2: Vec<_> = t.hot_spec_.iter_all().collect();
                assert_eq!(hot2.len(), 2);
                assert!(
                    hot2.iter()
                        .any(|&(b, s, v)| b.id == pair_r.id && s == 1 && v == 200)
                );
                assert!(
                    hot2.iter()
                        .any(|&(b, s, v)| b.id == pair_r.id && s == 0 && v == 100)
                );
            }
        }

        mod phase12_best_enode_and_best_premise {
            use oatlog::runtime::{Applied, Relation};

            mod symbolic_best {
                use super::*;

                oatlog::compile_egraph_strict!(
                    (
                        (datatype Expr
                            (Num i64 :cost 1)
                            (Add Expr Expr :cost 3)
                            (Mul Expr Expr :cost 5)
                            (Slow Expr :cost 50)
                        )
                        (best-enode Expr)
                        (relation FiredMul (Expr))
                        (relation KillMul (Expr Expr))
                        (ruleset gated)
                        (rule ((= e (Mul :best a b)))
                              ((FiredMul e))
                              :ruleset gated)
                        (rule ((KillMul a b))
                              ((subsume (Mul a b)))
                              :ruleset gated)
                    )
                );

                #[test]
                fn test_symbolic_best_enode_gating_flip_and_subsume() {
                    let mut t = Theory::new();
                    let n2 = t.make_num(2);
                    let n3 = t.make_num(3);
                    let m = t.make_mul(n2, n3); // cost = 5 + 1 + 1 = 7
                    let s = t.make_slow(n2); // cost = 50 + 1 = 51
                    t.union(m, s);
                    t.canonicalize();

                    let r = t.find(m);
                    assert_eq!(t.best_expr(r).map(|(c, _, _)| c), Some(7));

                    // Mul IS best -> gated rule fires!
                    t.step_gated();
                    assert!(t.fired_mul_.contains((r,)));

                    // Now union a cheaper Num(6) (cost 1) with r -> Mul is no longer best!
                    let n6 = t.make_num(6);
                    t.union(r, n6);
                    t.canonicalize();
                    let r2 = t.find(r);
                    assert_eq!(t.best_expr(r2).map(|(c, _, _)| c), Some(1));

                    // Another e-class where Slow is initially best, then a cheaper Mul joins later:
                    let a = t.make_num(4);
                    let b = t.make_num(5);
                    let slow2 = t.make_slow(a); // cost 51
                    t.canonicalize();
                    let r_slow = t.find(slow2);
                    t.step_gated();
                    assert!(!t.fired_mul_.contains((r_slow,)));

                    let mul2 = t.make_mul(a, b); // cost 7 < 51 -> becomes best!
                    t.union(slow2, mul2);
                    t.canonicalize();
                    let r_both = t.find(slow2);
                    assert_eq!(t.best_expr(r_both).map(|(c, _, _)| c), Some(7));
                    t.step_gated();
                    assert!(t.fired_mul_.contains((r_both,)));

                    // Subsuming the best enode (Mul) falls back to Slow (cost 51)!
                    let a_r = t.find(a);
                    let b_r = t.find(b);
                    t.subsume_mul((a_r, b_r));
                    t.canonicalize();
                    let r_after = t.find(r_both);
                    assert_eq!(t.best_expr(r_after).map(|(c, _, _)| c), Some(51));
                }
            }

            mod slotted_custom_cost {
                use super::*;

                fn se_best_cost(_val: Applied<Se>, node: SeEnode, meta: Option<i64>) -> u64 {
                    match node {
                        SeEnode::Var(_) => 1,
                        SeEnode::Bonus(_) => 100,
                        SeEnode::Slow(_) => 20,
                        // Fast is expensive (40) unless analysis tag <= 1 (then 2)!
                        SeEnode::Fast(_) => {
                            if meta.is_some_and(|t| t <= 1) {
                                2
                            } else {
                                40
                            }
                        }
                    }
                }

                oatlog::compile_egraph_strict!(
                    (
                        (datatype SE :slotted
                            (Var Slot)
                            (Bonus i64)
                            (Fast SE)
                            (Slow SE)
                        )
                    )
                    {
                        #[prim_func(name = "merge-tag")]
                        fn merge_tag(a: i64, b: i64) -> i64 {
                            a.min(b)
                        }
                        #[prim_func(name = "tag-var")]
                        fn tag_var(_s: oatlog::runtime::Slot) -> i64 {
                            10
                        }
                        #[prim_func(name = "tag-fast")]
                        fn tag_fast(a: i64) -> i64 {
                            a
                        }
                        #[prim_func(name = "tag-slow")]
                        fn tag_slow(a: i64) -> i64 {
                            a
                        }
                        #[prim_func(name = "tag-bonus")]
                        fn tag_bonus(_x: i64) -> i64 {
                            1
                        }
                    }
                    (
                        (analysis se-tag (SE) i64
                            :merge (merge-tag old new)
                            :on-insert (
                                (Var tag-var)
                                (Bonus tag-bonus)
                                (Fast tag-fast)
                                (Slow tag-slow)
                            )
                        )
                        (best-enode SE :analysis se-tag :cost "se_best_cost")
                        (relation SawBestFast (SE))
                        (ruleset watch)
                        (rule ((= e (Fast :best x)))
                              ((SawBestFast e))
                              :ruleset watch)
                    )
                );

                #[test]
                fn test_slotted_best_enode_analysis_flip_and_serde() {
                    let mut t = Theory::new();
                    let s0 = t.fresh_slot();
                    let v = t.make_var(s0);
                    let f = t.make_fast(v);
                    let sl = t.make_slow(v);
                    t.union(f, sl);
                    t.canonicalize();

                    // Initially tag=10 -> Slow(v) costs 21, Fast(v) costs 41 -> Slow wins!
                    let r = t.find(f);
                    assert_eq!(t.best_se(r.id).map(|(c, _, _)| c), Some(21));
                    t.step_watch();
                    assert!(t.saw_best_fast_.iter_all().next().is_none());

                    // Union v with Bonus(0) -> v shrinks to 0 live slots (so Var(s0) has a
                    // dangling slot and is skipped in favor of Bonus(0) costing 100) and tag
                    // tightens to 1! Now Fast(b) costs 2 + 100 = 102 < Slow(b) = 20 + 100 = 120!
                    let b = t.make_bonus(0);
                    t.union(v, b);
                    t.canonicalize();

                    let r2 = t.find(f);
                    assert_eq!(t.best_se(r2.id).map(|(c, _, _)| c), Some(102));
                    t.step_watch();
                    assert!(t.saw_best_fast_.iter_all().any(|(x,)| x.id == r2.id));

                    #[cfg(feature = "serde")]
                    {
                        let json = serde_json::to_string(&t).expect("serialize best-enode Theory");
                        let restored: Theory =
                            serde_json::from_str(&json).expect("deserialize best-enode Theory");
                        assert_eq!(restored.best_se(r2.id).map(|(c, _, _)| c), Some(102));
                    }
                }
            }

            mod direct_best_multi_step {
                use oatlog::runtime::{Applied, EclassProvider, Relation};

                oatlog::compile_egraph_strict!(
                    (
                        (datatype Term :slotted
                            (Num i64 :cost 1)
                            (Var Slot :cost 1)
                            (Neg Term :cost 2)
                            (Add Term Term :cost 3)
                            (Lam BindSlot Term :cost 4)
                        )
                    )
                    {
                        #[prim_func(name = "merge-spec")]
                        fn merge_spec(a: Applied<Term>, b: Applied<Term>) -> Applied<Term> {
                            if a <= b { a } else { b }
                        }
                    }
                    (
                        (best-enode Term)
                        (relation Need (Term Term Term))
                        (function spec-val (Term Term Term) Term :merge (merge-spec old new))
                        (ruleset spec_need)
                        (ruleset spec_eval)

                        (rule ((Need g val t) (!= t g) (= t (Neg :best a)))
                              ((Need g val a)) :ruleset spec_need)
                        (rule ((Need g val t) (!= t g) (= t (Add :best a b)))
                              ((Need g val a) (Need g val b)) :ruleset spec_need)
                        (rule ((Need g val t) (!= t g) (= t (Lam :best _ b)))
                              ((Need g val b)) :ruleset spec_need)
                        (rule ((Need g val t) (!= t g) (= t (Num :best _)))
                              ((set (spec-val g val t) t)) :ruleset spec_need)
                        (rule ((Need g val t) (!= t g) (= t (Var :best _)))
                              ((set (spec-val g val t) t)) :ruleset spec_need)

                        (rule ((Need g val t) (!= t g) (= t (Neg :best a))
                               (= na (spec-val g val a)))
                              ((let r (Neg na)) (set (spec-val g val t) r)) :ruleset spec_eval)
                        (rule ((Need g val t) (!= t g) (= t (Add :best a b))
                               (= na (spec-val g val a)) (= nb (spec-val g val b)))
                              ((let r (Add na nb)) (set (spec-val g val t) r)) :ruleset spec_eval)
                        (rule ((Need g val t) (!= t g) (= t (Lam :best s b))
                               (= nb (spec-val g val b)))
                              ((let r (Lam s nb)) (set (spec-val g val t) r)) :ruleset spec_eval)
                    )
                );

                #[test]
                fn test_direct_best_join_multi_step_with_binders() {
                    let mut t = Theory::new();
                    let g = t.make_num(10);
                    let z = t.make_num(0);
                    let two = t.make_num(2);
                    let a1 = t.make_add(g, two);
                    let n1 = t.make_neg(a1);
                    let root = t.make_neg(n1);
                    t.canonicalize();

                    let root = t.find(root);
                    let g = t.find(g);
                    let z = t.find(z);
                    t.insert_need((g, z, root));
                    t.insert_spec_val((g, z, g, z));
                    t.canonicalize();

                    while t.step_spec_need() {}
                    while t.step_spec_eval() {}

                    let out = t.get_spec_val(g, z, root);
                    assert!(out.is_some(), "spec_eval must reach closed root");
                }

                #[test]
                fn test_subst_best_term_with_binders_and_sharing() {
                    let mut t = Theory::new();
                    let g = t.make_num(10);
                    let z = t.make_num(0);
                    let five = t.make_num(5);
                    let unchanged = t.make_neg(five);
                    let s = t.fresh_slot();
                    let v = t.make_var(s);
                    let a1 = t.make_add(g, v);
                    let n1 = t.make_neg(a1);
                    let lam = t.make_lam(s, n1);
                    let root = t.make_add(lam, unchanged);
                    t.canonicalize();

                    // Unchanged subtree returns identical canonical handle without creating new nodes.
                    let before_terms = t.uf.term_.len();
                    let same = t.subst_best_term(unchanged, &[(g, z)]);
                    assert_eq!(same, t.find(unchanged));
                    assert_eq!(t.uf.term_.len(), before_terms);

                    // Substitution descends across Lam binder, alpha-renaming cleanly and preserving unchanged sibling.
                    let subbed = t.subst_best_term(root, &[(g, z)]);
                    t.canonicalize();
                    let expected = {
                        let s2 = t.fresh_slot();
                        let v2 = t.make_var(s2);
                        let a2 = t.make_add(z, v2);
                        let n2 = t.make_neg(a2);
                        let lam2 = t.make_lam(s2, n2);
                        let r2 = t.make_add(lam2, unchanged);
                        t.canonicalize();
                        t.find(r2)
                    };
                    assert_eq!(t.find(subbed), expected);
                }
            }
        }

        mod phase13_checkpoint_rollback_and_caps {
            use oatlog::runtime::{EclassProvider, Relation};

            oatlog::compile_egraph_strict!(
                (
                    (datatype Term :slotted
                        (Var Slot :cost 1)
                        (Num i64 :cost 1)
                        (Add Term Term :cost 3)
                        (Mul Term Term :cost 5)
                    )
                )
                {
                    #[prim_func(name = "meta-merge")]
                    fn meta_merge(a: i64, b: i64) -> i64 {
                        a.min(b)
                    }
                    #[prim_func(name = "meta-var")]
                    fn meta_var(_s: oatlog::runtime::Slot) -> i64 {
                        100
                    }
                    #[prim_func(name = "meta-num")]
                    fn meta_num(v: i64) -> i64 {
                        v
                    }
                    #[prim_func(name = "meta-bin")]
                    fn meta_bin(a: i64, b: i64) -> i64 {
                        a.saturating_add(b)
                    }
                }
                (
                    (analysis term-val (Term) i64
                        :merge (meta-merge old new)
                        :on-insert (
                            (Var meta-var)
                            (Num meta-num)
                            (Add meta-bin)
                            (Mul meta-bin)
                        ))
                    (best-enode Term)
                    (relation Seen (Term))
                    (relation Score (Term i64))
                    (aggregate TopTerm () ((t Term))
                        :from (Score t w)
                        :top-k 1 :by w)
                    (ruleset explore)
                    (ruleset watch)
                    (rewrite (Add a b) (Add b a) :ruleset explore)
                    (rewrite (Add (Add a b) c) (Add a (Add b c)) :ruleset explore)
                    (rule ((= e (Add :best a b)))
                          ((Seen e))
                          :ruleset watch)
                )
            );

            #[test]
            fn test_slotted_checkpoint_rollback_and_caps() {
                let mut t = Theory::new();
                let s0 = t.fresh_slot();
                let s1 = t.fresh_slot();
                let v0 = t.make_var(s0);
                let v1 = t.make_var(s1);
                let n1 = t.make_num(1);
                let n2 = t.make_num(2);
                let a01 = t.make_add(v0, v1);
                let a_nest = t.make_add(a01, n1);
                let m = t.make_mul(n1, n2);
                t.insert_score((a_nest, 10));
                t.insert_score((m, 5));
                t.canonicalize();

                // Snapshot state before checkpoint
                let snap_ts = t.latest_timestamp();
                let snap_uf = t.get_total_uf_count();
                let snap_counts = t.get_relation_entry_count();
                let snap_adds: Vec<_> = t.add_.iter_all().collect();
                let snap_best_nest = t.best_term(a_nest.id);
                let snap_meta_nest = t.get_term_val(a_nest);
                let snap_top: Vec<_> = t.top_term_.iter_all().collect();

                // Checkpoint -> run speculative unions, rewrites, subsumes, best-enode flips, aggregates
                t.checkpoint();
                let (_changed, hit_cap) = t.step_explore_capped(1);
                assert!(hit_cap, "cap=1 should hit on multiple Add rewrites");
                // Run uncapped too, plus union & aggregate mutations
                for _ in 0..3 {
                    t.step_explore();
                    t.step_watch();
                }
                let n99 = t.make_num(99);
                t.union(a_nest, n99);
                t.insert_score((m, 500));
                t.canonicalize();
                assert_ne!(t.get_relation_entry_count(), snap_counts);
                assert_ne!(t.get_total_uf_count(), snap_uf);

                // Rollback must restore exact pre-checkpoint state!
                assert!(t.rollback());
                assert_eq!(t.latest_timestamp(), snap_ts);
                assert_eq!(t.get_total_uf_count(), snap_uf);
                assert_eq!(t.get_relation_entry_count(), snap_counts);
                let after_adds: Vec<_> = t.add_.iter_all().collect();
                assert_eq!(after_adds, snap_adds);
                assert_eq!(t.best_term(a_nest.id), snap_best_nest);
                assert_eq!(t.get_term_val(a_nest), snap_meta_nest);
                let after_top: Vec<_> = t.top_term_.iter_all().collect();
                assert_eq!(after_top, snap_top);
                assert!(t.seen_.iter_all().next().is_none());

                // Nested checkpoint + commit + outer rollback
                t.checkpoint();
                t.step_watch();
                let seen_after_watch: Vec<_> = t.seen_.iter_all().collect();
                assert!(!seen_after_watch.is_empty());
                t.checkpoint();
                t.step_explore();
                t.commit_checkpoint(); // keep inner work inside outer checkpoint
                assert!(t.rollback()); // outer rollback reverts BOTH!
                assert_eq!(t.get_relation_entry_count(), snap_counts);
                assert_eq!(t.get_total_uf_count(), snap_uf);
                assert!(t.seen_.iter_all().next().is_none());

                // Re-running after rollback must still work identically!
                t.step_explore();
                t.step_watch();
                assert!(!t.seen_.iter_all().next().is_none());
            }
        }

        mod phase14_subst_best_action_and_custom_rules {
            use oatlog::runtime::{EclassProvider, Relation, TimeStamp};

            #[derive(Default)]
            pub struct CustomCtx {
                custom_calls: usize,
            }

            fn custom_double_nums(theory: &mut Theory, _since: TimeStamp, ctx: &mut CustomCtx) {
                ctx.custom_calls += 1;
                let nums: Vec<_> = theory.num_.iter_all().collect();
                for (n, out) in nums {
                    if n == 7 {
                        let fourteen = theory.make_num(14);
                        theory.union(out, fourteen);
                    }
                }
            }

            oatlog::compile_egraph_strict!(
                (
                    (extern-context "CustomCtx")
                    (datatype Term :slotted
                        (Var Slot :cost 1)
                        (Num i64 :cost 1)
                        (Neg Term :cost 2)
                        (Add Term Term :cost 3)
                        (Lam (bind Slot) Term :cost 4)
                    )
                    (best-enode Term)
                )
            );

            #[test]
            fn test_subst_best_action_and_custom_rule_triggers() {
                let mut ctx = CustomCtx::default();
                let mut t = Theory::new(&mut ctx);
                let g = t.make_num(10);
                let z = t.make_num(0);
                let seven = t.make_num(7);
                let s = t.fresh_slot();
                let v = t.make_var(s);
                let a = t.make_add(g, v);
                let lam = t.make_lam(s, a);
                let root = t.make_add(lam, seven);
                t.canonicalize(&mut ctx);

                // Custom Rust helper gated on `t.num_.last_modified() > since`:
                // fires once on Num, unions 7 -> 14, then early-skips on unchanged Num.
                let mut since = TimeStamp(0);
                let run_custom_pass =
                    |t: &mut Theory, since: &mut TimeStamp, ctx: &mut CustomCtx| -> bool {
                        if t.num_.last_modified() <= *since {
                            return false;
                        }
                        let prev = *since;
                        *since = t.num_.last_modified();
                        custom_double_nums(t, prev, ctx);
                        t.canonicalize(ctx)
                    };

                assert!(run_custom_pass(&mut t, &mut since, &mut ctx));
                assert_eq!(ctx.custom_calls, 1);
                let fourteen = t.make_num(14);
                t.canonicalize(&mut ctx);
                assert_eq!(t.find(seven), t.find(fourteen));
                // Step 1 inserted Num(14), so step 2 sees the new Num row and runs once more
                // without changing anything; step 3 then early-skips without calling the fn!
                assert!(!run_custom_pass(&mut t, &mut since, &mut ctx));
                assert_eq!(ctx.custom_calls, 2);
                assert!(!run_custom_pass(&mut t, &mut since, &mut ctx));
                assert_eq!(ctx.custom_calls, 2);

                // Direct Rust `t.subst_best_term(root, &[(from, to)])` call.
                let r_c = t.find(root);
                let g_c = t.find(g);
                let z_c = t.find(z);
                let fast = t.subst_best_term(r_c, &[(g_c, z_c)]);
                t.canonicalize(&mut ctx);

                let expected = {
                    let s2 = t.fresh_slot();
                    let v2 = t.make_var(s2);
                    let a2 = t.make_add(z, v2);
                    let lam2 = t.make_lam(s2, a2);
                    let r2 = t.make_add(lam2, seven);
                    t.canonicalize(&mut ctx);
                    t.find(r2)
                };
                assert_eq!(t.find(fast), expected);
            }
        }

        mod phase15_cgu_sharding_and_context {
            use oatlog::runtime::EclassProvider;

            #[derive(Default)]
            pub struct ShardCtx {
                pub hooks_called: usize,
            }

            oatlog::compile_egraph_strict!(
                (
                    (extern-context "ShardCtx")
                    (datatype Expr
                        (Num i64)
                        (Op0 Expr) (Op1 Expr) (Op2 Expr) (Op3 Expr)
                        (Op4 Expr) (Op5 Expr) (Op6 Expr) (Op7 Expr)
                        (Op8 Expr) (Op9 Expr) (Op10 Expr) (Op11 Expr)
                        (Op12 Expr) (Op13 Expr) (Op14 Expr) (Op15 Expr)
                        (Op16 Expr) (Op17 Expr)
                    )
                    (relation Tag (Expr i64))
                    (ruleset simplify :confluent)
                    (ruleset extra)
                )
                {
                    #[prim_func(name = "c-merge")]
                    fn c_merge(a: i64, b: i64) -> i64 { a.min(b) }
                    #[prim_func(name = "c-num")]
                    fn c_num(n: i64) -> i64 { n }
                    #[prim_func(name = "c-op")]
                    fn c_op(v: i64) -> i64 { v.saturating_add(1) }
                    #[prim_func(name = "c-simp")]
                    fn c_simp(ctx: &mut ShardCtx, _v: i64) -> Option<i64> {
                        ctx.hooks_called += 1;
                        None
                    }
                }
                (
                    (analysis depth (Expr) i64
                        :merge (c-merge old new)
                        :on-insert ((Num c-num) (Op0 c-op)))
                    (rule ((= e (Op0 x)) (= d (depth x)) (= c (c-simp d)))
                          ((union e (Num c)) (subsume (Op0 x)))
                          :ruleset simplify)
                    // 18 independent rule branches -> triggers CGU sharding (NUM_CGU_SHARDS = 16).
                    (rule ((= e (Op0 x))) ((Tag e 0)))
                    (rule ((= e (Op1 x))) ((Tag e 1)))
                    (rule ((= e (Op2 x))) ((Tag e 2)))
                    (rule ((= e (Op3 x))) ((Tag e 3)))
                    (rule ((= e (Op4 x))) ((Tag e 4)))
                    (rule ((= e (Op5 x))) ((Tag e 5)))
                    (rule ((= e (Op6 x))) ((Tag e 6)))
                    (rule ((= e (Op7 x))) ((Tag e 7)))
                    (rule ((= e (Op8 x))) ((Tag e 8)))
                    (rule ((= e (Op9 x))) ((Tag e 9)))
                    (rule ((= e (Op10 x))) ((Tag e 10)))
                    (rule ((= e (Op11 x))) ((Tag e 11)))
                    (rule ((= e (Op12 x))) ((Tag e 12)))
                    (rule ((= e (Op13 x))) ((Tag e 13)))
                    (rule ((= e (Op14 x))) ((Tag e 14)))
                    (rule ((= e (Op15 x))) ((Tag e 15)))
                    (rule ((= e (Op16 x))) ((Tag e 16)) :ruleset extra)
                    (rule ((= e (Op17 x))) ((Tag e 17)) :ruleset extra)
                )
            );

            #[test]
            fn test_cgu_sharding_with_context_analysis_and_confluent() {
                let mut ctx = ShardCtx::default();
                let mut t = Theory::new(&mut ctx);
                let n = t.make_num(5);
                let o0 = t.make_op0(n);
                let o16 = t.make_op16(n);
                t.canonicalize(&mut ctx);
                assert!(ctx.hooks_called >= 1);
                assert_eq!(t.get_depth(o0), Some(6));
                assert!(t.step(&mut ctx));
                assert!(t.step_extra(&mut ctx));
                let tags: Vec<_> = t.iter_tag().collect();
                assert!(tags.contains(&(t.find(o0), 0)));
                assert!(tags.contains(&(t.find(o16), 16)));
            }
        }

        mod phase16_standard_rollback_all_layouts {
            use oatlog::runtime::{EclassProvider, Relation};

            oatlog::compile_egraph_strict!((
                (datatype Expr
                    (Num i64)
                    (Add Expr Expr)
                    (Mul Expr Expr)
                )
                (function weight (Expr) i64 :merge (min old new))
                (relation Tagged (Expr))
                (relation Edge (Expr Expr))
                (relation Reach (Expr Expr))
                (ruleset rewrite_pass)
                (ruleset edge_pass)
                (ruleset del_pass)
                (rewrite (Add a b) (Add b a) :ruleset rewrite_pass :subsume)
                (rule ((Edge a b) (Edge b c)) ((Reach a c)) :ruleset edge_pass)
                (rule ((Tagged x)) ((delete (Tagged x))) :ruleset del_pass)
                (rule ((Edge a b) (Tagged a)) ((delete (Edge a b))) :ruleset del_pass)
            ));

            #[test]
            fn test_standard_table_rollback_all_layouts_and_secondary_indexes() {
                let mut t = Theory::new();
                let n1 = t.make_num(1);
                let n2 = t.make_num(2);
                let n3 = t.make_num(3);
                let _a12 = t.make_add(n1, n2);
                t.insert_weight((n1, 10));
                t.insert_weight((n2, 20));
                t.insert_tagged((n1,));
                t.insert_edge((n1, n2));
                t.insert_edge((n2, n3));
                t.canonicalize();

                // Snapshot pre-checkpoint state across all 4 layouts
                let snap_adds: Vec<_> = t.add_.iter_all().collect();
                let snap_weights: Vec<_> = t.weight_.iter_all().collect();
                let snap_tagged: Vec<_> = t.tagged_.iter_all().collect();
                let snap_edges: Vec<_> = t.edge_.iter_all().collect();
                let snap_uf = t.get_total_uf_count();

                t.checkpoint();
                // Mutate all 4 layouts: subsume rewrite, weight tighten, delete Tagged & Edge, secondary-index join
                t.step_rewrite_pass();
                t.insert_weight((n1, 3));
                t.canonicalize();
                t.step_del_pass();
                t.step_edge_pass();
                assert!(t.tagged_.iter_all().next().is_none());
                assert_eq!(t.get_weight(n1), Some(3));

                // Rollback must restore all 4 layouts cleanly
                fn sorted<T: Ord>(mut v: Vec<T>) -> Vec<T> {
                    v.sort();
                    v
                }
                assert!(t.rollback());
                assert_eq!(t.get_total_uf_count(), snap_uf);
                assert_eq!(sorted(t.add_.iter_all().collect()), sorted(snap_adds));
                assert_eq!(sorted(t.weight_.iter_all().collect()), sorted(snap_weights));
                assert_eq!(sorted(t.tagged_.iter_all().collect()), sorted(snap_tagged));
                assert_eq!(sorted(t.edge_.iter_all().collect()), sorted(snap_edges));
                assert!(t.reach_.iter_all().next().is_none());

                // Secondary-index join (Edge(a,b) x Edge(b,c) -> Reach(a,c)) must work after rollback!
                assert!(t.step_edge_pass());
                let reaches: Vec<_> = t.reach_.iter_all().collect();
                assert_eq!(reaches, vec![(t.find(n1), t.find(n3))]);
            }
        }

        mod phase17_slotted_subsume_delete_commutative_rollback {
            use oatlog::runtime::{EclassProvider, Relation};

            oatlog::compile_egraph_strict!((
                (datatype Term :slotted
                    (Var Slot)
                    (Num i64)
                    (Add Term Term :commutative)
                    (Lam (bind Slot) Term)
                )
                (relation Live (Term))
                (relation Pair (Term Term))
                (ruleset simp)
                (ruleset cleanup)
                (rewrite (Add a (Num 0)) a :ruleset simp :subsume)
                (rule ((Live x)) ((delete (Live x))) :ruleset cleanup)
                (rule ((Pair a b) (Live a)) ((delete (Pair a b))) :ruleset cleanup)
            ));

            #[test]
            fn test_slotted_subsume_delete_commutative_and_symmetry_rollback() {
                let mut t = Theory::new();
                let s0 = t.fresh_slot();
                let s1 = t.fresh_slot();
                let v0 = t.make_var(s0);
                let v1 = t.make_var(s1);
                let z = t.make_num(0);
                let add_v0_v1 = t.make_add(v0, v1);
                let add_v1_v0 = t.make_add(v1, v0);
                let add_z = t.make_add(v0, z);
                t.insert_live((v0,));
                t.insert_pair((v0, v1));
                t.canonicalize();

                // Commutative slotted constructor canonicalizes operand order immediately
                assert_eq!(t.find(add_v0_v1), t.find(add_v1_v0));

                let snap_adds: Vec<_> = t.add_.iter_all().collect();
                let snap_live: Vec<_> = t.live_.iter_all().collect();
                let snap_pair: Vec<_> = t.pair_.iter_all().collect();

                t.checkpoint();
                // Trigger :subsume, deletes on UnarySlottedRel & HashMapRel, and redundancy drop
                t.step_simp();
                assert_eq!(t.find(add_z), t.find(v0));
                t.step_cleanup();
                assert!(t.live_.iter_all().next().is_none());
                assert!(t.pair_.iter_all().next().is_none());
                t.union(add_v0_v1, z); // drops both slots via redundancy
                t.canonicalize();
                assert_eq!(t.find(add_v0_v1), t.find(z));

                // Rollback restores exact pre-checkpoint slotted state
                assert!(t.rollback());
                assert_ne!(t.find(add_v0_v1), t.find(z));
                assert_ne!(t.find(add_z), t.find(v0));
                assert_eq!(t.add_.iter_all().collect::<Vec<_>>(), snap_adds);
                assert_eq!(t.live_.iter_all().collect::<Vec<_>>(), snap_live);
                assert_eq!(t.pair_.iter_all().collect::<Vec<_>>(), snap_pair);
            }
        }

        mod phase18_cyclic_best_enode_and_pause_resume {
            use oatlog::runtime::EclassProvider;

            oatlog::compile_egraph_strict!((
                (datatype Term
                    (Num i64 :cost 1)
                    (Add Term Term :cost 3)
                    (Mul Term Term :cost 10)
                )
                (best-enode Term)
                (relation SeenBest (Term))
                (ruleset watch)
                (rule ((= e (Num :best _n))) ((SeenBest e)) :ruleset watch)
            ));

            #[test]
            fn test_cyclic_best_enode_pause_resume_and_toggle() {
                let mut t = Theory::new();
                let z = t.make_num(0);
                let five = t.make_num(5);
                let cyc = t.make_add(five, z);
                // Create cycle: five == Add(five, 0)
                t.union(five, cyc);
                t.canonicalize();

                // Best enode must pick finite Num(5) (cost 1), not infinite cycle Add(five, 0)
                let (cost, _, enode) = t.best_term(five).expect("best enode for cyclic class");
                assert_eq!(cost, 1);
                assert_eq!(enode, TermEnode::Num(5));

                // Pause best tracking, insert cheaper equivalent, verify stale until resume
                let big = t.make_mul(five, five);
                t.canonicalize();
                let (c_before, _, _) = t.best_term(big).unwrap();
                assert_eq!(c_before, 12); // 10 + 1 + 1

                t.pause_best_term();
                let n25 = t.make_num(25);
                t.union(big, n25);
                t.canonicalize();
                // Resume triggers resync -> best cost drops to 1
                t.resume_best_term();
                t.canonicalize();
                let (c_after, _, e_after) = t.best_term(big).unwrap();
                assert_eq!(c_after, 1);
                assert_eq!(e_after, TermEnode::Num(25));

                // Toggle set_track_best off -> on and verify :best premise still fires
                t.set_track_best_term(false);
                let n99 = t.make_num(99);
                t.canonicalize();
                t.set_track_best_term(true);
                t.canonicalize();
                assert_eq!(t.best_term(n99).map(|(c, _, _)| c), Some(1));
                assert!(t.step_watch());
                let seen: Vec<_> = t.iter_seen_best().collect();
                assert!(seen.contains(&(t.find(n99),)));
            }
        }

        mod regression_slotted_unary_fd_subsume_and_uproot {
            use oatlog::runtime::{EclassProvider, Relation};

            oatlog::compile_egraph_strict!((
                (datatype Term :slotted
                    (Var Slot)
                    (Num i64)
                )
                (datatype Target
                    (T i64)
                )
                (function tag (Term) i64 :merge (min old new))
                (constructor link (Term) Target)
                (relation SawTag (Term i64))
                (relation SawLink (Term Target))
                (ruleset sub_tag_10)
                (ruleset sub_tag_20)
                (ruleset query_tag)
                (ruleset sub_link_zero)
                (ruleset query_link)
                (rule ((= v (tag x)) (= v 10))
                      ((subsume (tag x)))
                      :ruleset sub_tag_10)
                (rule ((= v (tag x)) (= v 20))
                      ((subsume (tag x)))
                      :ruleset sub_tag_20)
                (rule ((= v (tag x)))
                      ((SawTag x v))
                      :ruleset query_tag)
                (rule ((= dst (link src)) (= dst (T 0)))
                      ((subsume (link src)))
                      :ruleset sub_link_zero)
                (rule ((= dst (link src)))
                      ((SawLink src dst))
                      :ruleset query_link)
            ));

            fn sorted<T: Ord>(mut v: Vec<T>) -> Vec<T> {
                v.sort();
                v
            }

            #[test]
            fn test_slotted_unary_fd_rollback_with_subsume() {
                let mut t = Theory::new();
                let t1 = t.make_num(1);
                let t2 = t.make_num(2);
                let t3 = t.make_num(3);
                let t4 = t.make_num(4);
                t.insert_tag((t1, 10));
                t.insert_tag((t2, 20));
                t.insert_tag((t3, 30));
                t.insert_tag((t4, 40));
                t.canonicalize();

                // Subsume (t1, 10) BEFORE checkpoint (subsume-only rule returns false from step).
                t.step_sub_tag_10();
                let pre_cp_tags = sorted(t.tag_.iter_all().collect());
                assert_eq!(
                    pre_cp_tags,
                    sorted(vec![(t.find(t2), 20), (t.find(t3), 30), (t.find(t4), 40)])
                );

                // Checkpoint -> subsume t2 AND union t3 == t4 (forces uproot + all rebuild).
                t.checkpoint();
                t.step_sub_tag_20();
                t.union(t3, t4);
                t.canonicalize();
                let during_cp_tags = sorted(t.tag_.iter_all().collect());
                assert_eq!(during_cp_tags, vec![(t.find(t3), 30)]);

                // Rollback: t1 (subsumed pre-checkpoint) MUST NOT resurrect, while
                // t2 (subsumed post-checkpoint) and t3/t4 MUST be restored as live.
                assert!(t.rollback());
                assert_ne!(t.find(t3), t.find(t4));
                assert_eq!(sorted(t.tag_.iter_all().collect()), pre_cp_tags);

                // Queries against `tag` must also see only live rows (never resurrected t1).
                assert!(t.step_query_tag());
                let saw = sorted(t.saw_tag_.iter_all().collect());
                assert_eq!(saw, pre_cp_tags);
                assert!(!saw.iter().any(|&(k, _)| k == t.find(t1)));
            }

            #[test]
            fn test_slotted_unary_fd_symbolic_value_uprooting_with_subsume() {
                let mut t = Theory::new();
                let a = t.make_num(10);
                let b = t.make_num(20);
                let c = t.make_num(30);
                let z0 = t.make_t(0);
                let z1 = t.make_t(1);
                let z2 = t.make_t(2);
                let z3 = t.make_t(3);

                t.insert_link((a, z1));
                t.insert_link((b, z0));
                t.insert_link((c, z2));
                t.canonicalize();

                // Subsume link(b) = T(0).
                t.step_sub_link_zero();
                assert_eq!(
                    sorted(t.link_.iter_all().collect()),
                    sorted(vec![(t.find(a), t.find(z1)), (t.find(c), t.find(z2))])
                );

                // Uproot ONLY symbolic value z1 (key `a` stays a root!) while :subsume is active.
                t.union(z1, z3);
                t.canonicalize();
                let z13 = t.find(z1);
                assert_eq!(z13, t.find(z3));
                assert_eq!(t.get_link(a), Some(z13));
                assert_eq!(
                    sorted(t.link_.iter_all().collect()),
                    sorted(vec![(t.find(a), z13), (t.find(c), t.find(z2))])
                );

                // Checkpoint -> uproot values of both live `c` and subsumed `b` -> rollback.
                t.checkpoint();
                t.union(z2, z3);
                t.union(z0, z3);
                t.canonicalize();
                // Subsumed `b` must remain hidden even when its symbolic value uproots.
                assert_eq!(
                    sorted(t.link_.iter_all().collect()),
                    sorted(vec![(t.find(a), t.find(z3)), (t.find(c), t.find(z3))])
                );

                assert!(t.rollback());
                assert_ne!(t.find(z2), t.find(z3));
                assert_ne!(t.find(z0), t.find(z3));
                assert_eq!(t.get_link(a), Some(t.find(z1)));
                assert_eq!(t.get_link(c), Some(t.find(z2)));
                assert_eq!(
                    sorted(t.link_.iter_all().collect()),
                    sorted(vec![(t.find(a), t.find(z1)), (t.find(c), t.find(z2))])
                );

                // Query must see only live links with updated symbolic roots and never subsumed `b`.
                assert!(t.step_query_link());
                assert_eq!(
                    sorted(t.saw_link_.iter_all().collect()),
                    sorted(vec![(t.find(a), t.find(z1)), (t.find(c), t.find(z2))])
                );

                // Key uprooting collision: union live `a` with subsumed `b` -> live wins & merges values.
                t.union(a, b);
                t.canonicalize();
                assert_eq!(t.find(z0), t.find(z1));
                assert_eq!(
                    sorted(t.link_.iter_all().collect()),
                    sorted(vec![(t.find(a), t.find(z1)), (t.find(c), t.find(z2))])
                );
            }
        }

        mod regression_slotted_unary_nested_checkpoints {
            use oatlog::runtime::{EclassProvider, Relation};

            oatlog::compile_egraph_strict!((
                (datatype Term :slotted
                    (Var Slot)
                    (Num i64)
                )
                (function score (Term) i64 :merge (min old new))
                (relation Marked (Term))
                (relation SeenScore (Term i64))
                (relation SeenMarked (Term))
                (ruleset query_pass)
                (rule ((= v (score x))) ((SeenScore x v)) :ruleset query_pass)
                (rule ((Marked x)) ((SeenMarked x)) :ruleset query_pass)
            ));

            fn sorted<T: Ord>(mut v: Vec<T>) -> Vec<T> {
                v.sort();
                v
            }

            #[test]
            fn test_slotted_unary_fd_and_rel_nested_checkpoints() {
                let mut t = Theory::new();
                let n1 = t.make_num(1);
                let n2 = t.make_num(2);
                let n3 = t.make_num(3);
                let n4 = t.make_num(4);

                t.insert_score((n1, 100));
                t.insert_marked((n1,));
                t.canonicalize();

                let snap0_score = sorted(t.score_.iter_all().collect());
                let snap0_marked = sorted(t.marked_.iter_all().collect());
                assert_eq!(snap0_score, vec![(t.find(n1), 100)]);
                assert_eq!(snap0_marked, vec![(t.find(n1),)]);

                // Outer checkpoint -> mutate (insert n2, n3 without uprooting).
                t.checkpoint();
                t.insert_score((n2, 50));
                t.insert_score((n3, 60));
                t.insert_marked((n2,));
                t.insert_marked((n3,));
                t.canonicalize();

                let snap1_score = sorted(t.score_.iter_all().collect());
                let snap1_marked = sorted(t.marked_.iter_all().collect());
                assert_eq!(snap1_score.len(), 3);
                assert_eq!(snap1_marked.len(), 3);

                // Inner checkpoint -> insert n4 + uproot/retain both slotted_unary_fd and slotted_unary_rel.
                t.checkpoint();
                t.insert_score((n4, 10));
                t.insert_marked((n4,));
                t.union(n2, n3);
                t.union(n1, n4);
                t.canonicalize();

                assert_eq!(t.find(n2), t.find(n3));
                assert_eq!(t.find(n1), t.find(n4));
                assert_eq!(t.get_score(n2), Some(50));
                assert_eq!(t.get_score(n1), Some(10));
                assert_eq!(t.score_.iter_all().count(), 2);
                assert_eq!(t.marked_.iter_all().count(), 2);

                // Rollback INNER checkpoint -> verify live_keys & queries match snap1 exactly.
                assert!(t.rollback());
                assert_ne!(t.find(n2), t.find(n3));
                assert_ne!(t.find(n1), t.find(n4));
                assert_eq!(sorted(t.score_.iter_all().collect()), snap1_score);
                assert_eq!(sorted(t.marked_.iter_all().collect()), snap1_marked);
                assert_eq!(t.get_score(n1), Some(100));
                assert_eq!(t.get_score(n2), Some(50));
                assert_eq!(t.get_score(n3), Some(60));
                assert_eq!(t.get_score(n4), None);

                // Queries after inner rollback must observe exact snap1 state.
                assert!(t.step_query_pass());
                assert_eq!(sorted(t.seen_score_.iter_all().collect()), snap1_score);
                assert_eq!(sorted(t.seen_marked_.iter_all().collect()), snap1_marked);

                // Rollback OUTER checkpoint -> verify live_keys & queries match snap0 exactly.
                assert!(t.rollback());
                assert_eq!(sorted(t.score_.iter_all().collect()), snap0_score);
                assert_eq!(sorted(t.marked_.iter_all().collect()), snap0_marked);
                assert!(t.seen_score_.iter_all().next().is_none());
                assert!(t.seen_marked_.iter_all().next().is_none());
                assert_eq!(t.get_score(n2), None);
                assert_eq!(t.get_score(n3), None);

                assert!(t.step_query_pass());
                assert_eq!(sorted(t.seen_score_.iter_all().collect()), snap0_score);
                assert_eq!(sorted(t.seen_marked_.iter_all().collect()), snap0_marked);

                // Subsequent checkpoint + uproot + rollback still works cleanly.
                t.checkpoint();
                t.insert_score((n2, 7));
                t.insert_marked((n2,));
                t.union(n1, n2);
                t.canonicalize();
                assert_eq!(t.get_score(n1), Some(7));
                assert!(t.rollback());
                assert_eq!(sorted(t.score_.iter_all().collect()), snap0_score);
                assert_eq!(sorted(t.marked_.iter_all().collect()), snap0_marked);
            }
        }

        mod regression_slotted_five_bound_slots_and_s5_symmetry {
            use oatlog::runtime::EclassProvider;

            oatlog::compile_egraph_strict!((
                (datatype Term :slotted
                    (Var Slot)
                    (Pair Term Term)
                    (Bind6 (bind Slot) (bind Slot) (bind Slot) (bind Slot) (bind Slot) (bind Slot) Term)
                    (Tuple5 Term Term Term Term Term)
                    (Alt5 Term Term Term Term Term)
                )
                (ruleset sym5)
                // Adjacent swap (0 1) and 5-cycle (0 1 2 3 4) generate S_5 (order 120).
                (rewrite (Tuple5 a b c d e) (Tuple5 b a c d e) :ruleset sym5)
                (rewrite (Tuple5 a b c d e) (Tuple5 b c d e a) :ruleset sym5)
            ));

            fn generate_perms(cur: &mut [usize; 5], k: usize, out: &mut Vec<[usize; 5]>) {
                if k == 1 {
                    out.push(*cur);
                    return;
                }
                generate_perms(cur, k - 1, out);
                for i in 0..(k - 1) {
                    if k.is_multiple_of(2) {
                        cur.swap(i, k - 1);
                    } else {
                        cur.swap(0, k - 1);
                    }
                    generate_perms(cur, k - 1, out);
                }
            }

            #[test]
            fn test_five_plus_bound_slots_and_s5_symmetry() {
                let mut t = Theory::new();

                // 1. Regression for SlotNormalizer::finish OOB panic with 5+ bound slots:
                //    (a) 6 bound slots + 0 free slots (total = 6 <= 8, bound_spill non-empty)
                let slots_a: [_; 6] = std::array::from_fn(|_| t.fresh_slot());
                let slots_b: [_; 6] = std::array::from_fn(|_| t.fresh_slot());
                let va: [_; 6] = std::array::from_fn(|i| t.make_var(slots_a[i]));
                let vb: [_; 6] = std::array::from_fn(|i| t.make_var(slots_b[i]));

                let build_chain = |t: &mut Theory, vs: &[oatlog::runtime::Applied<Term>]| {
                    let mut acc = vs[0];
                    for &v in &vs[1..] {
                        acc = t.make_pair(acc, v);
                    }
                    acc
                };

                let body_a = build_chain(&mut t, &va);
                let body_b = build_chain(&mut t, &vb);
                let bind_closed_a = t.make_bind6(
                    slots_a[0], slots_a[1], slots_a[2], slots_a[3], slots_a[4], slots_a[5], body_a,
                );
                let bind_closed_b = t.make_bind6(
                    slots_b[0], slots_b[1], slots_b[2], slots_b[3], slots_b[4], slots_b[5], body_b,
                );
                t.canonicalize();
                assert_eq!(
                    t.find(bind_closed_a),
                    t.find(bind_closed_b),
                    "6-binder alpha-equivalence (total <= 8) must canonicalize identically"
                );

                //    (b) 6 bound slots + 4 free slots (total = 10 > 8, both spills non-empty)
                let free_slots: [_; 4] = std::array::from_fn(|_| t.fresh_slot());
                let vf: [_; 4] = std::array::from_fn(|i| t.make_var(free_slots[i]));
                let free_chain = build_chain(&mut t, &vf);
                let free_chain_swapped = build_chain(&mut t, &[vf[1], vf[0], vf[2], vf[3]]);
                let open_body_a = t.make_pair(body_a, free_chain);
                let open_body_b = t.make_pair(body_b, free_chain);
                let open_body_diff = t.make_pair(body_b, free_chain_swapped);
                let bind_open_a = t.make_bind6(
                    slots_a[0],
                    slots_a[1],
                    slots_a[2],
                    slots_a[3],
                    slots_a[4],
                    slots_a[5],
                    open_body_a,
                );
                let bind_open_b = t.make_bind6(
                    slots_b[0],
                    slots_b[1],
                    slots_b[2],
                    slots_b[3],
                    slots_b[4],
                    slots_b[5],
                    open_body_b,
                );
                let bind_open_diff = t.make_bind6(
                    slots_b[0],
                    slots_b[1],
                    slots_b[2],
                    slots_b[3],
                    slots_b[4],
                    slots_b[5],
                    open_body_diff,
                );
                t.canonicalize();
                assert_eq!(
                    t.find(bind_open_a),
                    t.find(bind_open_b),
                    "6-binder alpha-equivalence with 4 free slots (total = 10 > 8)"
                );
                assert_ne!(t.find(bind_open_a), t.find(bind_open_diff));

                // 2. 5-way symmetry (S_5, 120 elements): canonicalization & equality transitivity.
                let sym_slots: [_; 5] = std::array::from_fn(|_| t.fresh_slot());
                let sym_vars: [_; 5] = std::array::from_fn(|i| t.make_var(sym_slots[i]));
                let t_id = t.make_tuple5(
                    sym_vars[0],
                    sym_vars[1],
                    sym_vars[2],
                    sym_vars[3],
                    sym_vars[4],
                );
                t.canonicalize();

                let mut steps = 0;
                while t.step_sym5() && steps < 10 {
                    steps += 1;
                }
                let canon_root = t.find(t_id);

                let mut perms = Vec::with_capacity(120);
                generate_perms(&mut [0, 1, 2, 3, 4], 5, &mut perms);
                assert_eq!(perms.len(), 120);

                for p in &perms {
                    let tp = t.make_tuple5(
                        sym_vars[p[0]],
                        sym_vars[p[1]],
                        sym_vars[p[2]],
                        sym_vars[p[3]],
                        sym_vars[p[4]],
                    );
                    assert_eq!(
                        t.find(tp),
                        canon_root,
                        "S_5 permutation {p:?} must canonicalize to the same Applied<Term>"
                    );
                }

                // Transitivity across fresh outer slots and cross-class symmetry transfer onto Alt5.
                let alt_slots: [_; 5] = std::array::from_fn(|_| t.fresh_slot());
                let vw: [_; 5] = std::array::from_fn(|i| t.make_var(alt_slots[i]));
                let u1 = t.make_tuple5(vw[2], vw[0], vw[4], vw[1], vw[3]);
                let u2 = t.make_tuple5(vw[4], vw[3], vw[2], vw[1], vw[0]);
                let u3 = t.make_tuple5(vw[0], vw[1], vw[2], vw[3], vw[4]);
                assert_eq!(t.find(u1), t.find(u2));
                assert_eq!(t.find(u2), t.find(u3));
                assert_eq!(t.find(u1), t.find(u3));

                let alt_orig = t.make_alt5(
                    sym_vars[0],
                    sym_vars[1],
                    sym_vars[2],
                    sym_vars[3],
                    sym_vars[4],
                );
                let alt_rev = t.make_alt5(
                    sym_vars[4],
                    sym_vars[3],
                    sym_vars[2],
                    sym_vars[1],
                    sym_vars[0],
                );
                let alt_rot = t.make_alt5(
                    sym_vars[3],
                    sym_vars[4],
                    sym_vars[0],
                    sym_vars[1],
                    sym_vars[2],
                );
                t.union(alt_orig, t_id);
                t.canonicalize();
                assert_eq!(t.find(alt_orig), t.find(t_id));
                assert_eq!(t.find(alt_rev), t.find(t_id));
                assert_eq!(t.find(alt_rot), t.find(alt_rev));
            }
        }

        mod regression_explain_forest_rollback {
            use oatlog::runtime::{EclassProvider, ProofStepReason};

            oatlog::compile_egraph_strict!((
                (datatype Expr
                    (Var i64)
                    (Add Expr Expr)
                )
                (ruleset step12)
                (ruleset step23)
                (rule ((= x (Var 1)) (= y (Var 2)))
                      ((union x y))
                      :name "r12"
                      :ruleset step12)
                (rule ((= x (Var 2)) (= y (Var 3)))
                      ((union x y))
                      :name "r23"
                      :ruleset step23)
            ));

            #[test]
            fn test_explain_forest_rollback_and_post_rollback_unions() {
                let mut t = Theory::new_with_explanations();
                let v1 = t.make_var(1);
                let v2 = t.make_var(2);
                let v3 = t.make_var(3);
                let v4 = t.make_var(4);
                let c = t.make_var(99);
                let add1 = t.make_add(v1, c);
                let add2 = t.make_add(v2, c);
                let add3 = t.make_add(v3, c);
                let add4 = t.make_add(v4, c);
                t.canonicalize();

                // Pre-checkpoint union via rule r12.
                assert!(t.step_step12());
                let pre_ex = t.explain(v1, v2).expect("pre-checkpoint explanation");
                assert_eq!(pre_ex.steps.len(), 1);
                assert_eq!(
                    pre_ex.steps[0].reason,
                    ProofStepReason::Rule("r12".to_owned())
                );
                assert!(t.explain(add1, add2).is_some());

                // Checkpoint -> speculative union via rule r23 -> verify explanation exists.
                t.checkpoint();
                assert!(t.step_step23());
                assert_eq!(t.find(v1), t.find(v3));
                assert!(t.explain(v2, v3).is_some());
                assert!(t.explain(v1, v3).is_some());
                assert!(t.explain(add1, add3).is_some());

                // Rollback -> rolled-back unions must return None from explain().
                assert!(t.rollback());
                assert_ne!(t.find(v2), t.find(v3));
                assert_ne!(t.find(add1), t.find(add3));
                assert!(t.explain(v2, v3).is_none());
                assert!(t.explain(v1, v3).is_none());
                assert!(t.explain(add1, add3).is_none());
                // Pre-checkpoint explanations must remain intact.
                assert!(t.explain(v1, v2).is_some());
                assert!(t.explain(add1, add2).is_some());

                // Post-rollback new union must still explain cleanly (direct, transitive, congruence).
                t.union(v2, v4);
                t.canonicalize();
                assert_eq!(t.find(v1), t.find(v4));
                assert_eq!(t.find(add1), t.find(add4));
                let ex_v2_v4 = t.explain(v2, v4).expect("post-rollback direct explanation");
                assert_eq!(ex_v2_v4.steps.len(), 1);
                let ex_v1_v4 = t
                    .explain(v1, v4)
                    .expect("post-rollback transitive explanation");
                assert_eq!(ex_v1_v4.steps.len(), 2);
                let ex_cong = t
                    .explain(add1, add4)
                    .expect("post-rollback congruence explanation");
                assert!(ex_cong.to_flat_string().contains("congruence on Add"));
                assert!(t.explain(v1, v3).is_none());
            }
        }

        mod regression_containers_pre_op_canonicalization {
            use oatlog::runtime::{EclassProvider, TimeStamp};

            oatlog::compile_egraph_strict!((
                (datatype Expr
                    (Num i64)
                )
                (sort ExprSet (Set Expr))
                (sort ExprVec (Vec Expr))
                (relation PairSet (ExprSet ExprSet))
                (relation PairVec (ExprVec ExprVec))
                (relation UnionReq (Expr Expr))
                (relation Pair2 (ExprSet ExprSet ExprVec ExprVec))
                (relation OutUnion (ExprSet))
                (relation OutInter (ExprSet))
                (relation OutDiff (ExprSet))
                (relation OutAppend (ExprVec))
                (relation Out2Union (ExprSet))
                (relation Out2Inter (ExprSet))
                (relation Out2Diff (ExprSet))
                (relation Out2Append (ExprVec))
                (ruleset ops)
                (ruleset do_union)
                (ruleset ops2)
                (rule ((PairSet sa sb))
                      ((OutUnion (set-union sa sb))
                       (OutInter (set-intersect sa sb))
                       (OutDiff (set-diff sa sb)))
                      :ruleset ops)
                (rule ((PairVec va vb))
                      ((OutAppend (vec-append va vb)))
                      :ruleset ops)
                (rule ((UnionReq x y))
                      ((union x y))
                      :ruleset do_union)
                (rule ((Pair2 sa sb va vb))
                      ((Out2Union (set-union sa sb))
                       (Out2Inter (set-intersect sa sb))
                       (Out2Diff (set-diff sa sb))
                       (Out2Append (vec-append va vb)))
                      :ruleset ops2)
            ));

            #[test]
            fn test_containers_pre_op_canonicalization_before_canonicalize() {
                let mut t = Theory::new();
                let e1 = t.make_num(1);
                let e2 = t.make_num(2);
                let e3 = t.make_num(3);
                let sa = t.intern_expr_set([e1, e2]);
                let sb = t.intern_expr_set([e3]);
                let va = t.intern_expr_vec([e1]);
                let vb = t.intern_expr_vec([e3, e2]);
                t.insert_pair_set((sa, sb));
                t.insert_pair_vec((va, vb));
                t.canonicalize();

                // Case 1: Fresh union e1 == e3 WITHOUT calling canonicalize() before container ops.
                t.union(e1, e3);
                assert!(t.step_ops());

                let r1 = t.find(e1);
                let r2 = t.find(e2);
                assert_eq!(r1, t.find(e3));
                let mut expected_union = vec![r1, r2];
                expected_union.sort();

                let out_u: Vec<_> = t.iter_out_union().collect();
                assert_eq!(out_u.len(), 1);
                assert_eq!(t.get_expr_set(out_u[0].0), expected_union.as_slice());

                let out_i: Vec<_> = t.iter_out_inter().collect();
                assert_eq!(out_i.len(), 1);
                assert_eq!(t.get_expr_set(out_i[0].0), &[r1]);

                let out_d: Vec<_> = t.iter_out_diff().collect();
                assert_eq!(out_d.len(), 1);
                assert_eq!(t.get_expr_set(out_d[0].0), &[r2]);

                let out_a: Vec<_> = t.iter_out_append().collect();
                assert_eq!(out_a.len(), 1);
                assert_eq!(t.get_expr_vec(out_a[0].0), &[r1, r1, r2]);

                // Case 2: Rule-driven union via apply_do_union (WITHOUT canonicalize()) followed
                // immediately by container ops in ops2.
                let e4 = t.make_num(4);
                let e5 = t.make_num(5);
                let e6 = t.make_num(6);
                let sc = t.intern_expr_set([e4, e5]);
                let sd = t.intern_expr_set([e6]);
                let vc = t.intern_expr_vec([e4]);
                let vd = t.intern_expr_vec([e6, e5]);
                t.insert_union_req((e4, e6));
                t.insert_pair2((sc, sd, vc, vd));
                t.canonicalize();

                t.apply_do_union(TimeStamp(0));
                assert!(t.step_ops2());
                let r4 = t.find(e4);
                let r5 = t.find(e5);
                assert_eq!(r4, t.find(e6));
                let mut expected_union2 = vec![r4, r5];
                expected_union2.sort();

                let su: Vec<_> = t.iter_out2_union().collect();
                assert_eq!(su.len(), 1);
                assert_eq!(t.get_expr_set(su[0].0), expected_union2.as_slice());

                let si: Vec<_> = t.iter_out2_inter().collect();
                assert_eq!(si.len(), 1);
                assert_eq!(t.get_expr_set(si[0].0), &[r4]);

                let sd_out: Vec<_> = t.iter_out2_diff().collect();
                assert_eq!(sd_out.len(), 1);
                assert_eq!(t.get_expr_set(sd_out[0].0), &[r5]);

                let sa_out: Vec<_> = t.iter_out2_append().collect();
                assert_eq!(sa_out.len(), 1);
                assert_eq!(t.get_expr_vec(sa_out[0].0), &[r4, r4, r5]);
            }
        }

        mod relaxed_fork_features_integration {
            use oatlog::runtime::{EclassProvider, Relation, SlotMapId};

            oatlog::compile_egraph_relaxed!(
                (
                    (datatype Term :slotted
                        (Var Slot :cost 1)
                        (Num i64 :cost 1)
                        (Add Term Term :commutative :cost 3)
                        (Mul Term Term :commutative :cost 5)
                        (Lam (bind Slot) Term :cost 4)
                    )
                )
                {
                    #[prim_func(name = "meta-num")]
                    fn meta_num(v: i64) -> i64 {
                        v
                    }
                    #[prim_func(name = "meta-add")]
                    fn meta_add(a: i64, b: i64) -> i64 {
                        a.saturating_add(b)
                    }
                    #[prim_func(name = "meta-mul")]
                    fn meta_mul(a: i64, b: i64) -> i64 {
                        a.saturating_mul(b)
                    }
                    #[prim_func(name = "merge-min")]
                    fn merge_min(a: i64, b: i64) -> i64 {
                        a.min(b)
                    }
                }
                (
                    (analysis const-val (Term) i64
                        :merge (merge-min old new)
                        :on-insert (
                            (Num meta-num)
                            (Add meta-add)
                            (Mul meta-mul)
                        ))
                    (best-enode Term)
                    (relation Score (Term i64))
                    (aggregate TermTotal ((x Term)) i64
                        :from (Score x w)
                        :sum w)
                    (aggregate TopTerm () ((x Term))
                        :from (TermTotal x total)
                        :top-k 1 :by total)
                    (relation SeenBestAdd (Term))
                    (ruleset simplify :confluent)
                    (ruleset explore)
                    (ruleset watch)

                    (rewrite (Add a (Num 0)) a :ruleset simplify :subsume)
                    (rewrite (Mul a (Num 1)) a :ruleset simplify :subsume)
                    (rewrite (Mul a (Num 0)) (Num 0) :ruleset simplify :subsume)
                    (rule ((= e (Add a b)) (= v (const-val e)))
                          ((union e (Num v)) (subsume (Add a b)))
                          :ruleset simplify)
                    (rewrite (Add (Add a b) c) (Add a (Add b c)) :ruleset explore)
                    (rule ((= e (Add :best a b)))
                          ((SeenBestAdd e))
                          :ruleset watch)
                )
            );

            #[test]
            fn test_relaxed_combined_fork_features_and_checkpoints() {
                let mut t = Theory::new();
                let s0 = t.fresh_slot();
                let s1 = t.fresh_slot();
                let s2 = t.fresh_slot();
                let v0 = t.make_var(s0);
                let v1 = t.make_var(s1);
                let v2 = t.make_var(s2);
                let z0 = t.make_num(0);
                let n2 = t.make_num(2);
                let n3 = t.make_num(3);

                // 1. :slotted + :commutative canonicalization & binder alpha-equivalence.
                let a01 = t.make_add(v0, v1);
                let a10 = t.make_add(v1, v0);
                let body_a = t.make_add(v0, v2);
                let body_b = t.make_add(v2, v1);
                let lam_a = t.make_lam(s0, body_a);
                let lam_b = t.make_lam(s1, body_b);
                t.canonicalize();
                assert_eq!(t.find(a01), t.find(a10));
                assert_eq!(t.find(lam_a), t.find(lam_b));

                // 2. Eager analysis + :confluent constant folding & slot-dropping redundancy.
                let sum23 = t.make_add(n2, n3);
                let add_zero = t.make_add(v0, z0);
                let mul_zero = t.make_mul(v0, z0);
                let n5 = t.make_num(5);
                t.canonicalize();
                assert_eq!(t.get_const_val(sum23), Some(5));
                assert_eq!(t.find(sum23), t.find(n5));
                assert_eq!(t.find(add_zero), t.find(v0));
                assert_eq!(t.find(mul_zero), t.find(z0));
                assert_eq!(t.find(mul_zero).map, SlotMapId::EMPTY);

                // 3. Grouped aggregate (TermTotal + chained TopTerm).
                let a_nested = t.make_add(a01, v2);
                t.insert_score((a01, 10));
                t.insert_score((a_nested, 4));
                t.canonicalize();
                assert_eq!(t.get_term_total(a01), Some(10));
                assert_eq!(t.get_term_total(a_nested), Some(4));
                assert_eq!(
                    t.top_term_.iter_all().collect::<Vec<_>>(),
                    vec![(t.find(a01),)]
                );

                // 4. Incremental best-enode + :best premise.
                let (best_cost_before, _, _) = t.best_term(a_nested.id).expect("best_term");
                assert_eq!(best_cost_before, 9); // Add(3) + Add(3) + 3*Var(1)
                assert!(t.step_watch());
                let best_adds: Vec<_> = t.seen_best_add_.iter_all().collect();
                let a01_id = t.find(a01).id;
                let a_nested_id = t.find(a_nested).id;
                assert!(best_adds.iter().any(|&(e,)| e.id == a01_id));
                assert!(best_adds.iter().any(|&(e,)| e.id == a_nested_id));

                // 5. Checkpoints + rollback over slotted/commutative/analysis/aggregate/best-enode.
                let snap_uf = t.get_total_uf_count();
                let snap_adds: Vec<_> = t.add_.iter_all().collect();
                let snap_top: Vec<_> = t.top_term_.iter_all().collect();
                let snap_best = t.best_term(a_nested.id);

                t.checkpoint();
                t.step_explore();
                t.insert_score((a_nested, 100));
                let n42 = t.make_num(42);
                t.union(a_nested, n42);
                t.canonicalize();
                assert_eq!(t.best_term(a_nested.id).map(|(c, _, _)| c), Some(1));
                assert_eq!(t.get_const_val(a_nested), Some(42));
                assert_eq!(
                    t.top_term_.iter_all().collect::<Vec<_>>(),
                    vec![(t.find(a_nested),)]
                );

                assert!(t.rollback());
                assert_eq!(t.get_total_uf_count(), snap_uf);
                assert_eq!(t.add_.iter_all().collect::<Vec<_>>(), snap_adds);
                assert_eq!(t.top_term_.iter_all().collect::<Vec<_>>(), snap_top);
                assert_eq!(t.best_term(a_nested.id), snap_best);
                assert_eq!(t.get_const_val(a_nested), None);

                // 6. Commit checkpoint keeps new aggregate & union updates.
                t.checkpoint();
                t.insert_score((a_nested, 50));
                t.canonicalize();
                t.commit_checkpoint();
                assert_eq!(t.get_term_total(a_nested), Some(54));
                assert_eq!(
                    t.top_term_.iter_all().map(|(e,)| e.id).collect::<Vec<_>>(),
                    vec![t.find(a_nested).id]
                );
            }
        }
    }

    #[test]
    fn analysis_modify_constant_folding() {
        fn modify_const(theory: &mut Theory, e: Expr, val: i64) {
            if val != i64::MIN {
                let c = theory.make_num(val);
                if theory.find(e) != theory.find(c) {
                    theory.union(e, c);
                }
            }
        }

        oatlog::compile_egraph_strict!(
            (
                (datatype Expr
                    (Num i64)
                    (Var i64)
                    (Add Expr Expr)
                    (Mul Expr Expr))
            )
            {
                #[prim_func(name = "c-merge")]
                fn c_merge(a: i64, b: i64) -> i64 {
                    if a != i64::MIN { a } else { b }
                }

                #[prim_func(name = "c-num")]
                fn c_num(x: i64) -> i64 {
                    x
                }

                #[prim_func(name = "c-var")]
                fn c_var(_x: i64) -> i64 {
                    i64::MIN
                }

                #[prim_func(name = "c-add")]
                fn c_add(a: i64, b: i64) -> i64 {
                    if a != i64::MIN && b != i64::MIN {
                        a + b
                    } else {
                        i64::MIN
                    }
                }

                #[prim_func(name = "c-mul")]
                fn c_mul(a: i64, b: i64) -> i64 {
                    if a != i64::MIN && b != i64::MIN {
                        a * b
                    } else {
                        i64::MIN
                    }
                }
            }
            (
                (analysis const-val (Expr) i64
                    :merge (c-merge old new)
                    :modify "modify_const"
                    :on-insert (
                        (Num c-num)
                        (Var c-var)
                        (Add c-add)
                        (Mul c-mul)
                    ))
            )
        );

        let mut t = Theory::new();
        let n2 = t.make_num(2);
        let n3 = t.make_num(3);
        let n4 = t.make_num(4);
        let m = t.make_mul(n3, n4);
        let s = t.make_add(n2, m);
        t.canonicalize();
        let n14 = t.make_num(14);
        t.canonicalize();
        assert_eq!(t.find(s), t.find(n14));

        // Post-union propagation triggers `:modify` on parent too.
        let v = t.make_var(0);
        let p = t.make_add(v, n3);
        t.canonicalize();
        let n10 = t.make_num(10);
        t.union(v, n10);
        t.canonicalize();
        let n13 = t.make_num(13);
        t.canonicalize();
        assert_eq!(t.find(p), t.find(n13));
    }

    #[test]
    fn analysis_modify_slotted_constant_folding() {
        fn modify_slotted(theory: &mut Theory, e: oatlog::runtime::Applied<Term>, val: i64) {
            if val != i64::MIN && e.map == oatlog::runtime::SlotMapId::EMPTY {
                let c = theory.make_num(val);
                if theory.find(e) != theory.find(c) {
                    theory.union(e, c);
                }
            }
        }

        oatlog::compile_egraph_strict!(
            (
                (datatype Term :slotted
                    (Num i64)
                    (Add Term Term))
            )
            {
                #[prim_func(name = "sc-merge")]
                fn sc_merge(a: i64, b: i64) -> i64 {
                    if a != i64::MIN { a } else { b }
                }

                #[prim_func(name = "sc-num")]
                fn sc_num(x: i64) -> i64 {
                    x
                }

                #[prim_func(name = "sc-add")]
                fn sc_add(a: i64, b: i64) -> i64 {
                    if a != i64::MIN && b != i64::MIN {
                        a + b
                    } else {
                        i64::MIN
                    }
                }
            }
            (
                (analysis sconst (Term) i64
                    :merge (sc-merge old new)
                    :modify "modify_slotted"
                    :on-insert (
                        (Num sc-num)
                        (Add sc-add)
                    ))
            )
        );

        let mut t = Theory::new();
        let a = t.make_num(5);
        let b = t.make_num(7);
        let s = t.make_add(a, b);
        t.canonicalize();
        let n12 = t.make_num(12);
        t.canonicalize();
        assert_eq!(t.find(s), t.find(n12));
    }
}
