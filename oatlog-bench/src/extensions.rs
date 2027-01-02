//! Benchmarks exercising Oatlog fork extensions that have no direct egglog equivalent:
//! - Slotted e-graphs (`:slotted`, `(bind Slot)`, capture-avoiding beta/eta reduction, alpha-equivalence)
//! - Integrated eager analysis + confluent hooks/rulesets + `:commutative` + grouped aggregates + incremental `best-enode`/`:best`

#[allow(clippy::unnecessary_wraps, clippy::needless_continue)]
mod slotted_lambda {
    use oatlog::runtime::EclassProvider;

    oatlog::compile_egraph_strict!(
        (
            (datatype Expr :slotted
                (Var Slot :cost 1)
                (Num i64 :cost 1)
                (Add Expr Expr :commutative :cost 3)
                (Mul Expr Expr :commutative :cost 5)
                (Lam (bind Slot) Expr :cost 4)
                (App Expr Expr :cost 4)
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
                a.wrapping_add(b)
            }

            #[prim_func(name = "meta-mul")]
            fn meta_mul(a: i64, b: i64) -> i64 {
                a.wrapping_mul(b)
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
                    (Mul meta-mul)
                ))

            (best-enode Expr)

            (let $zero (Num 0))
            (let $one (Num 1))

            (ruleset simplify :confluent)
            (ruleset beta)

            // Eager confluent identities & eta-reduction
            (rewrite (Add a $zero) a :ruleset simplify)
            (rewrite (Mul a $one) a :ruleset simplify)
            (rewrite (Mul _a $zero) $zero :ruleset simplify)
            (rewrite (Lam s (App f (Var s))) f
                     :when ((slot-not-free-in f s))
                     :ruleset simplify)

            // Capture-avoiding beta reduction using slotted binders and non-poisoning subsumption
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
            (rule ((= e (Subst (Mul a b) s arg)) (slot-free-in (Mul a b) s))
                  ((union e (Mul (Subst a s arg) (Subst b s arg)))
                   (subsume (Subst (Mul a b) s arg)))
                  :ruleset beta)
            (rule ((= e (Subst (App f a) s arg)) (slot-free-in (App f a) s))
                  ((union e (App (Subst f s arg) (Subst a s arg)))
                   (subsume (Subst (App f a) s arg)))
                  :ruleset beta)
            (rule ((= e (Subst (Lam x body) s arg)) (!= x s) (slot-not-free-in arg x))
                  ((union e (Lam x (Subst body s arg)))
                   (subsume (Subst (Lam x body) s arg)))
                  :ruleset beta)
        )
    );

    pub fn run() -> usize {
        let mut t = Theory::new();

        // Build Church numerals 0..=4 and compose/apply them with capture hazards and arithmetic.
        let make_church = |t: &mut Theory, n: usize| {
            let sf = t.fresh_slot();
            let sx = t.fresh_slot();
            let f = t.make_var(sf);
            let mut body = t.make_var(sx);
            for _ in 0..n {
                body = t.make_app(f, body);
            }
            let inner = t.make_lam(sx, body);
            t.make_lam(sf, inner)
        };

        // Church successor: \n.\f.\x. f (n f x)
        let make_succ = |t: &mut Theory| {
            let sn = t.fresh_slot();
            let sf = t.fresh_slot();
            let sx = t.fresh_slot();
            let vn = t.make_var(sn);
            let vf = t.make_var(sf);
            let vx = t.make_var(sx);
            let nf = t.make_app(vn, vf);
            let nfx = t.make_app(nf, vx);
            let fnfx = t.make_app(vf, nfx);
            let l1 = t.make_lam(sx, fnfx);
            let l2 = t.make_lam(sf, l1);
            t.make_lam(sn, l2)
        };

        // Linear step function: \x. (x + 1) * 1 + 0
        let sf_step = t.fresh_slot();
        let vx = t.make_var(sf_step);
        let one = t.global_one();
        let zero = t.global_zero();
        let x_plus_1 = t.make_add(vx, one);
        let mul_one = t.make_mul(x_plus_1, one);
        let plus_zero = t.make_add(mul_one, zero);
        let inc_fn = t.make_lam(sf_step, plus_zero);

        let succ = make_succ(&mut t);
        let mut results = Vec::new();
        for n in 1..=6 {
            let c = make_church(&mut t, n);
            let c_plus = t.make_app(succ, c);
            let applied_fn = t.make_app(c_plus, inc_fn);
            let base = t.make_num(i64::try_from(n).unwrap_or(0));
            let eval = t.make_app(applied_fn, base);
            results.push(eval);

            // Alpha-equivalent duplicates + eta-redexes to exercise slotted canonicalization
            let dup = make_church(&mut t, n);
            let eta_s = t.fresh_slot();
            let eta_v = t.make_var(eta_s);
            let eta_app = t.make_app(dup, eta_v);
            let eta_lam = t.make_lam(eta_s, eta_app);
            results.push(eta_lam);
        }

        t.canonicalize();
        for _ in 0..32 {
            if !t.step_beta() {
                break;
            }
        }
        for r in results {
            let root = t.find(r);
            std::hint::black_box(t.best_expr(root.id));
        }

        std::hint::black_box(t).get_total_relation_entry_count()
    }
}

#[allow(clippy::unnecessary_wraps, clippy::needless_continue)]
mod analysis_arithmetic {
    use oatlog::runtime::EclassProvider;

    oatlog::compile_egraph_strict!(
        (
            (datatype Expr
                (Num i64 :cost 1)
                (Var i64 :cost 1)
                (Neg Expr :cost 2)
                (Add Expr Expr :commutative :cost 3)
                (Mul Expr Expr :commutative :cost 5)
            )
        )
        {
            #[prim_func(name = "meta-num")]
            fn meta_num(n: i64) -> Option<i64> {
                Some(n)
            }

            #[prim_func(name = "meta-neg")]
            fn meta_neg(a: i64) -> i64 {
                a.wrapping_neg()
            }

            #[prim_func(name = "meta-add")]
            fn meta_add(a: i64, b: i64) -> i64 {
                a.wrapping_add(b)
            }

            #[prim_func(name = "meta-mul")]
            fn meta_mul(a: i64, b: i64) -> i64 {
                a.wrapping_mul(b)
            }

            #[prim_func(name = "merge-const")]
            fn merge_const(a: i64, _b: i64) -> i64 {
                a
            }

            #[prim_func(name = "fold-neg")]
            fn fold_neg(a: i64) -> Option<i64> {
                Some(a.wrapping_neg())
            }

            #[prim_func(name = "fold-add")]
            fn fold_add(a: i64, b: i64) -> Option<i64> {
                Some(a.wrapping_add(b))
            }

            #[prim_func(name = "fold-mul")]
            fn fold_mul(a: i64, b: i64) -> Option<i64> {
                Some(a.wrapping_mul(b))
            }
        }
        (
            (analysis const-val (Expr) i64
                :merge (merge-const old new)
                :on-insert (
                    (Num meta-num)
                    (Neg meta-neg)
                    (Add meta-add)
                    (Mul meta-mul)
                ))

            (best-enode Expr)

            (let $zero (Num 0))
            (let $one (Num 1))

            (ruleset simplify :confluent)
            (ruleset explore)
            (ruleset watch)

            (rule ((= e (Neg a)) (= ca (const-val a)) (= c (fold-neg ca)))
                  ((union e (Num c)) (subsume (Neg a)))
                  :ruleset simplify)
            (rule ((= e (Add a b)) (= ca (const-val a)) (= cb (const-val b)) (= c (fold-add ca cb)))
                  ((union e (Num c)) (subsume (Add a b)))
                  :ruleset simplify)
            (rule ((= e (Mul a b)) (= ca (const-val a)) (= cb (const-val b)) (= c (fold-mul ca cb)))
                  ((union e (Num c)) (subsume (Mul a b)))
                  :ruleset simplify)

            (rewrite (Add a $zero) a :ruleset simplify)
            (rewrite (Mul a $one) a :ruleset simplify)
            (rewrite (Mul _a $zero) $zero :ruleset simplify)
            (rewrite (Neg (Neg a)) a :ruleset simplify)

            // Exploratory associativity & factoring/distributivity
            (rewrite (Add (Add a b) c) (Add a (Add b c)) :ruleset explore)
            (rewrite (Mul (Add a b) c) (Add (Mul a c) (Mul b c)) :ruleset explore)
            (rewrite (Add (Mul a c) (Mul b c)) (Mul (Add a b) c) :ruleset explore)

            // Demand scoring + incremental grouped aggregates + :best premise
            (relation ExprUse (Expr i64 i64))
            (relation HotBestAdd (Expr))

            (aggregate ExprWeight ((e Expr)) i64
                :from (ExprUse e _site w)
                :sum w)

            (aggregate TopHot () (e Expr)
                :from (ExprWeight e total)
                :top-k 8
                :by total
                :min-score 5)

            (rule ((TopHot e) (= e (Add :best _a _b)))
                  ((HotBestAdd e))
                  :ruleset watch)
        )
    );

    pub fn run() -> usize {
        let mut t = Theory::new();
        let zero = t.global_zero();
        let one = t.global_one();

        let vars: Vec<_> = (0..12).map(|i| t.make_var(i)).collect();
        let mut roots = Vec::new();

        for i in 0..vars.len() {
            let v0 = vars[i];
            let v1 = vars[(i + 1) % vars.len()];
            let v2 = vars[(i + 2) % vars.len()];
            let c1 = t.make_num(i64::try_from(i + 2).unwrap_or(2));
            let c2 = t.make_num(i64::try_from(i + 3).unwrap_or(3));

            // Mix constant subtrees (eagerly folded) with symbolic algebraic expressions
            let c1_mul_c2 = t.make_mul(c1, c2);
            let neg_c1 = t.make_neg(c1);
            let folded = t.make_add(c1_mul_c2, neg_c1);
            let v0_mul_one = t.make_mul(v0, one);
            let redundant = t.make_add(v0_mul_one, zero);
            let neg_v1 = t.make_neg(v1);
            let neg2 = t.make_neg(neg_v1);
            let sum = t.make_add(redundant, neg2);
            let prod = t.make_mul(sum, v2);
            let root = t.make_add(prod, folded);

            let site = i64::try_from(i).unwrap_or(0);
            t.insert_expr_use((root, site, site + 3));
            t.insert_expr_use((root, site + 100, 4));
            roots.push(root);
        }

        t.canonicalize();
        for _ in 0..4 {
            let changed = t.step_explore();
            let watched = t.step_watch();
            if !changed && !watched {
                break;
            }
        }
        for r in roots {
            let root = t.find(r);
            std::hint::black_box(t.best_expr(root));
        }

        std::hint::black_box(t).get_total_relation_entry_count()
    }
}

pub const EXTENSION_BENCHMARKS: [(&str, fn() -> usize); 2] = [
    ("slotted_lambda", slotted_lambda::run),
    ("analysis_arithmetic", analysis_arithmetic::run),
];

#[cfg(test)]
mod tests {
    use super::EXTENSION_BENCHMARKS;

    #[test]
    fn extension_benchmarks_run_cleanly() {
        for (name, run) in EXTENSION_BENCHMARKS {
            let count = run();
            assert!(count > 0, "benchmark {name} produced empty e-graph");
        }
    }
}
