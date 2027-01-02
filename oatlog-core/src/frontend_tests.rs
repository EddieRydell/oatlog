//! Frontend diagnostic and error-handling tests for fork extensions.
//!
//! Ensures invalid uses of `:slotted`, `(bind Slot)`, `(analysis ...)`,
//! `(aggregate ...)`, `(best-enode ...)`, and `:best` return clean
//! compile errors rather than panicking.

use crate::{try_compile, try_compile_tokens};
use quote::quote;

fn assert_clean_err(program: &str) {
    match try_compile(program) {
        Ok(()) => panic!("expected compile error, but program compiled cleanly:\n{program}"),
        Err(msg) => {
            assert!(
                !msg.starts_with("PANIC:"),
                "expected clean diagnostic error, got panic: {msg}\nprogram:\n{program}"
            );
        }
    }
}

fn assert_clean_tokens_err(tokens: proc_macro2::TokenStream) {
    let preview = tokens.to_string();
    match try_compile_tokens(tokens) {
        Ok(()) => panic!("expected compile error, but tokens compiled cleanly:\n{preview}"),
        Err(msg) => {
            assert!(
                !msg.starts_with("PANIC:"),
                "expected clean diagnostic error, got panic: {msg}\ntokens:\n{preview}"
            );
        }
    }
}

#[test]
fn diag_bind_slot_on_non_slotted_datatype() {
    assert_clean_err(
        r#"
        (datatype Term
            (Var Slot)
            (Lam (bind Slot) Term))
        "#,
    );
}

#[test]
fn diag_best_premise_without_best_enode_decl() {
    assert_clean_err(
        r#"
        (datatype Term (Num i64) (Add Term Term))
        (relation Seen (Term))
        (rule ((= e (Add :best a b))) ((Seen e)))
        "#,
    );
}

#[test]
fn diag_aggregate_unknown_source_relation() {
    assert_clean_err(
        r#"
        (datatype Term (Num i64))
        (aggregate Best () ((t Term))
            :from (NoSuchRel t w)
            :top-k 1 :by w)
        "#,
    );
}

#[test]
fn diag_analysis_on_primitive_sort() {
    assert_clean_err(
        r#"
        (analysis bad (i64) i64
            :merge (min old new)
            :on-insert ())
        "#,
    );
}

#[test]
fn diag_removed_directives_rejected() {
    assert_clean_err(
        r#"
        (no-budget)
        (datatype Term (Num i64))
        "#,
    );
    assert_clean_err(
        r#"
        (datatype Term (Num i64) (Neg Term))
        (confluent Term :analysis meta :on-insert ((Neg simp-neg -> id)))
        "#,
    );
    assert_clean_err(
        r#"
        (datatype Term (Num i64))
        (custom-rule "my_rule" :triggers (Num))
        "#,
    );
    assert_clean_err(
        r#"
        (datatype Term (Num i64))
        (relation Tmp (Term))
        (schedule s (clear Tmp))
        "#,
    );
    assert_clean_err(
        r#"
        (datatype Term (Num i64) (Add Term Term))
        (best-enode Term)
        (rule ((= e (Add a b))) ((union e (subst-best-term e a b))))
        "#,
    );
}

#[test]
fn diag_prim_func_missing_attr() {
    assert_clean_tokens_err(quote! {
        r#"(datatype Term (Num i64))"#;
        fn helper(a: i64) -> i64 { a + 1 }
    });
}

#[test]
fn diag_prim_func_missing_return_type() {
    assert_clean_tokens_err(quote! {
        r#"(datatype Term (Num i64))"#;
        #[prim_func]
        fn bad_ret(a: i64) {}
    });
}

#[test]
fn diag_prim_func_invalid_index_permutation() {
    assert_clean_tokens_err(quote! {
        r#"(datatype Term (Num i64))"#;
        #[prim_func(index = (0, 0))]
        fn bad_idx(a: i64) -> i64 { a }
    });
}

#[test]
fn diag_prim_func_context_without_extern_context() {
    assert_clean_tokens_err(quote! {
        r#"(datatype Term (Num i64))"#;
        #[prim_func]
        fn needs_ctx(ctx: &MyCtx, a: i64) -> i64 { a }
    });
}

#[test]
fn diag_unknown_merge_function() {
    assert_clean_err(
        r#"
        (function f (i64) i64 :merge (no-such-merge old new))
        "#,
    );
}

#[test]
fn diag_primitive_constructor_output() {
    assert_clean_err(
        r#"
        (constructor Bad (i64) i64)
        "#,
    );
}

#[test]
fn diag_invalid_rust_paths_and_types() {
    assert_clean_err(r#"(extern-sort Bad "not a valid :: rust < type")"#);
    assert_clean_err(r#"(extern-const BAD i64 "1 + + +")"#);
    assert_clean_err(r#"(extern-context "fn(")"#);
    assert_clean_err(
        r#"
        (datatype Term (Num i64))
        (best-enode Term :cost "1 + 2")
        "#,
    );
}

#[test]
fn diag_set_on_constructor_rejected() {
    assert_clean_err(
        r#"
        (datatype Term (Num i64))
        (rule ((= e (Num n))) ((set (Num n) e)))
        "#,
    );
    assert_clean_err(
        r#"
        (datatype Term (Num i64))
        (let a (Num 1))
        (set (Num 2) a)
        "#,
    );
}

#[test]
fn diag_fail_non_check_rejected() {
    assert_clean_err(
        r#"
        (datatype Term (Num i64))
        (fail (let a (Num 1)))
        "#,
    );
}

#[test]
fn diag_unconstrained_rule_variable() {
    assert_clean_err(
        r#"
        (datatype Term (Num i64))
        (rule ((= x y)) ())
        "#,
    );
}

#[test]
fn diag_empty_any_of_rejected() {
    assert_clean_err(
        r#"
        (datatype Term (Num i64))
        (check (any-of))
        "#,
    );
}

#[test]
fn diag_check_and_until_any_of_compiles() {
    let res = try_compile(
        r#"
        (datatype Term (Num i64) (Add Term Term))
        (let a (Num 1))
        (let b (Num 2))
        (check (any-of ((= t (Add a b))) ((= t (Add b a)))))
        (run-schedule (repeat 2 (run :until (any-of ((= t (Add a b))) ((= t (Add b a)))))))
        "#,
    );
    assert!(
        res.is_ok(),
        "expected any-of check/until to compile, got: {res:?}"
    );
}

#[test]
fn diag_valid_slotted_best_compiles() {
    let res = try_compile(
        r#"
        (datatype Term :slotted
            (Var Slot :cost 1)
            (Num i64 :cost 1)
            (Add Term Term :cost 3 :commutative)
            (Lam (bind Slot) Term :cost 4))
        (best-enode Term)
        (relation Seen (Term))
        (ruleset watch)
        (rule ((= e (Add :best a b))) ((Seen e)) :ruleset watch)
        "#,
    );
    assert!(
        res.is_ok(),
        "expected valid theory to compile, got: {res:?}"
    );
}

#[test]
fn diag_egglog_ast_display_roundtrip() {
    let src = r#"
        (datatype Term :slotted
            (Var Slot :cost 1)
            (Num i64 :cost 2)
            (Add Term Term :cost 3 :commutative)
            (Lam (bind Slot) Term :cost 4))
        (ruleset fast :confluent)
        (rule ((= e (Add a b))) ((union e (Add b a))) :ruleset fast :name "comm")
        (rewrite (Add a b) (Add b a) :when ((= a (Num 0))) :subsume :ruleset fast)
        (birewrite (Add a b) (Add b a) :when ((= a (Num 1))) :ruleset fast)
    "#;
    let sexp = crate::frontend::sexp::SexpSpan::parse_string(None, src).expect("parse sexp");
    let stmts = crate::frontend::egglog_ast::parse_program(sexp).expect("parse ast");
    let printed: String = stmts.iter().map(|s| format!("{}\n", s.x)).collect();
    assert!(
        printed.contains("(ruleset fast :confluent)"),
        "got:\n{printed}"
    );
    assert!(
        printed.contains("(Lam (bind Slot) Term :cost 4)"),
        "got:\n{printed}"
    );
    assert!(printed.contains(":commutative"), "got:\n{printed}");
    assert!(
        printed.contains(":ruleset fast :name \"comm\""),
        "got:\n{printed}"
    );
    assert!(
        printed.contains(":subsume :ruleset fast"),
        "got:\n{printed}"
    );
    // Re-parse printed output to verify valid egglog syntax.
    let sexp2 =
        crate::frontend::sexp::SexpSpan::parse_string(None, printed.leak()).expect("reparse sexp");
    let _stmts2 = crate::frontend::egglog_ast::parse_program(sexp2).expect("reparse ast");
}
