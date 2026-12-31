//! Frontend diagnostic and error-handling tests for fork extensions.
//!
//! Ensures invalid uses of `:slotted`, `(bind Slot)`, `(analysis ...)`, `(confluent ...)`,
//! `(aggregate ...)`, `(best-enode ...)`, `:best`, and `(custom-rule ...)` return clean
//! compile errors rather than panicking.

use crate::try_compile;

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
fn diag_confluent_unknown_analysis() {
    assert_clean_err(
        r#"
        (datatype Term (Num i64) (Neg Term))
        (confluent Term
            :analysis does-not-exist
            :on-insert ((Neg simp-neg -> id)))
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
fn diag_custom_rule_unknown_trigger() {
    assert_clean_err(
        r#"
        (datatype Term (Num i64))
        (custom-rule "my_rule" :triggers (NoSuchTable))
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
fn diag_valid_slotted_best_and_custom_rule_compiles() {
    let res = try_compile(
        r#"
        (no-budget)
        (datatype Term :slotted
            (Var Slot :cost 1)
            (Num i64 :cost 1)
            (Add Term Term :cost 3 :commutative)
            (Lam (bind Slot) Term :cost 4))
        (best-enode Term)
        (relation Seen (Term))
        (ruleset watch)
        (rule ((= e (Add :best a b))) ((Seen e)) :ruleset watch)
        (custom-rule "my_pass" :ruleset watch :triggers (Num))
        "#,
    );
    assert!(res.is_ok(), "expected valid theory to compile, got: {res:?}");
}
