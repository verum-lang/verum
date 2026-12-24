//! The two Hoare entry points must agree at exact numeric boundaries.

use verum_common::Heap;
use verum_smt::context::Context;
use verum_verification::hoare_logic::{Command, HoareLogic, HoareTriple, WPError};
use verum_verification::vcgen::SmtUnOp;
use verum_verification::{Formula, HoareZ3Verifier, SmtExpr, VCVariable, VarType};

fn direct(goal: Formula) -> Result<bool, WPError> {
    HoareLogic::new().verify(&HoareTriple::new(Formula::True, Command::Skip, goal))
}

fn check(goal: Formula, expected: bool) {
    let ctx = Context::new();
    let result = HoareZ3Verifier::new(&ctx).verify_formula(&goal).unwrap();
    assert_eq!(result.valid, expected, "{goal:?}");
    if !expected {
        assert!(result.counterexample.is_some());
    }
    match direct(goal) {
        Ok(true) if expected => {}
        Err(WPError::VerificationFailed { .. }) if !expected => {}
        got => panic!("unexpected Hoare result {got:?}"),
    }
}

#[test]
fn real_comparisons_never_round_truncate_or_saturate() {
    for (a, b) in [
        (0.0, f64::from_bits(1)),
        (0.25, 0.25000000000000006),
        (-2147.483648, -2147.48364799),
        (1.0e30, f64::MAX),
        (f64::MIN, -1.0e30),
    ] {
        check(Formula::lt(SmtExpr::real(a), SmtExpr::real(b)), true);
        check(Formula::eq(SmtExpr::real(a), SmtExpr::real(b)), false);
    }
}

#[test]
fn signed_fractional_bounds_and_conditional_terms_keep_the_real_sort() {
    let x = SmtExpr::Var(VCVariable::typed("x", VarType::Real));
    let lower = SmtExpr::neg(SmtExpr::real(1.0));
    let in_range = Formula::and([
        Formula::ge(x.clone(), lower.clone()),
        Formula::le(x.clone(), SmtExpr::real(1.0)),
    ]);
    let abs = SmtExpr::UnOp(SmtUnOp::Abs, Heap::new(x.clone()));
    let ite = SmtExpr::Ite(
        Heap::new(Formula::lt(x.clone(), SmtExpr::int(0))),
        Heap::new(SmtExpr::neg(x.clone())),
        Heap::new(x.clone()),
    );
    check(Formula::eq(ite, abs.clone()), true);
    check(
        Formula::implies(in_range.clone(), Formula::le(abs, SmtExpr::int(1))),
        true,
    );
    check(Formula::implies(in_range, Formula::gt(x, lower)), false);
}

#[test]
fn real_only_formulas_reject_nonfinite_and_ill_sorted_input() {
    let ctx = Context::new();
    let verifier = HoareZ3Verifier::new(&ctx);
    for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let goal = Formula::ge(SmtExpr::real(bad), SmtExpr::real(0.0));
        for error in [
            verifier.verify_formula(&goal).unwrap_err(),
            direct(goal).unwrap_err(),
        ] {
            assert!(matches!(error, WPError::TypeError(ref msg) if msg.contains("non-finite")));
        }
    }
    let malformed = Formula::eq(SmtExpr::neg(SmtExpr::bool(false)), SmtExpr::real(0.0));
    assert!(matches!(
        verifier.verify_formula(&malformed),
        Err(WPError::TypeError(_))
    ));
    assert!(matches!(direct(malformed), Err(WPError::TypeError(_))));
}

#[test]
fn arithmetic_uses_the_operand_sorts_before_comparison() {
    use verum_verification::vcgen::SmtBinOp;
    let x = SmtExpr::Var(VCVariable::typed("x", VarType::Real));
    let domain = Formula::eq(x.clone(), SmtExpr::real(1.5));
    let half = SmtExpr::BinOp(SmtBinOp::Div, Heap::new(x), Heap::new(SmtExpr::int(3)));
    let expr = SmtExpr::sub(
        SmtExpr::mul(SmtExpr::add(half, SmtExpr::int(1)), SmtExpr::real(0.5)),
        SmtExpr::real(1.0),
    );
    check(
        Formula::implies(
            domain.clone(),
            Formula::eq(expr.clone(), SmtExpr::real(-0.25)),
        ),
        true,
    );
    check(
        Formula::implies(domain, Formula::ge(expr, SmtExpr::int(0))),
        false,
    );
}

#[test]
fn unsupported_arithmetic_cannot_produce_a_valid_vc() {
    use verum_verification::vcgen::SmtBinOp;
    let ctx = Context::new();
    let verifier = HoareZ3Verifier::new(&ctx);
    for (op, divisor) in [
        (SmtBinOp::Div, 0.0),
        (SmtBinOp::Mod, 0.5),
        (SmtBinOp::Pow, 2.0),
    ] {
        let expr = SmtExpr::BinOp(
            op,
            Heap::new(SmtExpr::real(1.0)),
            Heap::new(SmtExpr::real(divisor)),
        );
        let goal = Formula::eq(expr, SmtExpr::real(0.0));
        assert!(matches!(
            verifier.verify_formula(&goal),
            Err(WPError::TypeError(_))
        ));
        assert!(matches!(direct(goal), Err(WPError::TypeError(_))));
    }
}
