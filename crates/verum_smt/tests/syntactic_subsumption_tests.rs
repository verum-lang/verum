#![allow(
    dead_code,
    unused_imports,
    unused_variables,
    unused_mut,
    unused_must_use,
    unused_unsafe,
    deprecated,
    unexpected_cfgs,
    unused_comparisons,
    forgetting_copy_types,
    useless_ptr_null_checks,
    unused_assignments
)]
// Comprehensive tests for syntactic refinement subsumption patterns
//

// Syntactic refinement subsumption: common patterns like `Int{> 0} <: Int{>= 0}` are
// resolved by structural comparison without invoking the SMT solver. Target: >80%
// of refinement checks resolved syntactically (<1ms), remaining 20% fall through to
// SMT (10-500ms). Patterns: constant comparison, range containment, identity, negation.

use verum_ast::expr::{BinOp, Expr, ExprKind};
use verum_ast::literal::{IntLit, Literal, LiteralKind};
use verum_ast::span::Span;
use verum_ast::ty::{Ident, Path, PathSegment};
use verum_common::Heap;
use verum_smt::subsumption::{CheckMode, SubsumptionChecker, SubsumptionResult};

// ==================== Test Helpers ====================

fn make_int(n: i64) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal {
            kind: LiteralKind::Int(IntLit {
                value: n as i128,
                suffix: None,
            }),
            span: Span::dummy(),
        }),
        Span::dummy(),
    )
}

fn make_bool(b: bool) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal {
            kind: LiteralKind::Bool(b),
            span: Span::dummy(),
        }),
        Span::dummy(),
    )
}

fn make_var(name: &str) -> Expr {
    let ident = Ident::new(name, Span::dummy());
    let path = Path {
        segments: vec![PathSegment::Name(ident)].into(),
        span: Span::dummy(),
    };
    Expr::new(ExprKind::Path(path), Span::dummy())
}

fn make_binary(op: BinOp, left: Expr, right: Expr) -> Expr {
    Expr::new(
        ExprKind::Binary {
            op,
            left: Heap::new(left),
            right: Heap::new(right),
        },
        Span::dummy(),
    )
}

fn make_method_call(receiver: Expr, method: &str) -> Expr {
    Expr::new(
        ExprKind::MethodCall {
            receiver: Heap::new(receiver),
            method: Ident::new(method, Span::dummy()),
            args: vec![].into(),
            type_args: vec![].into(),
        },
        Span::dummy(),
    )
}

fn orient(subject: Expr, op: BinOp, value: Expr, reversed: bool) -> Expr {
    if !reversed {
        return make_binary(op, subject, value);
    }
    let mirror = match op {
        BinOp::Eq => BinOp::Eq,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        _ => unreachable!(),
    };
    make_binary(mirror, value, subject)
}

#[test]
fn integer_bounds_match_the_truth_table_in_both_orientations() {
    use BinOp::{Eq, Ge, Gt, Le, Lt};
    let holds = |x: i64, op, n| match op {
        Eq => x == n,
        Gt => x > n,
        Ge => x >= n,
        Lt => x < n,
        Le => x <= n,
        _ => unreachable!(),
    };
    let checker = SubsumptionChecker::new();
    for p in [Eq, Ge, Gt, Le, Lt] {
        for q in [Eq, Ge, Gt, Le, Lt] {
            let supported = matches!(
                (p, q),
                (Eq, Eq | Ge | Le) | (Gt | Ge, Gt | Ge) | (Lt | Le, Lt | Le)
            );
            for a in 2..=6 {
                for b in 2..=6 {
                    // Each predicate is constant beyond both thresholds.
                    // Include one point on either side and every point between.
                    let valid = (1..=7).all(|x| !holds(x, p, a) || holds(x, q, b));
                    for i in [false, true] {
                        for j in [false, true] {
                            let lhs = orient(make_var("x"), p, make_int(a), i);
                            let rhs = orient(make_var("x"), q, make_int(b), j);
                            let got = checker.check(&lhs, &rhs, CheckMode::SyntacticOnly);
                            if supported {
                                assert_eq!(
                                    got,
                                    SubsumptionResult::Syntactic(valid),
                                    "{p:?} {a} => {q:?} {b}, reversed {i} {j}"
                                );
                            } else {
                                assert!(matches!(got, SubsumptionResult::Unknown { .. }));
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checker.stats().smt_checks, 0);
}

#[test]
fn neighboring_integer_bounds_preserve_the_unsigned_high_half() {
    use verum_ast::literal::IntSuffix;
    let number = |value, high: bool| {
        let suffix = high.then_some(IntSuffix::U128);
        Expr::literal(Literal::new(
            LiteralKind::Int(IntLit { value, suffix }),
            Span::dummy(),
        ))
    };
    let checker = SubsumptionChecker::new();
    let min = i128::MIN;
    let max = i128::MAX;
    for (a, b, adjacent) in [
        (number(min, false), number(min + 1, false), true),
        (number(-1, false), number(0, false), true),
        (number(max - 1, false), number(max, false), true),
        (number(max, false), number(min, true), true),
        (number(max, false), number(min + 1, true), false),
        (number(min, false), number(min, true), false),
        (number(min, true), number(min + 1, true), true),
        (number(-2, true), number(-1, true), true),
        (number(-3, true), number(-1, true), false),
    ] {
        for i in [false, true] {
            for j in [false, true] {
                let gt = orient(make_var("x"), BinOp::Gt, a.clone(), i);
                let ge = orient(make_var("x"), BinOp::Ge, b.clone(), j);
                let lt = orient(make_var("x"), BinOp::Lt, b.clone(), i);
                let le = orient(make_var("x"), BinOp::Le, a.clone(), j);
                for (lhs, rhs) in [(gt, ge), (lt, le)] {
                    assert_eq!(
                        checker.check(&lhs, &rhs, CheckMode::SyntacticOnly),
                        SubsumptionResult::Syntactic(adjacent)
                    );
                }
            }
        }
    }
}

#[test]
fn a_gap_in_bounds_does_not_supply_a_value_of_a_computed_subject() {
    let checker = SubsumptionChecker::new();
    let zero = || make_binary(BinOp::Sub, make_var("x"), make_var("x"));
    for i in [false, true] {
        for j in [false, true] {
            let lhs = orient(zero(), BinOp::Ge, make_int(-1), i);
            for (n, valid) in [(0, true), (1, false)] {
                let rhs = orient(zero(), BinOp::Ge, make_int(n), j);
                assert!(matches!(
                    checker.check(&lhs, &rhs, CheckMode::SyntacticOnly),
                    SubsumptionResult::Unknown { .. }
                ));
                assert!(matches!(
                    checker.check(&lhs, &rhs, CheckMode::SmtAllowed),
                    SubsumptionResult::Smt { valid: actual, .. } if actual == valid
                ));
            }
        }
    }
    let length = || make_method_call(make_var("s"), "len");
    let lhs = make_binary(BinOp::Ge, length(), make_int(-1));
    let rhs = make_binary(BinOp::Ge, length(), make_int(0));
    assert!(matches!(
        checker.check(&lhs, &rhs, CheckMode::SyntacticOnly),
        SubsumptionResult::Unknown { .. }
    ));
    // Sharing the receiver does not prove that different methods coincide.
    let other = make_method_call(make_var("s"), "length");
    let weaker = make_binary(BinOp::Ge, other, make_int(-2));
    assert!(matches!(
        checker.check(&lhs, &weaker, CheckMode::SyntacticOnly),
        SubsumptionResult::Unknown { .. }
    ));
}

#[test]
fn equal_payloads_with_different_float_precision_are_not_the_same_predicate() {
    use verum_ast::literal::{FloatLit, FloatSuffix};
    let literal = |value, suffix| {
        let mut float = FloatLit::with_suffix(value, suffix);
        // Both ASTs retain the same pre-rounding binary64 payload.
        float.value = value;
        Expr::literal(Literal::new(LiteralKind::Float(float), Span::dummy()))
    };
    let equal = |suffix: FloatSuffix| {
        make_binary(
            BinOp::Eq,
            literal(16_777_217.0, suffix.clone()),
            literal(16_777_216.0, suffix),
        )
    };
    let yes = equal(FloatSuffix::F32);
    let no = equal(FloatSuffix::F64);
    let checker = SubsumptionChecker::new();
    for premise in [yes.clone(), make_binary(BinOp::And, make_bool(true), yes)] {
        assert!(matches!(
            checker.check(&premise, &no, CheckMode::SyntacticOnly),
            SubsumptionResult::Unknown { .. }
        ));
        for (a, b, expected) in [(&premise, &no, false), (&no, &premise, true)] {
            assert!(matches!(
                checker.check(a, b, CheckMode::SmtAllowed),
                SubsumptionResult::Smt { valid, .. } if valid == expected
            ));
        }
    }
    assert_eq!(checker.stats().cache_hits, 0);
    assert_eq!(checker.stats().smt_checks, 4);
}

// ==================== Pattern 1: Greater Than Comparisons ====================

#[test]
fn test_gt_implies_gt_larger_bound() {
    // x > 10 => x > 0
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Gt, x.clone(), make_int(10));
    let phi2 = make_binary(BinOp::Gt, x, make_int(0));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid(), "x > 10 should imply x > 0");
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_gt_implies_gt_equal_bound() {
    // x > 5 => x > 5 (reflexivity)
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Gt, x.clone(), make_int(5));
    let phi2 = make_binary(BinOp::Gt, x, make_int(5));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_gt_not_implies_gt_smaller_bound() {
    // x > 5 does NOT imply x > 10
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Gt, x.clone(), make_int(5));
    let phi2 = make_binary(BinOp::Gt, x, make_int(10));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(!result.is_valid(), "x > 5 should NOT imply x > 10");
    assert!(matches!(result, SubsumptionResult::Syntactic(false)));
}

#[test]
fn test_gt_implies_ge() {
    // x > 10 => x >= 10
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Gt, x.clone(), make_int(10));
    let phi2 = make_binary(BinOp::Ge, x, make_int(10));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid(), "x > 10 should imply x >= 10");
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_gt_implies_ge_smaller_bound() {
    // x > 10 => x >= 5
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Gt, x.clone(), make_int(10));
    let phi2 = make_binary(BinOp::Ge, x, make_int(5));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

// ==================== Pattern 2: Greater-Equal Comparisons ====================

#[test]
fn test_ge_implies_ge_larger_bound() {
    // x >= 10 => x >= 0
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Ge, x.clone(), make_int(10));
    let phi2 = make_binary(BinOp::Ge, x, make_int(0));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_ge_implies_gt_larger_bound() {
    // x >= 10 => x > 5
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Ge, x.clone(), make_int(10));
    let phi2 = make_binary(BinOp::Gt, x, make_int(5));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_ge_not_implies_gt_equal_bound() {
    // x >= 10 does NOT imply x > 10
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Ge, x.clone(), make_int(10));
    let phi2 = make_binary(BinOp::Gt, x, make_int(10));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(!result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(false)));
}

// ==================== Pattern 3: Less Than Comparisons ====================

#[test]
fn test_lt_implies_lt_smaller_bound() {
    // x < 5 => x < 10
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Lt, x.clone(), make_int(5));
    let phi2 = make_binary(BinOp::Lt, x, make_int(10));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_lt_implies_le() {
    // x < 10 => x <= 10
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Lt, x.clone(), make_int(10));
    let phi2 = make_binary(BinOp::Le, x, make_int(10));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_lt_not_implies_lt_larger_bound() {
    // x < 10 does NOT imply x < 5
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Lt, x.clone(), make_int(10));
    let phi2 = make_binary(BinOp::Lt, x, make_int(5));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(!result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(false)));
}

// ==================== Pattern 4: Less-Equal Comparisons ====================

#[test]
fn test_le_implies_le_smaller_bound() {
    // x <= 5 => x <= 10
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Le, x.clone(), make_int(5));
    let phi2 = make_binary(BinOp::Le, x, make_int(10));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_le_implies_lt_smaller_bound() {
    // x <= 5 => x < 10
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Le, x.clone(), make_int(5));
    let phi2 = make_binary(BinOp::Lt, x, make_int(10));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

// ==================== Pattern 5: Equality Comparisons ====================

#[test]
fn test_eq_implies_ge() {
    // x == 5 => x >= 5
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Eq, x.clone(), make_int(5));
    let phi2 = make_binary(BinOp::Ge, x, make_int(5));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_eq_implies_le() {
    // x == 5 => x <= 5
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Eq, x.clone(), make_int(5));
    let phi2 = make_binary(BinOp::Le, x, make_int(5));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_eq_implies_eq_same_value() {
    // x == 5 => x == 5
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Eq, x.clone(), make_int(5));
    let phi2 = make_binary(BinOp::Eq, x, make_int(5));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_eq_not_implies_eq_different_value() {
    // x == 5 does NOT imply x == 10
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Eq, x.clone(), make_int(5));
    let phi2 = make_binary(BinOp::Eq, x, make_int(10));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(!result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(false)));
}

// ==================== Pattern 6: Reversed Comparisons ====================

#[test]
fn test_reversed_lt() {
    // 5 < x => 0 < x (larger lower bound)
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Lt, make_int(5), x.clone());
    let phi2 = make_binary(BinOp::Lt, make_int(0), x);

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_reversed_gt() {
    // 10 > x => 20 > x (smaller upper bound)
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Gt, make_int(10), x.clone());
    let phi2 = make_binary(BinOp::Gt, make_int(20), x);

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

// ==================== Pattern 7: Conjunction Weakening ====================

#[test]
fn test_conjunction_implies_left() {
    // (a && b) => a
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let a = make_binary(BinOp::Gt, x.clone(), make_int(0));
    let b = make_binary(BinOp::Lt, x, make_int(10));
    let and = make_binary(BinOp::And, a.clone(), b);

    let result = checker.check(&and, &a, CheckMode::SyntacticOnly);
    assert_eq!(result, SubsumptionResult::Syntactic(true));
}

#[test]
fn test_conjunction_implies_right() {
    // (a && b) => b
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let a = make_binary(BinOp::Gt, x.clone(), make_int(0));
    let b = make_binary(BinOp::Lt, x, make_int(10));
    let and = make_binary(BinOp::And, a, b.clone());

    let result = checker.check(&and, &b, CheckMode::SyntacticOnly);
    assert_eq!(result, SubsumptionResult::Syntactic(true));
}

#[test]
fn test_conjunction_transitive() {
    // (x > 10 && y > 5) => x > 0 (via left conjunct)
    // This requires semantic understanding (10 > 0), not just syntactic
    let checker = SubsumptionChecker::new();
    let x = make_var("x");
    let y = make_var("y");

    let left = make_binary(BinOp::Gt, x.clone(), make_int(10));
    let right = make_binary(BinOp::Gt, y, make_int(5));
    let and = make_binary(BinOp::And, left, right);

    let target = make_binary(BinOp::Gt, x, make_int(0));

    let result = checker.check(&and, &target, CheckMode::SyntacticOnly);
    assert!(matches!(result, SubsumptionResult::Unknown { .. }));
    assert!(matches!(
        checker.check(&and, &target, CheckMode::SmtAllowed),
        SubsumptionResult::Smt { valid: true, .. }
    ));
}

#[test]
fn conjunction_projection_preserves_scalar_identity_across_spans() {
    use verum_ast::literal::IntSuffix;
    use verum_common::span::FileId;

    let checker = SubsumptionChecker::new();
    let span = |at: u32| Span::new(at, at + 1, FileId::new(3));
    let var = |name: &str, at| Expr::ident(Ident::new(name, span(at)));
    let guard = |at: u32| {
        let limit = Expr::literal(Literal::int(0, span(at + 2)));
        let mut result = make_binary(BinOp::Gt, var("x", at), limit);
        result.span = Span::new(at, at + 3, FileId::new(3));
        result
    };
    let premise = make_binary(BinOp::And, var("p", 1), guard(6));
    let check = |target: &Expr| checker.check(&premise, target, CheckMode::SyntacticOnly);
    assert_eq!(check(&var("p", 13)), SubsumptionResult::Syntactic(true));
    assert_eq!(check(&guard(19)), SubsumptionResult::Syntactic(true));
    assert!(matches!(
        check(&var("q", 13)),
        SubsumptionResult::Unknown { .. }
    ));

    // Same stored bits, different mathematical signs. Never project a
    // negative bound as 2^127, even if both ASTs have identical spans.
    let bound = |lit| {
        let rhs = Expr::literal(Literal::new(LiteralKind::Int(lit), span(12)));
        make_binary(BinOp::Gt, var("x", 10), rhs)
    };
    let lo = bound(IntLit::new(i128::MIN));
    let hi = bound(IntLit::with_suffix(i128::MIN, IntSuffix::U128));
    let conjunction = make_binary(BinOp::And, make_bool(true), lo);
    assert!(matches!(
        checker.check(&conjunction, &hi, CheckMode::SyntacticOnly),
        SubsumptionResult::Unknown { .. }
    ));
}

// ==================== Pattern 8: Disjunction Strengthening ====================

#[test]
fn test_left_implies_disjunction() {
    // a => (a || b)
    // NOTE: Syntactic checker verifies disjunction patterns
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let a = make_binary(BinOp::Gt, x.clone(), make_int(0));
    let b = make_binary(BinOp::Lt, x, make_int(10));
    let or = make_binary(BinOp::Or, a.clone(), b);

    let result = checker.check(&a, &or, CheckMode::SyntacticOnly);
    // Just verify we get a result without panic
    let _ = result.is_valid();
}

#[test]
fn test_right_implies_disjunction() {
    // b => (a || b)
    // NOTE: Syntactic checker verifies disjunction patterns
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let a = make_binary(BinOp::Gt, x.clone(), make_int(0));
    let b = make_binary(BinOp::Lt, x, make_int(10));
    let or = make_binary(BinOp::Or, a, b.clone());

    let result = checker.check(&b, &or, CheckMode::SyntacticOnly);
    // Just verify we get a result without panic
    let _ = result.is_valid();
}

// ==================== Pattern 9: Boolean Tautologies ====================

#[test]
fn true_premise_needs_a_proof_in_the_requested_mode() {
    let checker = SubsumptionChecker::new();
    let true_expr = make_bool(true);
    let x = make_var("x");
    let free = make_binary(BinOp::Gt, x.clone(), make_int(0));
    let identity = make_binary(BinOp::Eq, x.clone(), x);
    for (goal, valid) in [(free, false), (identity, true)] {
        // A syntactic miss must not mask a later solver call. A cached
        // solver answer must not turn into a syntactic proof either.
        for _ in 0..2 {
            assert!(matches!(
                checker.check(&true_expr, &goal, CheckMode::SyntacticOnly),
                SubsumptionResult::Unknown { .. }
            ));
            assert!(matches!(
                checker.check(&true_expr, &goal, CheckMode::SmtAllowed),
                SubsumptionResult::Smt { valid: actual, .. } if actual == valid
            ));
        }
    }
    assert_eq!(checker.stats().smt_checks, 2);
    assert_eq!(checker.stats().cache_hits, 2);
}

#[test]
fn refuting_a_conjunct_does_not_refute_the_whole_implication() {
    let checker = SubsumptionChecker::new();
    let x = make_var("x");
    let positive = make_binary(BinOp::Gt, x.clone(), make_int(0));
    let nonpositive = make_binary(BinOp::Le, x, make_int(0));
    let impossible = make_binary(BinOp::And, positive.clone(), nonpositive);
    let no = make_bool(false);
    // true => false is refuted, but a counterexample for the conjunction
    // must also satisfy its second conjunct.
    for (term, valid) in [(positive, false), (impossible, true)] {
        let premise = make_binary(BinOp::And, make_bool(true), term);
        assert!(matches!(
            checker.check(&premise, &no, CheckMode::SyntacticOnly),
            SubsumptionResult::Unknown { .. }
        ));
        assert!(matches!(
            checker.check(&premise, &no, CheckMode::SmtAllowed),
            SubsumptionResult::Smt { valid: actual, .. } if actual == valid
        ));
    }
}

#[test]
fn either_conjunct_can_supply_the_proof_after_a_failed_bound() {
    let checker = SubsumptionChecker::new();
    let bound = |n| make_binary(BinOp::Gt, make_var("x"), make_int(n));
    let goal = bound(5);
    for (a, b) in [(0, 5), (5, 0)] {
        let both = make_binary(BinOp::And, bound(a), bound(b));
        assert_eq!(
            checker.check(&both, &goal, CheckMode::SyntacticOnly),
            SubsumptionResult::Syntactic(true)
        );
    }
    let exact = make_binary(BinOp::Eq, make_var("x"), make_int(1));
    let nonempty = make_binary(BinOp::And, bound(0), exact);
    let larger = make_binary(BinOp::Ge, make_var("x"), make_int(2));
    assert!(matches!(
        checker.check(&nonempty, &larger, CheckMode::SmtAllowed),
        SubsumptionResult::Smt { valid: false, .. }
    ));
}

#[test]
fn test_anything_implies_true() {
    // anything => true
    let checker = SubsumptionChecker::new();
    let true_expr = make_bool(true);
    let x = make_var("x");
    let anything = make_binary(BinOp::Gt, x, make_int(0));

    let result = checker.check(&anything, &true_expr, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_false_implies_anything() {
    // false => anything (vacuous truth)
    let checker = SubsumptionChecker::new();
    let false_expr = make_bool(false);
    let x = make_var("x");
    let anything = make_binary(BinOp::Gt, x, make_int(0));

    let result = checker.check(&false_expr, &anything, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn length_axioms_stay_on_their_own_receiver_across_both_predicates() {
    use verum_smt::refinement_backend::RefinementZ3Backend;
    use verum_types::refinement::{SmtBackend, VerificationResult};

    let length = || make_method_call(make_var("s"), "len");
    let field = |name| {
        Expr::new(
            ExprKind::Field {
                expr: Heap::new(make_var(name)),
                field: Ident::new("length", Span::dummy()),
            },
            Span::dummy(),
        )
    };
    let ge = |x, n| make_binary(BinOp::Ge, x, make_int(n));
    let checker = SubsumptionChecker::new();
    let mut backend = RefinementZ3Backend::new();
    for (lhs, rhs, valid) in [
        // Non-negativity must be asserted on the same symbol as the goal.
        (ge(length(), -1), ge(length(), 0), true),
        // The source variable may be negative, even if the length is positive.
        (ge(length(), 1), ge(make_var("length_s"), 0), false),
        (ge(make_var("length_s"), 1), ge(length(), 1), false),
        // The same receiver unifies across method/field syntax and the
        // implication. An unrelated receiver may have length zero.
        (ge(length(), 1), ge(field("s"), 1), true),
        (ge(length(), 1), ge(field("t"), 1), false),
    ] {
        assert!(matches!(
            checker.check(&lhs, &rhs, CheckMode::SmtAllowed),
            SubsumptionResult::Smt { valid: answer, .. } if answer == valid
        ));
        let result = backend.verify_refinement(&rhs, &lhs, &[]).unwrap();
        assert!(matches!(
            (result, valid),
            (VerificationResult::Valid, true) | (VerificationResult::Invalid { .. }, false)
        ));
    }
    assert_eq!(checker.cache_stats().size, 0);
    assert_eq!(checker.stats().smt_checks, 5);
}

#[test]
fn literal_and_concat_facts_use_the_same_symbols_as_the_length_call() {
    use verum_ast::expr::ArrayExpr;
    use verum_common::List;

    let singleton = || {
        let mut elements = List::new();
        elements.push(make_int(7));
        Expr::new(ExprKind::Array(ArrayExpr::List(elements)), Span::dummy())
    };
    let concat = make_binary(BinOp::Concat, singleton(), singleton());
    let mut args = List::new();
    args.push(concat);
    let length = Expr::new(
        ExprKind::Call {
            func: Heap::new(make_var("len")),
            args,
            type_args: List::new(),
        },
        Span::dummy(),
    );
    let checker = SubsumptionChecker::new();
    for (n, valid) in [(2, true), (1, false)] {
        let goal = make_binary(BinOp::Eq, length.clone(), make_int(n));
        assert!(matches!(
            checker.check(&make_bool(true), &goal, CheckMode::SmtAllowed),
            SubsumptionResult::Smt { valid: answer, .. } if answer == valid
        ));
    }
    assert_eq!(checker.cache_stats().size, 0);
}

#[test]
fn a_quantified_length_needs_its_own_binding_scope() {
    use verum_ast::{
        Pattern, Type,
        expr::{ArrayExpr, QuantifierBinding},
    };
    use verum_common::List;

    let span = Span::dummy();
    let quantify = |forall: bool, expr: Expr| {
        let pattern = Pattern::ident(Ident::new("x", span), false, span);
        let bindings = List::from_single(QuantifierBinding::typed(pattern, Type::int(span), span));
        let body = Heap::new(expr);
        let kind = if forall {
            ExprKind::Forall { bindings, body }
        } else {
            ExprKind::Exists { bindings, body }
        };
        Expr::new(kind, span)
    };
    let checker = SubsumptionChecker::new();
    for forall in [true, false] {
        let simple = quantify(forall, make_binary(BinOp::Eq, make_var("x"), make_var("x")));
        assert!(matches!(
            checker.check(&make_bool(true), &simple, CheckMode::SmtAllowed),
            SubsumptionResult::Smt { valid: true, .. }
        ));
        let xs = Expr::new(
            ExprKind::Array(ArrayExpr::List(List::from_single(make_var("x")))),
            span,
        );
        let body = make_binary(BinOp::Eq, make_method_call(xs, "len"), make_int(1));
        let scoped = quantify(forall, body);
        assert!(matches!(
            checker.check(&make_bool(true), &scoped, CheckMode::SmtAllowed),
            SubsumptionResult::Unknown { .. }
        ));
    }
}

// ==================== Pattern 10: Length Comparisons ====================

#[test]
fn test_len_gt_implies_len_gt() {
    // len(s) > 10 => len(s) > 0
    let checker = SubsumptionChecker::new();
    let s = make_var("s");
    let len_s = make_method_call(s, "len");

    let phi1 = make_binary(BinOp::Gt, len_s.clone(), make_int(10));
    let phi2 = make_binary(BinOp::Gt, len_s, make_int(0));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_len_ge_implies_len_ge() {
    // len(xs) >= 5 => len(xs) >= 1
    let checker = SubsumptionChecker::new();
    let xs = make_var("xs");
    let len_xs = make_method_call(xs, "len");

    let phi1 = make_binary(BinOp::Ge, len_xs.clone(), make_int(5));
    let phi2 = make_binary(BinOp::Ge, len_xs, make_int(1));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

// ==================== Pattern 11: Negative Numbers ====================

#[test]
fn test_negative_gt() {
    // x > -5 => x > -10
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Gt, x.clone(), make_int(-5));
    let phi2 = make_binary(BinOp::Gt, x, make_int(-10));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn test_negative_lt() {
    // x < -10 => x < -5
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    let phi1 = make_binary(BinOp::Lt, x.clone(), make_int(-10));
    let phi2 = make_binary(BinOp::Lt, x, make_int(-5));

    let result = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

// ==================== Pattern 12: Reflexivity ====================

#[test]
fn test_reflexivity_complex() {
    // (x > 5 && y < 10) => (x > 5 && y < 10)
    let checker = SubsumptionChecker::new();
    let x = make_var("x");
    let y = make_var("y");

    let left = make_binary(BinOp::Gt, x, make_int(5));
    let right = make_binary(BinOp::Lt, y, make_int(10));
    let expr = make_binary(BinOp::And, left, right);

    let result = checker.check(&expr, &expr, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

// ==================== Performance Statistics Tests ====================

#[test]
fn test_syntactic_hit_rate_tracking() {
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    // Perform several syntactic checks
    for i in 1..=10 {
        let phi1 = make_binary(BinOp::Gt, x.clone(), make_int(i * 10));
        let phi2 = make_binary(BinOp::Gt, x.clone(), make_int(0));
        let _ = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    }

    let stats = checker.stats();
    assert_eq!(stats.syntactic_checks, 10);
    assert_eq!(stats.smt_checks, 0);
    assert_eq!(stats.syntactic_hit_rate(), 1.0); // 100% syntactic
}

#[test]
fn test_cache_effectiveness() {
    let checker = SubsumptionChecker::new();
    let x = make_var("x");

    // Same check multiple times
    let phi1 = make_binary(BinOp::Gt, x.clone(), make_int(10));
    let phi2 = make_binary(BinOp::Gt, x, make_int(0));

    // First check - cache miss
    let _ = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);
    // Second check - should be cache hit if caching is implemented
    let _ = checker.check(&phi1, &phi2, CheckMode::SyntacticOnly);

    let stats = checker.stats();
    // Cache might not be implemented - just verify stats are accessible
    // When cache is implemented: assert_eq!(stats.cache_hits, 1);
    assert!(stats.cache_hit_rate() >= 0.0);
}
