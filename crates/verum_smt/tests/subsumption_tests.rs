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
// Tests for subsumption module
// Migrated from src/subsumption.rs per AGENTS.md standards

use verum_smt::subsumption::{CheckMode, SubsumptionChecker, SubsumptionConfig, SubsumptionResult};

use verum_ast::expr::{BinOp, Expr, ExprKind, UnOp};
use verum_ast::literal::{Literal, LiteralKind};
use verum_ast::span::Span;
use verum_common::Heap;

fn make_bool(b: bool) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal {
            kind: LiteralKind::Bool(b),
            span: Span::dummy(),
        }),
        Span::dummy(),
    )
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

#[test]
fn test_reflexivity() {
    let checker = SubsumptionChecker::new();
    let expr = make_bool(true);

    let result = checker.check(&expr, &expr, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
    assert!(matches!(result, SubsumptionResult::Syntactic(true)));
}

#[test]
fn boolean_implication_table_in_both_modes() {
    let checker = SubsumptionChecker::new();
    for (p, q, valid) in [
        (false, false, true),
        (false, true, true),
        (true, false, false),
        (true, true, true),
    ] {
        for mode in [CheckMode::SyntacticOnly, CheckMode::SmtAllowed] {
            assert_eq!(
                checker.check(&make_bool(p), &make_bool(q), mode),
                SubsumptionResult::Syntactic(valid),
                "{p} => {q} in {mode:?}"
            );
        }
    }
    assert_eq!(checker.stats().smt_checks, 0);
}

#[test]
fn refinement_distinguishes_sat_from_implication() {
    use verum_smt::refinement_backend::RefinementZ3Backend;
    use verum_types::refinement::{SmtBackend, SmtResult, VerificationResult};

    let mut backend = RefinementZ3Backend::new();
    let yes = make_bool(true);
    let no = make_bool(false);
    assert!(matches!(backend.check(&yes), Ok(SmtResult::Sat)));
    assert!(matches!(backend.check(&no), Ok(SmtResult::Unsat)));
    assert!(matches!(
        backend.verify_refinement(&no, &yes, &[]),
        Ok(VerificationResult::Invalid { .. })
    ));
    assert!(matches!(
        backend.verify_refinement(&no, &no, &[]),
        Ok(VerificationResult::Valid)
    ));
}

#[test]
fn test_conjunction() {
    let checker = SubsumptionChecker::new();
    let a = make_bool(true);
    let b = make_bool(false);
    let a_and_b = make_binary(BinOp::And, a.clone(), b.clone());

    // (a && b) => a
    let result = checker.check(&a_and_b, &a, CheckMode::SyntacticOnly);
    assert!(result.is_valid());

    // (a && b) => b
    let result = checker.check(&a_and_b, &b, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
}

#[test]
fn test_disjunction() {
    let checker = SubsumptionChecker::new();
    let a = make_bool(true);
    let b = make_bool(false);
    let a_or_b = make_binary(BinOp::Or, a.clone(), b.clone());

    // a => (a || b)
    let result = checker.check(&a, &a_or_b, CheckMode::SyntacticOnly);
    assert!(result.is_valid());

    // b => (a || b)
    let result = checker.check(&b, &a_or_b, CheckMode::SyntacticOnly);
    assert!(result.is_valid());
}

fn counts(checker: &SubsumptionChecker, smt: u64, hits: u64, entries: usize) {
    let stats = checker.stats();
    assert_eq!(stats.syntactic_checks, 0);
    assert_eq!(stats.smt_checks, smt);
    assert_eq!(stats.cache_misses, smt);
    assert_eq!(stats.cache_hits, hits);
    assert_eq!(checker.cache_stats().size, entries);
}

fn smt(checker: &SubsumptionChecker, lhs: &Expr, rhs: &Expr, expected: bool) {
    assert!(matches!(
        checker.check(lhs, rhs, CheckMode::SmtAllowed),
        SubsumptionResult::Smt { valid, .. } if valid == expected
    ));
}

fn var(name: &str) -> Expr {
    Expr::ident(verum_ast::Ident::new(name, Span::dummy()))
}

fn int(n: i128) -> Expr {
    Expr::literal(Literal::int(n, Span::dummy()))
}

#[test]
fn test_cache() {
    let checker = SubsumptionChecker::new();
    let (x, y) = (var("x"), var("y"));
    // A bare path is not a Bool in the subsumption translator. The fallback
    // produces Int constants, so neither attempt establishes a cache entry.
    for _ in 0..2 {
        assert!(matches!(
            checker.check(&x, &y, CheckMode::SmtAllowed),
            SubsumptionResult::Unknown { .. }
        ));
    }
    counts(&checker, 2, 0, 0);
    for _ in 0..2 {
        let distinct = make_binary(BinOp::Eq, var("x"), var("y"));
        smt(&checker, &make_bool(true), &distinct, false);
    }
    counts(&checker, 3, 1, 1);
    assert_eq!(checker.stats().cache_hit_rate(), 0.25);
}

#[test]
fn fallback_parens_with_opposite_answers_never_alias() {
    // The old key encoded only the Paren discriminant. The full translator
    // unwraps it, so a hit could change both the valid and invalid answers.
    for first in [true, false] {
        let checker = SubsumptionChecker::new();
        for value in [first, !first, first] {
            let paren = Expr::new(ExprKind::Paren(Heap::new(make_bool(value))), Span::dummy());
            smt(&checker, &make_bool(true), &paren, value);
            let nested = make_binary(BinOp::And, make_bool(true), paren);
            smt(&checker, &make_bool(true), &nested, value);
        }
        counts(&checker, 6, 0, 0);
    }
}

#[test]
fn cache_requires_the_expected_sort_and_plain_operands() {
    let checker = SubsumptionChecker::new();
    let lhs = make_bool(true);
    let plain = make_binary(BinOp::Eq, int(1), int(1));
    let mut annotated = int(1);
    annotated.check_eliminated = true;
    let marked = make_binary(BinOp::Eq, int(1), annotated);
    // Bool equality needs the full translator. Eq in the local fragment
    // accepts only two Int operands.
    let other_sort = make_binary(BinOp::Eq, make_bool(true), make_bool(false));
    for _ in 0..2 {
        smt(&checker, &lhs, &plain, true);
        smt(&checker, &lhs, &marked, true);
        smt(&checker, &lhs, &other_sort, false);
    }
    counts(&checker, 5, 1, 1);
}

#[test]
fn exact_cache_key_keeps_operators_order_and_implication_direction() {
    let checker = SubsumptionChecker::new();
    let goal = |op, x, y| make_binary(BinOp::Gt, make_binary(op, int(x), int(y)), int(0));
    for _ in 0..2 {
        smt(&checker, &make_bool(true), &goal(BinOp::Add, 1, 2), true);
        smt(&checker, &make_bool(true), &goal(BinOp::Sub, 1, 2), false);
        smt(&checker, &make_bool(true), &goal(BinOp::Sub, 2, 1), true);
        let all = make_binary(BinOp::Eq, var("x"), var("x"));
        let some = make_binary(BinOp::Gt, var("x"), int(0));
        smt(&checker, &all, &some, false);
        smt(&checker, &some, &all, true);
    }
    counts(&checker, 5, 5, 5);
}

#[test]
fn cache_bounds_are_per_pair_and_never_truncate() {
    let checker = SubsumptionChecker::new();
    // true, Gt, a length-prefixed name and a tagged integer occupy 23 + n bytes.
    let long = std::str::from_utf8(&[b'x'; 490]).unwrap();
    let at = make_binary(BinOp::Gt, var(&long[..489]), int(0));
    let over = make_binary(BinOp::Gt, var(long), int(0));
    for _ in 0..2 {
        smt(&checker, &make_bool(true), &at, false);
        smt(&checker, &make_bool(true), &over, false);
    }
    counts(&checker, 3, 1, 1);

    // Five balanced levels give 63 nodes, plus one for the premise.
    let mut tree = make_bool(true);
    for _ in 0..5 {
        tree = make_binary(BinOp::And, tree.clone(), tree);
    }
    let larger = Expr::new(
        ExprKind::Unary {
            op: UnOp::Not,
            expr: Heap::new(tree.clone()),
        },
        Span::dummy(),
    );
    for _ in 0..2 {
        smt(&checker, &make_bool(true), &tree, true);
        smt(&checker, &make_bool(true), &larger, false);
    }
    counts(&checker, 6, 2, 2);
}

#[test]
fn cache_capacity_zero_and_eviction_keep_solver_accounting() {
    for cache_size in [0, 1] {
        let checker = SubsumptionChecker::with_config(SubsumptionConfig {
            cache_size,
            ..SubsumptionConfig::default()
        });
        let lhs = make_bool(true);
        for (n, valid) in [(1, true), (0, false), (1, true), (1, true)] {
            smt(
                &checker,
                &lhs,
                &make_binary(BinOp::Gt, int(n), int(0)),
                valid,
            );
        }
        if cache_size == 0 {
            counts(&checker, 4, 0, 0);
        } else {
            counts(&checker, 3, 1, 1);
        }
    }
}
