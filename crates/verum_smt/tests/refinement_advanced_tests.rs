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
// Advanced refinement type verification tests
//

// Tests for:
// - Constraint propagation
// - Dependent refinement types
// - Incremental verification
// - Parallel verification

use verum_ast::literal::IntLit;
use verum_ast::{Expr, ExprKind, Literal, LiteralKind, Span, Type, TypeKind};
use verum_smt::{
    Context, IncrementalVerifier, RefinementVerifier, VerifyMode, verify_batch_incremental,
    verify_parallel,
};

// Helper to create Int type
fn int_type() -> Type {
    Type::new(TypeKind::Int, Span::dummy())
}

// Helper to create literal expression
fn int_literal(value: i64) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal {
            kind: LiteralKind::Int(IntLit {
                value: value as i128,
                suffix: None,
            }),
            span: Span::dummy(),
        }),
        Span::dummy(),
    )
}

#[test]
fn test_constraint_propagation() {
    let verifier = RefinementVerifier::new();

    // Create a simple type for testing
    let base_ty = int_type();

    // Test constraint propagation (would need actual refinement types)
    let constraints = verifier.propagate_constraints(&base_ty);

    // Base type has no constraints
    assert_eq!(constraints.len(), 0);
}

#[test]
fn test_dependent_refinement_verification() {
    let mut verifier = RefinementVerifier::new();

    // Create dependencies: n = 10
    let dependencies = vec![("n".into(), int_literal(10))];

    // Test with a simple type (would need actual refinement type with dependencies)
    let ty = int_type();

    let result = verifier.verify_dependent_refinement(&ty, &dependencies);

    // Should succeed for non-refinement types
    assert!(result.is_ok());
}

fn bool_literal(value: bool) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal::bool(value, Span::dummy())),
        Span::dummy(),
    )
}

fn float_literal(value: f64) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal::float(value, Span::dummy())),
        Span::dummy(),
    )
}

/// Pre-fix `verify_dependent_refinement` created every dependency
/// as `Int::new_const(name)` regardless of the value expression's
/// actual sort — Bool dependencies dropped silently because the
/// `as_int()` guard skipped the equality assertion. Post-fix the
/// dependency loop dispatches on the translated value's sort, so
/// a Bool dependency creates a Bool::new_const and asserts a Bool
/// equality. The test pins that the call no longer panics or
/// returns a translation error on a Bool dependency — pre-fix
/// would have silently produced a vacuous binding.
#[test]
fn dependent_refinement_accepts_bool_dependency() {
    let mut verifier = RefinementVerifier::new();
    let dependencies = vec![("flag".into(), bool_literal(true))];
    let ty = int_type();
    let result = verifier.verify_dependent_refinement(&ty, &dependencies);
    assert!(
        result.is_ok(),
        "Bool dependency must verify cleanly post-fix: {:?}",
        result.err()
    );
}

/// Same story for Real (Float) dependencies — pre-fix the
/// `as_int()` guard rejected them, post-fix the Real arm
/// dispatches.
#[test]
fn dependent_refinement_accepts_real_dependency() {
    let mut verifier = RefinementVerifier::new();
    let dependencies = vec![("ratio".into(), float_literal(0.5))];
    let ty = int_type();
    let result = verifier.verify_dependent_refinement(&ty, &dependencies);
    assert!(
        result.is_ok(),
        "Real dependency must verify cleanly post-fix: {:?}",
        result.err()
    );
}

/// Mixed-sort dependencies — Int + Bool + Real in a single call
/// must each route to their correct Z3 const sort. Pre-fix all
/// three would have collapsed onto Int, with the non-Int two
/// dropped silently.
#[test]
fn dependent_refinement_accepts_mixed_sort_dependencies() {
    let mut verifier = RefinementVerifier::new();
    let dependencies = vec![
        ("count".into(), int_literal(7)),
        ("active".into(), bool_literal(false)),
        ("scale".into(), float_literal(1.5)),
    ];
    let ty = int_type();
    let result = verifier.verify_dependent_refinement(&ty, &dependencies);
    assert!(
        result.is_ok(),
        "mixed-sort dependencies must verify cleanly post-fix: {:?}",
        result.err()
    );
}

#[test]
fn test_verify_mode_runtime() {
    let verifier = RefinementVerifier::with_mode(VerifyMode::Runtime);

    // Runtime mode should skip SMT verification
    let ty = int_type();

    let result = verifier.verify_refinement(&ty, None, Some(VerifyMode::Runtime));

    // Runtime mode may succeed or return error depending on implementation
    // The key is that it doesn't hang or crash
    if result.is_ok() {
        // Median-of-5 of the reported cost: the skipped-SMT path is
        // deterministic, so repeat calls stay Ok; one preempted sample
        // must not fail the mode contract.
        let duration = verum_test_support::median_reported(5, || {
            verifier
                .verify_refinement(&ty, None, Some(VerifyMode::Runtime))
                .expect("runtime mode was Ok above; deterministic path")
                .cost
                .duration
        });
        assert!(duration.as_millis() < 10);
    }
    // Error is also acceptable for runtime mode with no actual refinement
}

#[test]
fn test_incremental_verifier() {
    let context = Context::new();
    let mut verifier = IncrementalVerifier::new(&context);
    assert!(verifier.pop().is_err());

    // Test scope management
    assert_eq!(verifier.scope_depth(), 0);

    verifier.push();
    assert_eq!(verifier.scope_depth(), 1);

    verifier.push();
    assert_eq!(verifier.scope_depth(), 2);

    verifier.pop().unwrap();
    assert_eq!(verifier.scope_depth(), 1);

    verifier.pop().unwrap();
    assert_eq!(verifier.scope_depth(), 0);
}

#[test]
fn test_parallel_verification() {
    let context = Context::new();

    // Create multiple constraints
    let constraints = vec![(int_type(), None), (int_type(), None), (int_type(), None)];

    let results = verify_parallel(&context, &constraints, VerifyMode::Auto);

    // Verify we get results for all constraints
    assert_eq!(results.len(), 3);
    // Results may succeed or fail depending on Z3 configuration
    // Just verify the API works correctly
}

#[test]
fn test_batch_incremental_verification() {
    let context = Context::new();

    // Create batch of constraints
    let constraints = vec![(int_type(), None), (int_type(), None)];

    let results = verify_batch_incremental(&context, &constraints, VerifyMode::Auto);

    // Verify we get results for all constraints
    assert_eq!(results.len(), 2);
    // Results may succeed or fail depending on Z3 configuration
}

#[test]
fn test_complexity_categorization() {
    use verum_smt::{PredicateComplexity, categorize_complexity};

    let ty = int_type();
    let complexity = categorize_complexity(&ty);

    // Simple types should be Simple complexity
    assert_eq!(complexity, PredicateComplexity::Simple);
}

#[test]
fn test_needs_smt_verification() {
    use verum_smt::needs_smt_verification;

    let ty = int_type();

    // Runtime mode never needs SMT
    assert!(!needs_smt_verification(&ty, VerifyMode::Runtime));

    // Proof mode needs SMT for refinement types (but not for base types)
    assert!(!needs_smt_verification(&ty, VerifyMode::Proof));

    // Auto mode depends on complexity
    assert!(!needs_smt_verification(&ty, VerifyMode::Auto));
}

#[test]
fn test_is_refinement_type() {
    use verum_smt::is_refinement_type;

    let ty = int_type();
    assert!(!is_refinement_type(&ty));

    // Would test with actual refinement type:
    // let refined_ty = create_refinement_type(...);
    // assert!(is_refinement_type(&refined_ty));
}

#[test]
fn test_extract_predicate() {
    use verum_smt::extract_predicate;

    let ty = int_type();
    let predicate = extract_predicate(&ty);

    // Base type has no predicate
    assert!(predicate.is_none());
}

#[test]
fn test_subsumption_checking() {
    let verifier = RefinementVerifier::new();
    let result = verifier.check_subsumption(
        &int_type(),
        &int_type(),
        verum_smt::CheckMode::SyntacticOnly,
    );
    assert!(matches!(
        result,
        verum_smt::SubsumptionResult::Unknown { .. }
    ));
}

mod typed_subsumption {
    use super::{bool_literal, float_literal, int_literal, int_type};
    use verum_ast::{BinOp, Expr, ExprKind, Ident, RefinementPredicate, Span, Type, TypeKind};
    use verum_common::{Heap, span::FileId};
    use verum_smt::{CheckMode, RefinementVerifier, SubsumptionResult};

    fn binary(op: BinOp, left: Expr, right: Expr) -> Expr {
        Expr::new(
            ExprKind::Binary {
                op,
                left: Heap::new(left),
                right: Heap::new(right),
            },
            Span::dummy(),
        )
    }

    fn refined(base: Type, binding: Option<Ident>, expr: Expr) -> Type {
        let span = base.span;
        let predicate = RefinementPredicate::with_binding(expr, binding, span);
        Type::new(
            TypeKind::Refined {
                base: Heap::new(base),
                predicate: Heap::new(predicate),
            },
            span,
        )
    }

    #[test]
    fn domains_are_checked_before_boolean_shortcuts() {
        let verifier = RefinementVerifier::new();
        let yes = |base| refined(base, None, bool_literal(true));
        let int = yes(int_type());
        let boolean = yes(Type::bool(Span::dummy()));
        let unresolved = yes(Type::inferred(Span::dummy()));
        for mode in [CheckMode::SyntacticOnly, CheckMode::SmtAllowed] {
            let plain = int_type();
            for (sub, sup) in [
                (&plain, &int),
                (&int, &plain),
                (&int, &boolean),
                (&boolean, &int),
                (&unresolved, &unresolved),
            ] {
                assert!(matches!(
                    verifier.check_subsumption(sub, sup, mode),
                    SubsumptionResult::Unknown { .. }
                ));
            }
            assert_eq!(
                verifier.check_subsumption(&boolean, &boolean, mode),
                SubsumptionResult::Syntactic(true)
            );
        }
        assert_eq!(verifier.subsumption_stats().smt_checks, 0);
    }

    #[test]
    fn projection_checks_the_subject_before_matching_a_variable() {
        let verifier = RefinementVerifier::new();
        let name = |s: &str, pos: u32| Ident::new(s, Span::new(pos, pos + 1, FileId::new(2)));
        let value = name("p", 1);
        let sub = refined(
            Type::bool(value.span),
            Some(value),
            binary(BinOp::And, Expr::ident(name("p", 4)), bool_literal(true)),
        );
        let target = |binding| {
            refined(
                Type::bool(Span::dummy()),
                binding,
                Expr::ident(name("p", 15)),
            )
        };
        for mode in [CheckMode::SyntacticOnly, CheckMode::SmtAllowed] {
            let same = target(Some(name("p", 10)));
            assert_eq!(
                verifier.check_subsumption(&sub, &same, mode),
                SubsumptionResult::Syntactic(true)
            );
            // Identical text in the conclusion now denotes a free p.
            for different in [target(Some(name("q", 10))), target(None)] {
                assert!(matches!(
                    verifier.check_subsumption(&sub, &different, mode),
                    SubsumptionResult::Unknown { .. }
                ));
            }
        }
        assert_eq!(verifier.subsumption_stats().syntactic_checks, 2);
    }

    #[test]
    fn float_projection_preserves_the_literal_without_integer_reasoning() {
        let verifier = RefinementVerifier::new();
        let gt = |n| {
            let it = Expr::ident(Ident::new("it", Span::dummy()));
            binary(BinOp::Gt, it, float_literal(n))
        };
        let float = |expr| refined(Type::float(Span::dummy()), None, expr);
        let premise = float(binary(BinOp::And, bool_literal(true), gt(0.25)));
        for mode in [CheckMode::SyntacticOnly, CheckMode::SmtAllowed] {
            assert_eq!(
                verifier.check_subsumption(&premise, &float(gt(0.25)), mode),
                SubsumptionResult::Syntactic(true)
            );
            // 0.5 satisfies only the premise. Projecting 0.75 or rounding
            // the bounds to integers would both erase that distinction.
            assert!(matches!(
                verifier.check_subsumption(&premise, &float(gt(0.75)), mode),
                SubsumptionResult::Unknown { .. }
            ));
        }
        let stats = verifier.subsumption_stats();
        assert_eq!(stats.syntactic_checks, 2);
        assert_eq!(stats.smt_checks, 0);
        assert_eq!(stats.cache_hits, 0);
    }

    #[test]
    fn cached_integer_emptiness_does_not_close_a_float_interval() {
        let verifier = RefinementVerifier::new();
        let cmp = |op, n| {
            let it = Expr::ident(Ident::new("it", Span::dummy()));
            binary(op, it, int_literal(n))
        };
        let check = |base: Type, mode| {
            let open = binary(BinOp::And, cmp(BinOp::Gt, 0), cmp(BinOp::Lt, 1));
            let sub = refined(base.clone(), None, open);
            let sup = refined(base, None, bool_literal(false));
            verifier.check_subsumption(&sub, &sup, mode)
        };
        assert!(matches!(
            check(int_type(), CheckMode::SyntacticOnly),
            SubsumptionResult::Unknown { .. }
        ));
        for _ in 0..2 {
            assert!(matches!(
                check(int_type(), CheckMode::SmtAllowed),
                SubsumptionResult::Smt { valid: true, .. }
            ));
            // 0.5 is an inhabitant. No typed Float translation is available
            // on this path, so even the warm cache cannot prove emptiness.
            assert!(matches!(
                check(Type::float(Span::dummy()), CheckMode::SmtAllowed),
                SubsumptionResult::Unknown { .. }
            ));
        }
        let stats = verifier.subsumption_stats();
        assert_eq!(stats.smt_checks, 1);
        assert_eq!(stats.cache_hits, 1);
    }

    #[test]
    fn float_strict_bounds_weaken_only_with_identical_ordered_operands() {
        use verum_ast::literal::{FloatLit, FloatSuffix, Literal, LiteralKind};

        let verifier = RefinementVerifier::new();
        let at = |pos: u32| Span::new(pos, pos + 1, FileId::new(1));
        let var = |name: &str, pos| Expr::ident(Ident::new(name, at(pos)));
        let cmp = |op, name: &str, n, pos: u32| {
            let limit = Expr::literal(Literal::float(n, at(pos + 2)));
            binary(op, var(name, pos), limit)
        };
        let float = |expr| refined(Type::float(at(0)), None, expr);
        let tagged = || {
            let lit = FloatLit::with_suffix(0.25, FloatSuffix::F32);
            Expr::literal(Literal::new(LiteralKind::Float(lit), at(5)))
        };
        for (strict, weak) in [(BinOp::Gt, BinOp::Ge), (BinOp::Lt, BinOp::Le)] {
            let premise = cmp(strict, "it", 0.25, 1);
            let goal = cmp(weak, "it", 0.25, 8);
            for mode in [CheckMode::SyntacticOnly, CheckMode::SmtAllowed] {
                for name in [None, Some("x")] {
                    let side = |op, pos| {
                        refined(
                            Type::float(at(pos)),
                            name.map(|s| Ident::new(s, at(pos))),
                            cmp(op, name.unwrap_or("it"), 0.25, pos),
                        )
                    };
                    assert_eq!(
                        verifier.check_subsumption(&side(strict, 1), &side(weak, 8), mode),
                        SubsumptionResult::Syntactic(true)
                    );
                }
            }

            let reversed = |op| binary(op, super::float_literal(0.25), var("it", 1));
            let suffix = |op| binary(op, var("it", 1), tagged());
            let adjacent = f64::from_bits(0.25_f64.to_bits() + 1);
            let opposite = if weak == BinOp::Ge {
                BinOp::Le
            } else {
                BinOp::Ge
            };
            let mut dispatched = goal.clone();
            dispatched.resolved_call_target =
                Some(verum_ast::expr::ResolvedCallTarget::TensorBinary);
            for (a, b) in [
                (premise.clone(), cmp(weak, "it", adjacent, 8)),
                (premise.clone(), cmp(opposite, "it", 0.25, 8)),
                (premise.clone(), dispatched),
                (premise.clone(), cmp(weak, "other", 0.25, 8)),
                (cmp(strict, "other", 0.25, 1), cmp(weak, "other", 0.25, 8)),
                (premise.clone(), reversed(weak)),
                (reversed(strict), goal.clone()),
                (reversed(strict), reversed(weak)),
                (goal.clone(), premise.clone()),
                (premise.clone(), suffix(weak)),
                (suffix(strict), suffix(weak)),
                (premise.clone(), binary(weak, var("it", 8), int_literal(0))),
                (cmp(strict, "it", 0.0, 1), cmp(weak, "it", -0.0, 8)),
                (cmp(strict, "it", f64::NAN, 1), cmp(weak, "it", f64::NAN, 8)),
                (
                    cmp(strict, "it", f64::INFINITY, 1),
                    cmp(weak, "it", f64::INFINITY, 8),
                ),
            ] {
                assert!(matches!(
                    verifier.check_subsumption(&float(a), &float(b), CheckMode::SmtAllowed),
                    SubsumptionResult::Unknown { .. }
                ));
            }
            assert!(matches!(
                verifier.check_subsumption(
                    &float(premise),
                    &refined(int_type(), None, goal),
                    CheckMode::SmtAllowed
                ),
                SubsumptionResult::Unknown { .. }
            ));
        }
        let stats = verifier.subsumption_stats();
        assert_eq!(stats.syntactic_checks, 8);
        assert_eq!(stats.smt_checks, 0);
        assert_eq!(stats.cache_hits, 0);
    }
}

#[test]
fn test_cache_statistics() {
    let verifier = RefinementVerifier::new();

    let stats = verifier.cache_stats();

    // Initially should have 0 size
    assert_eq!(stats.size, 0);
}

#[test]
fn test_clear_caches() {
    let verifier = RefinementVerifier::new();

    // Should not panic
    verifier.clear_caches();

    let stats = verifier.cache_stats();
    assert_eq!(stats.size, 0);
}
