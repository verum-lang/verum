//! T6836. Diagnostic names are reusable, even across incompatible contexts.

use verum_common::List;
use verum_smt::static_verification::{
    ConstraintCategory, ConstraintFormula, SafetyConstraint, StaticVerificationConfig,
    StaticVerifier, VerificationResult,
};

fn verifier(capacity: usize) -> StaticVerifier {
    StaticVerifier::new(StaticVerificationConfig {
        max_cache_size: capacity,
        constraint_timeout_ms: 10_000,
        enable_caching: true,
        auto_tactics: false,
        enable_proofs: false,
        enable_unsat_cores: false,
        ..Default::default()
    })
}

fn non_null(symbol: &str) -> SafetyConstraint {
    SafetyConstraint {
        id: "site_1".into(),
        formula: ConstraintFormula::NonNull {
            ptr_name: symbol.into(),
        },
        source_location: None,
        category: ConstraintCategory::NullCheck,
        variables: List::new(),
        description: "pointer check".into(),
    }
}

fn assert_proof(result: VerificationResult, hit: bool) {
    assert!(
        matches!(&result, VerificationResult::Proved { cached, .. } if *cached == hit),
        "expected a proof with cached={hit}, got {result:?}"
    );
}

#[test]
fn proof_cannot_escape_its_assumptions_or_preconditions() {
    for as_precondition in [false, true] {
        let mut v = verifier(8);
        let goal = non_null("p");
        v.push_context();
        if as_precondition {
            v.add_precondition(goal.clone());
        } else {
            v.add_assumption(goal.clone());
        }
        assert_proof(v.verify(&goal), false);
        assert_proof(v.verify(&goal), true);
        assert_eq!(v.stats().cache_hit_rate, 0.5);
        v.pop_context();
        assert!(matches!(
            v.verify(&goal),
            VerificationResult::Unprovable { .. }
        ));
        v.add_assumption(goal.clone());
        assert_proof(v.verify(&goal), false);
    }
}

#[test]
fn same_id_and_description_do_not_identify_a_formula() {
    let mut v = verifier(8);
    v.add_assumption(non_null("p"));
    assert_proof(v.verify(&non_null("p")), false);
    for _ in 0..2 {
        assert!(matches!(
            v.verify(&non_null("q")),
            VerificationResult::Unprovable { .. }
        ));
    }
    assert_eq!(v.stats().counterexamples_found, 2);
    assert_proof(v.verify(&non_null("p")), true);
}

#[test]
fn zero_capacity_and_single_entry_eviction_are_enforced() {
    for capacity in [0, 1] {
        let mut v = verifier(capacity);
        v.add_assumption(non_null("p"));
        v.add_precondition(non_null("q"));
        assert_proof(v.verify(&non_null("p")), false);
        assert_proof(v.verify(&non_null("p")), capacity == 1);
        assert_proof(v.verify(&non_null("q")), false);
        assert_proof(v.verify(&non_null("p")), false);
    }
}

fn bounds(symbol: &str, length: i64) -> SafetyConstraint {
    SafetyConstraint {
        formula: ConstraintFormula::BoundsCheck {
            index_var: symbol.into(),
            length_var: "len".into(),
            length_value: Some(length),
        },
        category: ConstraintCategory::BoundsCheck,
        ..non_null(symbol)
    }
}

fn assert_recoverable(result: VerificationResult, reason: &str) {
    assert!(result.needs_runtime_check());
    assert!(
        matches!(&result, VerificationResult::Error { message, recoverable: true }
            if message.as_str() == reason),
        "expected {reason}, got {result:?}"
    );
}

#[test]
fn inconsistent_premises_cannot_create_or_reuse_a_proof() {
    for reverse in [false, true] {
        let mut v = verifier(8);
        let p = non_null("p");
        let q = non_null("q");
        // A positive witness is possible here: p=1, q=0.
        v.add_assumption(bounds("p", 2));
        if reverse {
            v.add_precondition(p.clone());
        } else {
            v.add_assumption(p.clone());
        }
        assert_proof(v.verify(&p), false);
        assert_proof(v.verify(&p), true);
        assert!(matches!(
            v.verify(&q),
            VerificationResult::Unprovable { .. }
        ));
        v.push_context();
        // The new bound forces p=0, inconsistent with the outer scope.
        if reverse {
            v.add_assumption(bounds("p", 1));
        } else {
            v.add_precondition(bounds("p", 1));
        }
        for goal in [&p, &q, &q] {
            assert_recoverable(v.verify(goal), "Inconsistent verification hypotheses");
        }
        assert_eq!(v.stats().errors, 3);
        v.pop_context();
        assert!(matches!(
            v.verify(&q),
            VerificationResult::Unprovable { .. }
        ));
        assert_proof(v.verify(&p), false);
        assert_proof(v.verify(&p), true);
    }
}

#[test]
fn an_untranslated_premise_cannot_disappear_from_a_cacheable_proof() {
    for pre in [false, true] {
        let mut v = verifier(8);
        let p = non_null("p");
        v.add_assumption(p.clone());
        assert_proof(v.verify(&p), false);
        let unknown = SafetyConstraint {
            formula: ConstraintFormula::Custom {
                formula: "false".into(),
            },
            ..p.clone()
        };
        let reason = if pre {
            v.add_precondition(unknown);
            "Failed to translate precondition_0 to Z3"
        } else {
            v.add_assumption(unknown);
            "Failed to translate assumption_1 to Z3"
        };
        for _ in 0..2 {
            assert_recoverable(v.verify(&p), reason);
        }
        assert_eq!(v.stats().errors, 2);
        assert_eq!(v.stats().cache_hit_rate, 0.0);
    }
}

#[test]
fn an_exhausted_budget_never_populates_the_cache() {
    let mut v = StaticVerifier::new(StaticVerificationConfig {
        constraint_timeout_ms: 0,
        enable_caching: true,
        max_cache_size: 1,
        ..Default::default()
    });
    let p = non_null("p");
    v.add_precondition(p.clone());
    for _ in 0..2 {
        assert!(matches!(v.verify(&p), VerificationResult::Timeout { .. }));
    }
    assert_eq!(v.stats().timeouts, 2);
    assert_eq!(v.stats().cache_hit_rate, 0.0);
}
