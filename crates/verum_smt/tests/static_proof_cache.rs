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

fn point(name: &str, base_addr: i64) -> SafetyConstraint {
    SafetyConstraint {
        formula: ConstraintFormula::ReferenceValid {
            ptr_name: name.into(),
            base_addr,
            size: 1,
        },
        category: ConstraintCategory::CbgrSafety,
        ..non_null(name)
    }
}

fn double(bit_width: u8) -> SafetyConstraint {
    SafetyConstraint {
        formula: ConstraintFormula::ArithmeticSafe {
            operation: verum_smt::static_verification::ArithOp::Add,
            operands: vec!["x".into(), "x".into()].into(),
            bit_width,
        },
        category: ConstraintCategory::Arithmetic,
        ..non_null("x")
    }
}

#[test]
fn signed_limits_are_exact_even_when_the_exclusive_bound_exceeds_i64() {
    for (x, fits) in [
        (i64::MIN / 2 - 1, false),
        (i64::MIN / 2, true),
        (i64::MAX / 2, true),
        (i64::MAX / 2 + 1, false),
    ] {
        let mut v = verifier(8);
        v.add_assumption(point("x", x));
        if fits {
            assert_proof(v.verify(&double(64)), false);
        } else {
            assert!(matches!(
                v.verify(&double(64)),
                VerificationResult::Unprovable { .. }
            ));
        }
        assert_proof(v.verify(&double(128)), false);
        assert_proof(v.verify(&double(u8::MAX)), false);
    }
    let mut v = verifier(8);
    v.add_assumption(bounds("x", i64::MAX));
    v.add_precondition(double(128));
    let narrow = bounds("x", i64::MAX / 2 + 1);
    for _ in 0..2 {
        assert!(matches!(
            v.verify(&narrow),
            VerificationResult::Unprovable { .. }
        ));
    }
    v.add_precondition(double(0));
    assert_recoverable(v.verify(&narrow), "Failed to translate precondition_1 to Z3");
}

#[test]
fn exclusive_pointer_end_and_countermodel_keep_the_original_address() {
    use verum_smt::CounterExampleValue;
    use verum_smt::static_verification::{VariableInfo, VariableType};

    let mut v = verifier(8);
    let name = "lifetime_start_r";
    v.add_assumption(point(name, i64::MAX));
    assert_proof(v.verify(&non_null(name)), false);
    let mut goal = bounds(name, i64::MAX);
    goal.variables.push(VariableInfo {
        name: name.into(),
        var_type: VariableType::Ptr,
        source_name: None,
    });
    let VerificationResult::Unprovable { counterexample, .. } = v.verify(&goal) else {
        panic!("the last address is the excluded endpoint of the goal");
    };
    assert!(matches!(
        counterexample.base.get(name),
        Some(CounterExampleValue::Int(i64::MAX))
    ));
}

#[test]
fn lifetime_endpoints_cannot_capture_source_names_even_with_the_internal_prefix() {
    let within = |child: &str, owner: &str| SafetyConstraint {
        formula: ConstraintFormula::LifetimeValid {
            ref_lifetime: child.into(),
            owner_lifetime: owner.into(),
        },
        category: ConstraintCategory::Lifetime,
        ..non_null(child)
    };
    let mut v = verifier(8);
    v.add_assumption(within("r", "o"));
    v.add_precondition(within("o", "p"));
    assert_proof(v.verify(&within("r", "p")), false);
    for (known, independent) in [
        ("o_start", "r_start"),
        ("lifetime_start_o", "lifetime_start_r"),
        ("r_end", "o_end"),
        ("lifetime_end_r", "lifetime_end_o"),
    ] {
        v.push_context();
        v.add_assumption(point(known, 1));
        let goal = SafetyConstraint {
            formula: ConstraintFormula::DivisionSafe {
                divisor_var: independent.into(),
            },
            ..non_null(independent)
        };
        assert!(matches!(
            v.verify(&goal),
            VerificationResult::Unprovable { .. }
        ));
        v.pop_context();
    }
}
