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
// Tests for unsat_core module
// Migrated from src/unsat_core.rs per AGENTS.md standards
// FIXED (Session 23): Tests enabled
// #![cfg(feature = "unsat_core_tests_disabled")]

use verum_common::{Maybe, Text};
use z3::ast::Bool;

use verum_smt::unsat_core::*;

#[test]
fn test_unsat_core_extraction() {
    let mut extractor = UnsatCoreExtractor::new(Default::default());

    // Create contradictory assertions using the z3 global context
    let x = Bool::new_const("x");
    let not_x = x.not();

    extractor.track(TrackedAssertion {
        id: Text::from("A1"),
        assertion: x.clone(),
        source: Maybe::Some(Text::from("test.rs:10")),
        category: AssertionCategory::Precondition,
        description: Maybe::Some(Text::from("x must be true")),
    });

    extractor.track(TrackedAssertion {
        id: Text::from("A2"),
        assertion: not_x,
        source: Maybe::Some(Text::from("test.rs:11")),
        category: AssertionCategory::Precondition,
        description: Maybe::Some(Text::from("x must be false")),
    });

    // Extract core should find both assertions
    let result = extractor.extract_core();
    assert!(result.is_ok());
    if let Ok(core) = result {
        assert_eq!(core.core.len(), 2);
    }
}

fn named(id: &str, assertion: Bool) -> TrackedAssertion {
    TrackedAssertion {
        id: id.into(),
        assertion,
        source: Some("contract.vr:43".into()),
        category: AssertionCategory::UserAssertion,
        description: None,
    }
}

fn contradiction(config: UnsatCoreConfig) -> UnsatCoreExtractor {
    let mut extractor = UnsatCoreExtractor::new(config);
    let p = Bool::new_const("subject");
    extractor.track(named("rule", p.clone()));
    extractor.track(named("negated_goal", p.not()));
    extractor.track(named("unused", Bool::from_bool(true)));
    extractor
}

#[test]
fn unattempted_minimization_does_not_claim_irreducibility() {
    for (minimize, quick_extraction, max_iterations, expected) in [
        (true, true, 100, Irreducibility::SkippedQuick),
        (false, false, 100, Irreducibility::NotRequested),
        (true, false, 0, Irreducibility::IterationLimit),
    ] {
        let mut e = contradiction(UnsatCoreConfig {
            minimize,
            quick_extraction,
            max_iterations,
            ..Default::default()
        });
        let result = e.extract_core().unwrap();
        assert!(!result.is_minimal);
        assert_eq!(result.audit.sufficiency, CoreCheck::Unsat);
        assert_eq!(result.audit.irreducibility, expected);
        assert!(result.audit.deletions.is_empty());
    }
}

#[test]
fn raw_conflict_and_every_original_deletion_are_rechecked() {
    let mut e = contradiction(Default::default());
    let result = e.extract_core().unwrap();
    assert!(result.is_minimal);
    assert_eq!(result.audit.irreducibility, Irreducibility::Confirmed);
    assert_eq!(result.audit.deletions.len(), 2);
    for (check, assertion) in result.audit.deletions.iter().zip(result.core.iter()) {
        assert_eq!(check.omitted, assertion.id);
        assert_eq!(check.remaining, CoreCheck::Sat);
    }
    let all = e
        .audit_core(
            &["unused".into(), "rule".into(), "negated_goal".into()],
            Some("negated_goal"),
        )
        .unwrap();
    assert_eq!(all.sufficiency, CoreCheck::Unsat);
    assert_eq!(all.irreducibility, Irreducibility::Redundant);
    assert_eq!(all.deletions.len(), 3);
    assert_eq!(all.deletions[2].omitted.as_str(), "unused");
    assert_eq!(all.deletions[2].remaining, CoreCheck::Unsat);
    assert_eq!(all.hypotheses, Some(CoreCheck::Sat));
    let partial = e
        .audit_core(&["rule".into()], Some("negated_goal"))
        .unwrap();
    assert_eq!(partial.sufficiency, CoreCheck::Sat);
    assert_eq!(partial.irreducibility, Irreducibility::Insufficient);
    assert!(partial.deletions.is_empty());
}

#[test]
fn inconsistent_hypotheses_outside_the_core_are_visible() {
    let mut e = contradiction(Default::default());
    e.track(named(
        "conflicting_premise",
        Bool::new_const("subject").not(),
    ));
    let audit = e
        .audit_core(
            &["rule".into(), "negated_goal".into()],
            Some("negated_goal"),
        )
        .unwrap();
    assert_eq!(audit.irreducibility, Irreducibility::Confirmed);
    assert_eq!(audit.hypotheses, Some(CoreCheck::Unsat));
}

#[test]
fn labels_cannot_capture_program_symbols_or_alias_another_assertion() {
    let mut e = UnsatCoreExtractor::new(Default::default());
    // An assumption literally named x would turn satisfiable !x into a conflict.
    e.track(named("x", Bool::new_const("x").not()));
    assert!(e.extract_core().unwrap_err().contains("satisfiable"));
    assert!(e.audit_core(&["missing".into()], None).is_err());
    assert!(e.audit_core(&["x".into()], Some("wrong_goal")).is_err());
    assert!(e.audit_core(&["x".into(), "x".into()], None).is_err());
    e.track(named("x", Bool::new_const("x")));
    assert!(e.extract_core().unwrap_err().contains("duplicate"));
}

#[test]
fn exhausted_budget_and_an_unsupported_backend_cannot_be_successes() {
    let mut e = contradiction(UnsatCoreConfig {
        timeout_ms: Some(0),
        ..Default::default()
    });
    let audit = e
        .audit_core(
            &["rule".into(), "negated_goal".into()],
            Some("negated_goal"),
        )
        .unwrap();
    assert_eq!(audit.sufficiency, CoreCheck::Timeout);
    assert_eq!(audit.hypotheses, Some(CoreCheck::Timeout));
    assert_eq!(audit.irreducibility, Irreducibility::Unknown);
    assert!(e.extract_core().unwrap_err().contains("Timeout"));
    let mut e = contradiction(UnsatCoreConfig {
        proof_based: true,
        ..Default::default()
    });
    assert!(e.extract_core().unwrap_err().contains("unsupported"));
}

#[test]
fn foreign_context_is_rejected_before_tracking_or_raw_audit() {
    use z3::{Context, Translate};

    // SAFETY: Own a fresh reference-counted context on this thread. Transfer
    // ownership exactly once. Only the translated formula belongs to it and
    // the extractor must reject it before invoking the active solver.
    let foreign = unsafe {
        let cfg = z3_sys::Z3_mk_config().expect("test config");
        let raw = z3_sys::Z3_mk_context_rc(cfg);
        z3_sys::Z3_del_config(cfg);
        Context::from_raw(raw.expect("test context"))
    };
    let mut e = contradiction(Default::default());
    e.track(named("foreign", Bool::from_bool(true).translate(&foreign)));
    assert!(e.extract_core().unwrap_err().contains("another Z3 context"));
    // A premise outside the proposed core still participates in the hypotheses.
    assert!(
        e.audit_core(
            &["rule".into(), "negated_goal".into()],
            Some("negated_goal")
        )
        .unwrap_err()
        .contains("another Z3 context")
    );
}

#[test]
fn interrupted_checks_are_distinct_from_timeout_and_other_unknowns() {
    use verum_smt::proof_search::SolverStop;
    for reason in ["canceled", "cancelled", "interrupted"] {
        assert_eq!(
            CoreCheck::from(SolverStop::from_z3(Some(reason))),
            CoreCheck::Interrupted
        );
    }
    assert_eq!(
        CoreCheck::from(SolverStop::from_z3(Some("timeout"))),
        CoreCheck::Timeout
    );
    assert_eq!(
        CoreCheck::from(SolverStop::from_z3(Some("incomplete"))),
        CoreCheck::Unknown("incomplete".into())
    );
}
