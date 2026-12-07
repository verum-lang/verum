//! Pin: `TacticConfig.allow_admits` gates the `admit` and `sorry` tactics
//! and defaults to `false` (fail-closed, ARH-005).
//!
//! Under the default configuration, any verification run rejects `admit` and
//! `sorry` before mutating proof state: an admitted goal is a hole, not a
//! proof. Development workflows that need partial proofs must opt in
//! explicitly via `cfg.allow_admits = true`.

use verum_ast::decl::TacticExpr;
use verum_verification::tactic_evaluation::{TacticConfig, TacticError, TacticEvaluator};

#[test]
fn default_config_disallows_admits_fail_closed() {
    let cfg = TacticConfig::default();
    assert!(
        !cfg.allow_admits,
        "TacticConfig::default() must be fail-closed (allow_admits = false)"
    );
}

#[test]
fn admit_is_rejected_under_default_config() {
    let mut evaluator = TacticEvaluator::new();
    let result = evaluator.apply_tactic(&TacticExpr::Admit);
    match result {
        Err(TacticError::Failed(msg)) => {
            assert!(
                msg.as_str().contains("allow_admits"),
                "diagnostic should name the flag, got: {}",
                msg
            );
        }
        other => panic!(
            "expected admit to fail under default allow_admits=false, got: {:?}",
            other
        ),
    }
}

#[test]
fn sorry_is_rejected_under_default_config() {
    let mut evaluator = TacticEvaluator::new();
    let result = evaluator.apply_tactic(&TacticExpr::Sorry);
    match result {
        Err(TacticError::Failed(msg)) => {
            assert!(
                msg.as_str().contains("allow_admits"),
                "diagnostic should name the flag, got: {}",
                msg
            );
        }
        other => panic!(
            "expected sorry to fail under default allow_admits=false, got: {:?}",
            other
        ),
    }
}

#[test]
fn admit_succeeds_past_gate_when_explicitly_opted_in() {
    // Explicit opt-in: allow_admits = true permits admit past the gate.
    // The tactic may still fail for unrelated reasons (e.g. no current goal),
    // but must not fail due to the allow_admits gate.
    let mut evaluator = TacticEvaluator::new();
    let mut cfg = TacticConfig::default();
    cfg.allow_admits = true;
    evaluator.set_config(cfg);

    let result = evaluator.apply_tactic(&TacticExpr::Admit);
    if let Err(TacticError::Failed(msg)) = &result {
        assert!(
            !msg.as_str().contains("allow_admits"),
            "gate fired despite explicit allow_admits=true: {}",
            msg
        );
    }
}

#[test]
fn sorry_succeeds_past_gate_when_explicitly_opted_in() {
    // Explicit opt-in: allow_admits = true permits sorry past the gate.
    let mut evaluator = TacticEvaluator::new();
    let mut cfg = TacticConfig::default();
    cfg.allow_admits = true;
    evaluator.set_config(cfg);

    let result = evaluator.apply_tactic(&TacticExpr::Sorry);
    if let Err(TacticError::Failed(msg)) = &result {
        assert!(
            !msg.as_str().contains("allow_admits"),
            "gate fired despite explicit allow_admits=true: {}",
            msg
        );
    }
}

#[test]
fn config_setter_round_trips() {
    let mut evaluator = TacticEvaluator::new();
    assert!(!evaluator.config().allow_admits);

    let mut cfg = TacticConfig::default();
    cfg.allow_admits = true;
    evaluator.set_config(cfg);
    assert!(evaluator.config().allow_admits);
}
