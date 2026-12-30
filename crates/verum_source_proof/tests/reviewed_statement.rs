//! Review the problem independently, then submit untrusted source proofs.
#![cfg(unix)]

use std::path::Path;
use verum_common::List;
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{
    PROFILE, SourceRequest, TelescopeEntry, UniverseBinding, elaborator_identity, finite, sha256,
    supervised::{ClosedGoal, StatementGoal, replay_closed, replay_statement},
};

const CLI: &str = env!("CARGO_BIN_EXE_verum-source-replay");
const FIRST: &str = "theorem t(a:Type,x:a,y:a):a proof=x;";
const SECOND: &str = "theorem t(a:Type,x:a,y:a):a proof=y;";

fn request(profile: &str, source: &str) -> List<u8> {
    serde_json::to_vec(&SourceRequest {
        profile: profile.into(),
        source: source.into(),
        declaration: "t".into(),
    })
    .unwrap()
    .into()
}

// Host-authored telescope and closed type, independent of either proof.
// No source elaboration or report extraction is involved in the pin.
fn reviewed() -> StatementGoal {
    let entry = |id, name: &str, role: &str, domain| TelescopeEntry {
        id,
        name: Some(name.into()),
        role: role.into(),
        domain,
    };
    let telescope = [
        entry(0, "a", "type", Term::universe(0)),
        entry(1, "x", "value", Term::var(0)),
        entry(2, "y", "value", Term::var(1)),
    ];
    let universes: [UniverseBinding; 0] = [];
    let context = (telescope, universes, Some(Term::var(2)));
    let statement = Term::pi(
        Term::universe(0),
        Term::pi(Term::var(0), Term::pi(Term::var(1), Term::var(2))),
    );
    StatementGoal {
        schema: "verum-statement-goal/1".into(),
        declaration: "t".into(),
        profile: PROFILE.into(),
        native_profile: admission::PROFILE.into(),
        checker: admission::checker_identity().into(),
        elaborator: elaborator_identity().into(),
        context_sha256: sha256(&serde_json::to_vec(&context).unwrap()).into(),
        statement_sha256: sha256(&serde_json::to_vec(&statement).unwrap()).into(),
    }
}

#[test]
fn alternate_proof_preserves_the_reviewed_statement_but_not_source_identity() {
    let worker = Path::new(CLI);
    let goal = reviewed();
    let mut receipts = [FIRST, SECOND].map(|source| {
        let bytes = request(PROFILE, source);
        let receipt = replay_statement(worker, &bytes, &goal);
        assert_eq!(
            receipt.outcome(),
            ReplayOutcome::Accepted,
            "{:?}",
            receipt.diagnostic()
        );
        let native = receipt.native().unwrap();
        assert!(native.accepted && native.worker.unwrap().installed.is_some());
        let wire = serde_json::to_value(&receipt).unwrap();
        assert_eq!(wire["schema"], "verum-statement-replay/1");
        assert_eq!(
            wire["statement_goal_sha256"],
            sha256(&serde_json::to_vec(&goal).unwrap())
        );
        assert_eq!(wire["source"]["request_sha256"], sha256(&bytes));
        assert_eq!(wire["goal"]["source"]["sha256"], sha256(source.as_bytes()));
        assert_eq!(wire["goal"]["context_sha256"], goal.context_sha256.as_str());
        assert_eq!(
            wire["goal"]["statement_sha256"],
            goal.statement_sha256.as_str()
        );
        wire
    });
    assert_ne!(
        receipts[0]["judgment_sha256"],
        receipts[1]["judgment_sha256"]
    );
    let exact: ClosedGoal = serde_json::from_value(receipts[0]["goal"].take()).unwrap();
    let result = replay_closed(worker, &request(PROFILE, SECOND), &exact);
    assert_eq!(result.diagnostic().unwrap().code, "closed_goal_mismatch");
    assert!(result.native().is_none());
    let wire = serde_json::to_value(&result).unwrap();
    assert_eq!(wire["schema"], "verum-closed-replay/1");
    assert!(wire.get("statement_goal_sha256").is_none());
}

#[test]
fn coherent_substitution_is_not_a_proof_of_the_reviewed_goal() {
    let goal = reviewed();
    for (source, reason) in [
        // Same closed Pi and proof, different role assignment by name.
        ("theorem t(a:Type,x:a,z:a):a proof=x;", "context_mismatch"),
        // Same inputs, a different valid conclusion with its own valid proof.
        (
            "theorem t(a:Type,x:a,y:a):x==x proof by reflexivity;",
            "statement_mismatch",
        ),
        // Different inputs, type and proof under the same declaration name.
        (
            "theorem t(a:Type,b:Type,x:b):b proof=x;",
            "statement_mismatch",
        ),
    ] {
        let result = replay_statement(Path::new(CLI), &request(PROFILE, source), &goal);
        assert_eq!(result.outcome(), ReplayOutcome::Inconclusive);
        assert_eq!(result.diagnostic().unwrap().code, reason);
        let wire = serde_json::to_value(&result).unwrap();
        assert_eq!(
            wire["statement_goal_sha256"],
            sha256(&serde_json::to_vec(&goal).unwrap())
        );
        assert!(wire["goal"].is_null());
        let report = result.source().unwrap();
        assert!(report.native.as_ref().unwrap().accepted);
        let judgment = report.judgment.as_ref().unwrap();
        assert_eq!(judgment.statement, judgment.certificate.claimed_type);
        assert_eq!(
            sha256(&serde_json::to_vec(&judgment.statement).unwrap())
                == goal.statement_sha256.as_str(),
            reason == "context_mismatch"
        );
        assert!(result.native().is_none());
    }
}

#[test]
fn identities_context_and_statement_are_separate_obligations() {
    let bytes = request(PROFILE, FIRST);
    for (key, reason) in [
        ("elaborator", "identity_mismatch"),
        ("checker", "identity_mismatch"),
        ("declaration", "closed_goal_mismatch"),
        ("statement_sha256", "statement_mismatch"),
        ("context_sha256", "context_mismatch"),
    ] {
        let mut pin = serde_json::to_value(reviewed()).unwrap();
        pin[key] = sha256(b"changed").into();
        let goal = serde_json::from_value(pin).unwrap();
        let result = replay_statement(Path::new(CLI), &bytes, &goal);
        assert_eq!(result.outcome(), ReplayOutcome::Inconclusive);
        assert_eq!(result.diagnostic().unwrap().code, reason);
        assert!(result.native().is_none());
    }
}

#[test]
fn no_authority_for_unreviewed_profiles_imports_or_invalid_proofs() {
    let worker = Path::new(CLI);
    let goal = reviewed();
    for key in ["schema", "profile", "native_profile"] {
        let mut pin = serde_json::to_value(&goal).unwrap();
        pin[key] = "future/9".into();
        let result = replay_statement(
            worker,
            &request(PROFILE, FIRST),
            &serde_json::from_value(pin).unwrap(),
        );
        assert_eq!(result.outcome(), ReplayOutcome::Unsupported);
        assert!(result.source().is_none() && result.native().is_none());
    }
    let contract = request(
        finite::PROFILE,
        "fn t(x:Bool)->Bool requires x ensures result { x }",
    );
    let result = replay_statement(worker, &contract, &goal);
    assert_eq!(result.outcome(), ReplayOutcome::Unsupported);
    assert!(result.source().is_none() && result.native().is_none());
    let imported = request(PROFILE, &format!("mount external.laws;\n{FIRST}"));
    let result = replay_statement(worker, &imported, &goal);
    assert_eq!(result.outcome(), ReplayOutcome::Unsupported);
    assert_eq!(result.diagnostic().unwrap().code, "unsupported_environment");
    assert!(result.native().is_none());
    let invalid = request(PROFILE, "theorem t(a:Type,x:a,y:a):a proof=a;");
    let result = replay_statement(worker, &invalid, &goal);
    assert_eq!(result.outcome(), ReplayOutcome::Inconclusive);
    assert_eq!(result.source_diagnostic().unwrap().code, "ill_typed_source");
    assert!(result.native().is_none());
}
