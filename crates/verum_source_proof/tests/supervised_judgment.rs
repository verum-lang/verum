//! Require two real constrained process exits to admit the exact reviewed goal.
#![cfg(unix)]

use serde_json::{Value, json};
use std::path::Path;
use verum_common::List;
use verum_proof::admission::{MAX_BYTES, ReplayOutcome};
use verum_source_proof::{
    PROFILE, SourceRequest, finite, replay, sha256,
    supervised::{ClosedGoal, replay_closed},
};

const CLI: &str = env!("CARGO_BIN_EXE_verum-source-replay");
const ID: &str = "// other source\ntheorem t(a:Type,x:a):a proof=x;";
const CONTRACT: &str =
    "fn f(x:Bool)->Bool { x } fn t(x:Bool)->Bool requires x ensures result { f(x) }";

fn request(profile: &str, source: &str) -> List<u8> {
    serde_json::to_vec(&SourceRequest {
        profile: profile.into(),
        source: source.into(),
        declaration: "t".into(),
    })
    .unwrap()
    .into()
}

fn pin(bytes: &[u8]) -> ClosedGoal {
    let request = serde_json::from_slice(bytes).unwrap();
    ClosedGoal::candidate(&request, &serde_json::to_vec(&replay(bytes)).unwrap()).unwrap()
}

#[test]
fn two_supervised_workers_bind_the_exact_closed_judgment() {
    for (profile, source) in [(PROFILE, ID), (finite::PROFILE, CONTRACT)] {
        let bytes = request(profile, source);
        let goal = pin(&bytes);
        let result = replay_closed(Path::new(CLI), &bytes, &goal);
        assert_eq!(
            result.outcome(),
            ReplayOutcome::Accepted,
            "{:?}",
            result.diagnostic()
        );
        let report = result.source().unwrap();
        let embedded = report.native.as_ref().unwrap();
        assert!(embedded.worker.is_none());
        let independent = result.native().unwrap();
        assert_eq!(independent.checker, embedded.checker);
        assert!(independent.accepted && independent.is_consistent());
        assert!(independent.worker.unwrap().installed.is_some());
        // A genuine native supervision receipt belongs to a different role.
        // It cannot replace the embedded report in a direct candidate.
        let mut substituted = replay(&bytes);
        substituted.native = Some(independent.clone());
        let error = ClosedGoal::candidate(
            &serde_json::from_slice(&bytes).unwrap(),
            &serde_json::to_vec(&substituted).unwrap(),
        )
        .unwrap_err();
        assert_eq!(error.code, "worker_protocol");
        let wire = serde_json::to_value(&result).unwrap();
        assert_eq!(wire["schema"], "verum-closed-replay/1");
        assert_eq!(wire["source"]["request_sha256"], sha256(&bytes));
        assert!(wire["source"]["worker"]["installed"].is_object());
        assert_eq!(wire["goal"], json!(goal));
        let judgment = report.judgment.as_ref().unwrap();
        assert_eq!(
            wire["judgment_sha256"],
            sha256(&serde_json::to_vec(judgment).unwrap())
        );
        assert_eq!(
            wire["goal"]["statement_sha256"],
            sha256(&serde_json::to_vec(&judgment.statement).unwrap())
        );
        if profile == finite::PROFILE {
            assert_eq!(
                report.implementation.as_ref().unwrap().dependencies.len(),
                2
            );
            assert!(goal.implementation_sha256.is_some());
        }
    }
}

#[test]
fn different_goal_scope_identity_span_or_dependencies_never_launch_native() {
    let worker = Path::new(CLI);
    let bytes = request(PROFILE, ID);
    let goal = pin(&bytes);
    for key in [
        "context_sha256",
        "statement_sha256",
        "elaborator",
        "checker",
    ] {
        let mut expected = json!(goal);
        expected[key] = json!(sha256(b"changed"));
        let changed = serde_json::from_value(expected).unwrap();
        let result = replay_closed(worker, &bytes, &changed);
        assert_eq!(result.outcome(), ReplayOutcome::Inconclusive);
        assert_eq!(result.diagnostic().unwrap().code, "closed_goal_mismatch");
        assert!(result.native().is_none());
    }
    let mut expanded = goal.clone();
    let span = expanded.source.span.as_mut().unwrap();
    assert!(span.start > 0);
    span.start = 0;
    span.sha256 = sha256(&ID.as_bytes()[..span.end as usize]);
    let result = replay_closed(worker, &bytes, &expanded);
    assert_eq!(result.diagnostic().unwrap().code, "closed_goal_mismatch");
    assert!(result.native().is_none());

    let bytes = request(finite::PROFILE, CONTRACT);
    // Removing a helper without its own contract leaves the retained report
    // internally consistent. Fresh elaboration must still recover that helper.
    let mut stored = replay(&bytes);
    let dependencies = &mut stored.implementation.as_mut().unwrap().dependencies;
    dependencies.retain(|d| d.declaration != "f");
    assert_eq!(dependencies.len(), 1);
    let missing = ClosedGoal::candidate(
        &serde_json::from_slice(&bytes).unwrap(),
        &serde_json::to_vec(&stored).unwrap(),
    )
    .unwrap();
    let result = replay_closed(worker, &bytes, &missing);
    assert_eq!(result.outcome(), ReplayOutcome::Inconclusive);
    assert_eq!(result.diagnostic().unwrap().code, "closed_goal_mismatch");
    assert!(result.native().is_none());
}

#[test]
fn swapping_a_transitive_helper_cannot_reuse_a_reviewed_goal() {
    let worker = Path::new(CLI);
    let source = "fn c(x:Bool)->Bool { x    }
        fn d(x:Bool)->Bool { true }
        fn b(x:Bool)->Bool { c(x) }
        fn a(x:Bool)->Bool requires x ensures result { b(x) }
        fn alt(x:Bool)->Bool requires x ensures result { d(x) }";
    let encode = |source: &str, declaration: &str| {
        serde_json::to_vec(&SourceRequest {
            profile: finite::PROFILE.into(),
            source: source.into(),
            declaration: declaration.into(),
        })
        .unwrap()
    };
    let bytes = encode(source, "a");
    let goal = pin(&bytes);
    let result = replay_closed(worker, &bytes, &goal);
    assert_eq!(
        result.outcome(),
        ReplayOutcome::Accepted,
        "{:?}",
        result.diagnostic()
    );
    let mut stored = replay(&bytes);
    let dependencies = &mut stored.implementation.as_mut().unwrap().dependencies;
    assert_eq!(dependencies.len(), 3);
    assert!(
        ["a", "b", "c"]
            .iter()
            .all(|name| dependencies.iter().any(|d| d.declaration == *name))
    );

    // d is a real, same-signature helper from the *same file*. Its binding
    // has a valid range and digest. Only the recovered call closure excludes it.
    let alternative = replay(&encode(source, "alt")).implementation.unwrap();
    let d = alternative
        .dependencies
        .into_iter()
        .find(|d| d.declaration == "d")
        .unwrap();
    *dependencies
        .iter_mut()
        .find(|d| d.declaration == "c")
        .unwrap() = d;
    let swapped = ClosedGoal::candidate(
        &serde_json::from_slice(&bytes).unwrap(),
        &serde_json::to_vec(&stored).unwrap(),
    )
    .unwrap();
    assert_ne!(swapped.implementation_sha256, goal.implementation_sha256);
    assert_eq!(
        ClosedGoal {
            implementation_sha256: goal.implementation_sha256.clone(),
            ..swapped.clone()
        },
        goal
    );
    let mismatch = replay_closed(worker, &bytes, &swapped);
    assert_eq!(mismatch.outcome(), ReplayOutcome::Inconclusive);
    assert_eq!(mismatch.diagnostic().unwrap().code, "closed_goal_mismatch");
    assert!(mismatch.native().is_none());

    // Changing only the nested body preserves the selected span and still
    // satisfies the contract. The original approval cannot authorize it.
    let edited = encode(&source.replace("{ x    }", "{ true }"), "a");
    let new_goal = pin(&edited);
    assert_eq!(new_goal.source.span, goal.source.span);
    assert_ne!(new_goal.implementation_sha256, goal.implementation_sha256);
    let mismatch = replay_closed(worker, &edited, &goal);
    assert_eq!(mismatch.outcome(), ReplayOutcome::Inconclusive);
    assert_eq!(mismatch.diagnostic().unwrap().code, "closed_goal_mismatch");
    assert!(mismatch.native().is_none());
}

#[test]
fn unsupported_imports_versions_interruptions_and_refutations_are_distinct() {
    let worker = Path::new(CLI);
    let raw = request(PROFILE, ID);
    let goal = pin(&raw);
    for key in ["schema", "native_profile", "profile"] {
        let mut expected = json!(goal);
        expected[key] = Value::from("future/9");
        let changed = serde_json::from_value(expected).unwrap();
        let result = replay_closed(worker, &raw, &changed);
        assert_eq!(result.outcome(), ReplayOutcome::Unsupported);
        assert!(result.source().is_none() && result.native().is_none());
    }
    let mounted = request(PROFILE, &format!("mount external.laws;\n{ID}"));
    let result = replay_closed(worker, &mounted, &goal);
    assert_eq!(
        result.outcome(),
        ReplayOutcome::Unsupported,
        "{:?}",
        result.diagnostic()
    );
    assert_eq!(result.diagnostic().unwrap().code, "unsupported_environment");
    assert!(result.native().is_none());
    let interrupted = replay_closed(&worker.join("missing"), &raw, &goal);
    assert_eq!(interrupted.outcome(), ReplayOutcome::Inconclusive);
    assert!(interrupted.native().is_none());
    let oversized = replay_closed(worker, &vec![b' '; MAX_BYTES + 1], &goal);
    assert_eq!(oversized.outcome(), ReplayOutcome::ResourceExhausted);
    assert_eq!(oversized.diagnostic().unwrap().code, "byte_limit");
    assert!(oversized.native().is_none());
    for (profile, source, mutated, code) in [
        (
            PROFILE,
            ID,
            ID.replace("proof=x", "proof=a"),
            "ill_typed_source",
        ),
        (
            finite::PROFILE,
            CONTRACT,
            CONTRACT.replace("{ x }", "{ false }"),
            "type_mismatch",
        ),
    ] {
        let result = replay_closed(
            worker,
            &request(profile, &mutated),
            &pin(&request(profile, source)),
        );
        assert_eq!(result.outcome(), ReplayOutcome::Inconclusive);
        assert_eq!(result.diagnostic().unwrap().code, "closed_goal_mismatch");
        assert_eq!(result.source().unwrap().status, "rejected");
        assert_eq!(result.source_diagnostic().unwrap().code, code);
        assert!(result.native().is_none());
    }
}

#[test]
fn a_failed_sibling_proof_never_refutes_the_reviewed_declaration() {
    let worker = Path::new(CLI);
    let source = "theorem t(a:Type,x:a):a proof=x; theorem u(a:Type,x:a):a proof=a;";
    let original = request(PROFILE, source);
    let goal = pin(&original);
    let mut sibling: SourceRequest = serde_json::from_slice(&original).unwrap();
    sibling.declaration = "u".into();
    let failed = serde_json::to_vec(&sibling).unwrap();
    let refusal = replay(&failed);
    assert_eq!(refusal.status, "rejected");
    assert_eq!(refusal.source.sha256, goal.source.sha256);
    let mut changed_identity = goal.clone();
    changed_identity.source = refusal.source.clone();
    changed_identity.checker = sha256(b"other checker").into();
    let mut changed_profile = goal.clone();
    changed_profile.source = refusal.source;
    changed_profile.profile = finite::PROFILE.into();
    for expected in [goal, changed_identity, changed_profile] {
        let result = replay_closed(worker, &failed, &expected);
        assert_eq!(result.outcome(), ReplayOutcome::Inconclusive);
        assert_eq!(result.diagnostic().unwrap().code, "closed_goal_mismatch");
        assert_eq!(result.source_diagnostic().unwrap().code, "ill_typed_source");
        let wire = serde_json::to_value(&result).unwrap();
        assert_eq!(wire["source"]["outcome"], "rejected");
        assert_eq!(wire["source"]["report"]["source"]["declaration"], "u");
        assert!(wire["native"].is_null() && wire["judgment_sha256"].is_null());
    }
}
