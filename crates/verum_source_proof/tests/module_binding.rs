//! A reviewed goal can be shared across equivalent source orderings.
//! The opaque live result belongs to exactly one submission.
#![cfg(unix)]

use serde_json::{Value, json};
use std::path::Path;
use verum_common::List;
use verum_proof::admission::{MAX_BYTES, ReplayOutcome};
use verum_source_proof::{
    PROFILE,
    modules::{self, ModuleGoal, ModuleReceipt},
    sha256,
};

const WORKER: &str = env!("CARGO_BIN_EXE_verum-source-replay");
const LEFT: &str = "mount demo.left.pass as keep;";
const RIGHT: &str = "mount demo.right.turn as flip;";

fn bundle(reverse: bool, argument: &str) -> List<u8> {
    let (a, b) = if reverse {
        (RIGHT, LEFT)
    } else {
        (LEFT, RIGHT)
    };
    let root = format!(
        "{a}\n// λ\n{b}\npublic theorem choose(T:Type,x:T,y:T):T proof=keep(T,flip(T,{argument}),x);"
    );
    let mut files = [
        json!({"name":"demo.left","source":"public theorem pass(T:Type,x:T,y:T):T proof=x;"}),
        json!({"name":"demo.right","source":"public theorem turn(T:Type,x:T,y:T):T proof=y;"}),
        json!({"name":"demo.root","source":root}),
    ];
    if reverse {
        files.reverse();
    }
    serde_json::to_vec(&json!({
        "schema":modules::REQUEST_SCHEMA,"profile":PROFILE,"root":"demo.root","modules":files
    }))
    .unwrap()
    .into()
}

fn pin(bytes: &[u8]) -> ModuleGoal {
    let review = modules::review(Path::new(WORKER), bytes).unwrap();
    let pin = modules::decode_goal(&serde_json::to_vec_pretty(&review.goal).unwrap()).unwrap();
    assert_eq!(review.goal, pin);
    pin
}

fn run(bytes: &[u8], goal: &ModuleGoal) -> ModuleReceipt {
    modules::replay(Path::new(WORKER), Path::new(WORKER), bytes, goal)
}

#[test]
fn live_acceptance_is_bound_to_one_wire_request_and_one_exact_pin() {
    let input = bundle(false, "x,y");
    let reversed = bundle(true, "x,y");
    let goal = pin(&input);
    let first = run(&input, &goal);
    let second = run(&reversed, &goal);
    assert!(first.accepted_for(&input, &goal));
    assert!(second.accepted_for(&reversed, &goal));
    assert!(!first.accepted_for(&reversed, &goal));
    assert!(!second.accepted_for(&input, &goal));
    assert!(!first.accepted_for(&[input.as_slice(), b"\n"].concat(), &goal));
    for field in [
        "/checker",
        "/elaborator",
        "/nodes/0/statement_sha256",
        "/nodes/1/judgment_sha256",
        "/nodes/2/span/sha256",
        "/nodes/2/canonical_sha256",
        "/nodes/2/statement_sha256",
    ] {
        let mut changed = json!(goal);
        *changed.pointer_mut(field).unwrap() = json!(sha256(b"other"));
        let other = modules::decode_goal(&serde_json::to_vec(&changed).unwrap()).unwrap();
        assert!(!first.accepted_for(&input, &other), "{field}");
    }

    // Both arguments have type T. The second proof is valid for the same
    // statement, but is a different judgment and must be separately pinned.
    let changed = bundle(false, "y,x");
    let other = pin(&changed);
    assert_eq!(
        goal.nodes[2].statement_sha256,
        other.nodes[2].statement_sha256
    );
    assert_ne!(
        goal.nodes[2].judgment_sha256,
        other.nodes[2].judgment_sha256
    );
    let mismatch = run(&changed, &goal);
    assert_eq!(mismatch.diagnostic().unwrap().code, "module_goal_mismatch");
    assert!(mismatch.native().is_empty());
    assert!(!mismatch.accepted_for(&changed, &goal));
    assert!(!mismatch.accepted_for(&changed, &other));
    assert!(!first.accepted_for(&input, &other));

    let interrupted = modules::replay(
        Path::new(WORKER),
        Path::new("/no/verum-proof"),
        &input,
        &goal,
    );
    assert_eq!(interrupted.review().unwrap().goal, goal);
    assert_eq!(interrupted.outcome(), ReplayOutcome::Inconclusive);
    assert!(!interrupted.accepted_for(&input, &goal));
}

fn invalid(value: &Value) {
    let error = modules::decode_goal(&serde_json::to_vec(value).unwrap()).unwrap_err();
    assert_eq!(error.diagnostic.code, "invalid_module_goal", "{value}");
    assert_eq!(error.outcome, ReplayOutcome::Inconclusive);
}

#[test]
fn pin_requires_named_records_at_every_depth_and_strict_versions() {
    let goal = json!(pin(&bundle(false, "x,y")));
    for (path, fields) in [
        (
            "",
            &[
                "schema",
                "profile",
                "root",
                "elaborator",
                "native_profile",
                "checker",
                "nodes",
            ][..],
        ),
        (
            "/nodes/2",
            &[
                "name",
                "declaration",
                "span",
                "canonical_sha256",
                "imports",
                "statement_sha256",
                "judgment_sha256",
            ][..],
        ),
        ("/nodes/2/span", &["start", "end", "sha256"][..]),
        (
            "/nodes/2/imports/0",
            &["alias", "module", "declaration"][..],
        ),
    ] {
        let mut changed = goal.clone();
        let object = changed.pointer_mut(path).unwrap();
        *object = Value::Array(fields.iter().map(|&key| object[key].clone()).collect());
        invalid(&changed);
        let mut changed = goal.clone();
        changed.pointer_mut(path).unwrap()["accepted"] = json!(true);
        invalid(&changed);
    }
    let duplicate = goal
        .to_string()
        .replacen(r#""start":"#, r#""start":0,"start":"#, 1);
    assert_eq!(
        modules::decode_goal(duplicate.as_bytes())
            .unwrap_err()
            .diagnostic
            .code,
        "invalid_module_goal"
    );
    for field in ["schema", "profile", "native_profile"] {
        let mut changed = goal.clone();
        changed[field] = json!("unknown/2");
        let error = modules::decode_goal(&serde_json::to_vec(&changed).unwrap()).unwrap_err();
        assert_eq!(error.outcome, ReplayOutcome::Unsupported);
        assert_eq!(error.diagnostic.code, "unsupported_module_profile");
    }
    let error = modules::decode_goal(&vec![b' '; MAX_BYTES + 1]).unwrap_err();
    assert_eq!(error.outcome, ReplayOutcome::ResourceExhausted);
    assert_eq!(error.diagnostic.code, "byte_limit");
}

#[test]
fn pin_requires_a_bounded_canonical_closure() {
    let goal = json!(pin(&bundle(false, "x,y")));
    for (field, replacement) in [
        ("/root", json!("demo.left")),
        ("/checker", json!("A".repeat(64))),
        ("/elaborator", json!("0".repeat(63))),
        ("/nodes", json!([])),
        ("/nodes/0/span/end", json!(0)),
        ("/nodes/0/span/end", json!(65537)),
        ("/nodes/0/span/sha256", json!("")),
        ("/nodes/1/name", json!("demo.left")),
        ("/nodes/2/imports/0/alias", json!("keep")),
        ("/nodes/2/imports/0/alias", json!("choose")),
        ("/nodes/2/imports/0/module", json!("demo.root")),
        ("/nodes/2/imports/0/declaration", json!("pass")),
        ("/nodes/2/imports", json!([goal["nodes"][2]["imports"][0]])),
    ] {
        let mut changed = goal.clone();
        *changed.pointer_mut(field).unwrap() = replacement;
        invalid(&changed);
    }
    for field in ["/nodes", "/nodes/2/imports"] {
        let mut changed = goal.clone();
        changed
            .pointer_mut(field)
            .unwrap()
            .as_array_mut()
            .unwrap()
            .swap(0, 1);
        invalid(&changed);
    }
}
