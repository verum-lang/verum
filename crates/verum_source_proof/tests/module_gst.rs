//! T6156/T6157. Use the raw, separately reviewed GST working-tree examples.
//! Set VERUM_GST_ROOT and VERUM_NATIVE_WORKER and run with --ignored.
//! This law concerns epoch equality and rule closure, not scheduler liveness.
#![cfg(unix)]

use serde_json::json;
use std::{
    env,
    fs::File,
    io::Read,
    path::{Path, PathBuf},
};
use verum_common::{List, Text};
use verum_proof::admission::ReplayOutcome;
use verum_source_proof::{PROFILE, modules, sha256};

const FENCE: &str = "3e0586181c1044421312792b58c9d7bde9c76e1ff27d3c638ddb3faf5d93edae";
const JUDGMENT: &str = "9c192c4490ea40cd2459b713b6adabd4960ca5cd6559dc734a2ec3dfe59ec507";

// Every active root has the current epoch. If a stale goal is derivable,
// the rules cannot all preserve current epochs. Instantiate the valuation
// with epoch equality and supply its refutation through the other import.
const LAW: &str = r#"public theorem stale_derivation(
    E: Type, current: E, before: fn(E,E) -> Type,
    strict: fn<i: meta E, z: meta Type>(before(i,i)) -> z,
    A: Type, R: Type, roots: fn(A) -> Type, need: fn(R,A) -> Type,
    target: fn(R) -> A, goal: A, stamp: fn(A) -> E,
    older: before(stamp(goal),current),
    route: fn<P: meta fn(A) -> Type>(
        fn<a: meta A>(roots(a)) -> P(a),
        fn<r: meta R>(fn<a: meta A>(need(r,a)) -> P(a)) -> P(target(r))) -> P(goal),
    active: fn<a: meta A>(roots(a)) -> Path<E>(stamp(a),current)
): forall (sound: fn<r: meta R>(
    fn<a: meta A>(need(r,a)) -> Path<E>(stamp(a),current)) ->
        Path<E>(stamp(target(r)),current)).
    forall (out: Type). out
proof by intro(sound,out); exact(judgment_conflict(
    A,R,roots,need,target,goal,|a:A| stamp(a) == current,route,active,
    |z:Type| |h:Path<E>(stamp(goal),current)|
        excludes_prior(E,stamp(goal),current,before,older,strict,z,h),
    sound,out));"#;

fn read(root: &Path, relative: &str, expected: &str) -> Text {
    let mut raw = List::<u8>::new();
    let mut file = File::open(root.join(relative)).unwrap().take(65_537);
    std::io::copy(&mut file, &mut raw).unwrap();
    assert_eq!(sha256(&raw), expected, "{relative}");
    std::str::from_utf8(&raw).unwrap().into()
}

fn bundle(fence: &str, judgment: &str, law: &str, reverse: bool) -> List<u8> {
    let mut mounts = [
        "mount gst.assignment.excludes_prior;",
        "mount gst.judgment.judgment_conflict;",
    ];
    if reverse {
        mounts.reverse();
    }
    let root = format!("{}\n{law}", mounts.join("\n"));
    let mut files = [
        json!({"name":"gst.assignment", "source":fence}),
        json!({"name":"gst.judgment", "source":judgment}),
        json!({"name":"gst.check", "source":root}),
    ];
    if reverse {
        files.reverse();
    }
    serde_json::to_vec(&json!({
        "schema":modules::REQUEST_SCHEMA, "profile":PROFILE, "root":"gst.check", "modules":files,
    }))
    .unwrap()
    .into()
}

#[test]
#[ignore = "requires the reviewed GST example files and a matching independent verum-proof"]
fn derivation_of_a_stale_goal_refutes_joint_epoch_preservation() {
    let root = PathBuf::from(env::var_os("VERUM_GST_ROOT").expect("GST checkout"));
    let native = PathBuf::from(env::var_os("VERUM_NATIVE_WORKER").expect("verum-proof executable"));
    let worker = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let fence = read(&root, "examples/assignment/Fence.vr", FENCE);
    let judgment = read(&root, "examples/judgment/Judgment.vr", JUDGMENT);
    let bytes = bundle(&fence, &judgment, LAW, false);
    let reordered = bundle(&fence, &judgment, LAW, true);
    assert_ne!(bytes, reordered);

    // The two imported signatures are independently reconstructed in
    // scripts/gst/check_external.py. The root signature specializes holds
    // to Path<E>(stamp(a),current) in both the premise and the head.
    let goal = modules::review(worker, &bytes).unwrap().goal;
    assert_eq!(goal.nodes.len(), 3);
    for (node, (name, digest)) in goal.nodes.iter().zip([
        (
            "excludes_prior",
            "c53cb3fa5d9b1eeed8ee38266f0a9fde7b66a78dbeaede33bb2d57a3eaff77fa",
        ),
        (
            "judgment_conflict",
            "29e81fde986089d715bf8dea4877a62d0e949cfa4caf684cf166a33bf6d8a022",
        ),
        (
            "stale_derivation",
            "efa696630f01bcf06e699f466b6a2b59c155dacb31890aeb9490f5e973bf6a7c",
        ),
    ]) {
        assert_eq!(node.declaration.as_str(), name);
        assert_eq!(node.statement_sha256.as_str(), digest, "{name}");
    }
    assert_eq!(goal.nodes[2].imports.len(), 2);
    for input in [&bytes, &reordered] {
        let receipt = modules::replay(worker, &native, input, &goal);
        assert_eq!(
            receipt.outcome(),
            ReplayOutcome::Accepted,
            "{:?}",
            receipt.diagnostic()
        );
        assert_eq!(receipt.native().len(), 3);
        assert!(
            receipt
                .native()
                .iter()
                .all(|r| r.worker.is_some_and(|w| w.installed.is_some()))
        );
    }

    // Reverse the epoch comparison at the use site, keeping the strict
    // premise and both imported files intact. Fail even under fresh review.
    let reversed = LAW.replace(
        "E,stamp(goal),current,before",
        "E,current,stamp(goal),before",
    );
    let invalid = bundle(&fence, &judgment, &reversed, false);
    let failure = modules::review(worker, &invalid).unwrap_err();
    assert_eq!(failure.outcome, ReplayOutcome::Rejected);
    assert_eq!(failure.diagnostic.code, "ill_typed_source");
    assert_eq!(failure.module.unwrap().as_str(), "gst.check");

    // A different source with the same proof and type also needs new review.
    let changed = bundle(&format!("{fence}\n"), &judgment, LAW, false);
    let receipt = modules::replay(worker, &native, &changed, &goal);
    assert_eq!(receipt.outcome(), ReplayOutcome::Inconclusive);
    assert_eq!(receipt.diagnostic().unwrap().code, "module_goal_mismatch");
    assert!(receipt.native().is_empty());
}
