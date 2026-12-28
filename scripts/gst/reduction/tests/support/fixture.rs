//! Shared case bytes and externally pinned worker paths.
use serde_json::json;
use std::{env, path::PathBuf};
use verum_common::{List, Text};
use verum_gst_reduction::{Pair, Pin};
use verum_proof::{
    admission::{Judgment, ReplayOutcome, Report},
    process,
};

pub(super) fn wide_inputs() -> [List<u8>; 3] {
    // GST f149e5ee, tests/test_partial_event.py, applied to the last case
    // in examples/partial-event/fixture.json. Preserve the reversed input.
    let mut names: List<_> = (0..256).map(|i| format!("owner-{i}")).collect();
    let candidates: List<_> = names
        .iter()
        .map(|name| json!({"id":name,"output":["v"]}))
        .collect();
    names.as_mut_slice().reverse();
    let raw = |names: &List<_>| {
        serde_json::to_vec(&json!({
            "id":"coordinate", "history":"h", "source":"s", "field":"entry.name",
            "projection":[0],"candidates":candidates,"observation":["v"],
            "retained":names,"decision":null
        }))
        .unwrap()
    };
    let bytes = raw(&names);
    names.retain(|id| id != "owner-117");
    let missing = raw(&names);
    names.push("unknown".into());
    [bytes.into(), missing.into(), raw(&names).into()]
}

pub(super) fn config() -> (PathBuf, PathBuf, Pin) {
    let path = |key| PathBuf::from(env::var_os(key).expect(key));
    let hash = |key| Text::from(env::var(key).expect(key));
    (
        path("VERUM_SOURCE_REPLAY"),
        path("VERUM_NATIVE_WORKER"),
        Pin {
            source_sha256: hash("VERUM_SOURCE_SHA256"),
            native_sha256: hash("VERUM_NATIVE_SHA256"),
        },
    )
}

pub(super) fn pair() -> Pair {
    let (source, native, pin) = config();
    Pair::open(&source, &native, pin).expect("independently pinned verifier pair")
}

pub(super) fn reject_native(judgment: &Judgment, code: &str) -> Report {
    let bytes = serde_json::to_vec(judgment).unwrap();
    let report = process::replay(&config().1, &bytes);
    assert_eq!(report.outcome, ReplayOutcome::Rejected, "{report:?}");
    assert_eq!(report.diagnostic.as_ref().unwrap().code, code);
    assert!(report.worker.as_ref().unwrap().installed.is_some());
    report
}
