//! Exercise the paid-replay JSON boundary in-process, without a child CLI.
//! The loss receipts and ordered digest were computed independently on the
//! GST distinction-channel fixture. They do not depend on a binary identity.
use super::{Profile, Reject, Submission, lifecycle, object, readers, request};
use serde_json::{Value, json, to_vec};

const PIN: &str = "ec5e3f3a4a4065e9248ca6edec16a966e0d1d93bff78ae1812796c34b9c75f31";
const LOSS_DOC: &str = "D E key.\r\nWho key? \u{a0}Pause.😀.\nD.";
const COPY_DOC: &str = "D D key.\r\nWho key? \tPause.\nD.";
const SIGNAL: &str = r#"["d"]"#;

fn context(fact: &str) -> Value {
    json!({"pin":PIN, "probe":"b", "owner":"probe-b", "fact":fact,
           "question":"Who key? ", "question_start":10, "synthesize":true})
}

fn response() -> Value {
    json!({"outcome":"unknown", "decision":null,
           "execution":"not_checked", "payment":"not_checked"})
}

fn loss() -> (Value, Value) {
    let mut a = Profile::Lifecycle.identity();
    a["suffix"] = json!({
        "context":context("D E key."), "rule":"ascii-lower-word-json/1",
        "source_blake3":"6bedc369812255535df368e02eab07b12949878d05bfa5bb01cf7cce0fb7d913",
        "observed_sha256":"f9a31064d3dd8e99f229eefdb45d94eb15bb39c1b3c8ad09e50ee757bd14b290",
        "source_pin_sha256":"273ef966bdb8cf1bafde47c5558550b6d16b5717f1117374257cde9944c4b2ec",
        "raw_utf16":{"start":19,"end":32}, "frame":null,
        "observation_utf16":null, "signal":null
    });
    a["goal"] = json!({
        "trace_blake3":"161b14364e3558f3e848d758e305e7cd9e1683d82f4b198b229a028a0d3414b4"
    });
    let t = json!({
        "row":{"context":context("D E key."), "record":{"kind":"loss"},
               "raw_bytes":{"start":19,"end":35}, "observation_bytes":null, "signal":null},
        "end":"closed",
        "events":[
            {"kind":"publish","pin":PIN,"probe":"b"},
            {"kind":"ack","pin":PIN},
            {"kind":"read","pin":PIN,"probe":"b","reply":null},
            {"kind":"record","pin":PIN,"probe":"b","reply":null}
        ]
    });
    (a, t)
}

fn lifecycle_reply(a: &Value, t: &Value) -> Value {
    let (approved, goal) =
        request::<lifecycle::Goal>(&to_vec(a).unwrap(), &Profile::Lifecycle.identity()).unwrap();
    let mut reply = response();
    lifecycle::replay(
        super::hash(&goal.trace_blake3).unwrap(),
        approved.approval().unwrap(),
        LOSS_DOC,
        object(&to_vec(t).unwrap()).unwrap(),
        &mut reply,
    )
    .unwrap();
    reply
}

#[test]
fn an_explicit_null_is_required_in_both_callbacks() {
    let (a, t) = loss();
    let reply = lifecycle_reply(&a, &t);
    assert_eq!(reply["outcome"], "recorded");
    assert_eq!(reply["record"], "loss");
    assert_eq!(reply["payment"], "not_checked");
    for i in [2, 3] {
        let mut missing = t.clone();
        missing["events"][i]
            .as_object_mut()
            .unwrap()
            .remove("reply");
        assert!(matches!(
            object::<lifecycle::Transcript>(&to_vec(&missing).unwrap()),
            Err(Reject::Malformed)
        ));
    }
}

#[test]
fn the_wire_does_not_sort_callbacks_before_binding_the_trace() {
    let (a, mut t) = loss();
    t["events"].as_array_mut().unwrap().swap(1, 2);
    let reply = lifecycle_reply(&a, &t);
    assert_eq!(reply["outcome"], "unknown");
    assert_eq!(reply["reason"], "trace_mismatch");
    assert!(reply.get("journal").is_none());
}

fn copies() -> (Value, Value) {
    use sha2::{Digest, Sha256};
    use std::io::Write;

    let mut a = Profile::Readers.identity();
    // Repeating D changes the document but leaves the submitted reply intact.
    let observed = "8a36d1c85aec607eb160fd9c6a869f79a92b0d6e3ee30a46838f9b4f5d05ffd4";
    let origin = to_vec(&("gst.paid-source/1", observed, "probe-b", COPY_DOC, 10, true)).unwrap();
    let mut hex = [0u8; 64];
    let mut digits = &mut hex[..];
    for byte in Sha256::digest(origin).iter() {
        write!(digits, "{byte:02x}").unwrap();
    }
    a["suffix"] = json!({
        "context":context("D D key."), "rule":"ascii-lower-word-json/1",
        "source_blake3":blake3::hash(COPY_DOC.as_bytes()).to_hex().as_str(),
        "observed_sha256":observed, "source_pin_sha256":std::str::from_utf8(&hex).unwrap(),
        "raw_utf16":{"start":19,"end":29}, "frame":{"before":"\tPause.\n","after":"."},
        "observation_utf16":{"start":27,"end":28}, "signal":SIGNAL
    });
    a["goal"] = json!({
        "scope":"closed", "tail":"exact", "expected":{"before":"\tPause.\n","after":"."},
        "readers":[{"id":"r","allowed":[SIGNAL]}],
        "candidates":[
            {"address":{"start":0,"end":1},"signal":SIGNAL},
            {"address":{"start":2,"end":3},"signal":SIGNAL}
        ],
        "claim":{"kind":"ambiguous","indices":[0,1]}
    });
    let e = json!({
        "context":context("D D key."), "record":{"kind":"received","reply":"\tPause.\nD."},
        "raw_bytes":{"start":19,"end":29}, "observation_bytes":{"start":27,"end":28},
        "signal":SIGNAL
    });
    (a, e)
}

fn readers_reply(a: &Value, e: &Value) -> Value {
    let (approved, goal) =
        request::<readers::Goal>(&to_vec(a).unwrap(), &Profile::Readers.identity()).unwrap();
    goal.validate().unwrap();
    let row: Submission = object(&to_vec(e).unwrap()).unwrap();
    let mut reply = response();
    readers::replay(
        &goal,
        approved.approval().unwrap(),
        row.evidence(COPY_DOC),
        &mut reply,
    )
    .unwrap();
    reply
}

#[test]
fn nested_duplicates_are_rejected_before_any_value_map_can_collapse_them() {
    let (a, _) = copies();
    let wire = a
        .to_string()
        .replacen(r#""allowed":"#, r#""\u0061llowed":[],"allowed":"#, 1);
    assert!(matches!(
        request::<readers::Goal>(wire.as_bytes(), &Profile::Readers.identity()),
        Err(Reject::Malformed)
    ));
    let (_, t) = loss();
    let wire = t
        .to_string()
        .replacen(r#""reply":null"#, r#""reply":null,"reply":null"#, 1);
    assert!(matches!(
        object::<lifecycle::Transcript>(wire.as_bytes()),
        Err(Reject::Malformed)
    ));
}

#[test]
fn equal_spelling_never_substitutes_for_a_physical_address() {
    let (mut a, mut e) = copies();
    let valid = readers_reply(&a, &e);
    assert_eq!(valid["outcome"], "ambiguous");
    assert_eq!(valid["indices"], json!([0, 1]));
    assert!(valid["decision"].is_null());
    a["goal"]["claim"] = json!({"kind":"unique","address":{"start":0,"end":1}});
    let refuted = readers_reply(&a, &e);
    assert_eq!(refuted["outcome"], "refuted");
    assert_eq!(refuted["actual"], "ambiguous");
    assert_eq!(refuted["indices"], json!([0, 1]));
    // Both bytes hold D, but the first one belongs to the fact.
    e["observation_bytes"] = json!({"start":0,"end":1});
    let moved = readers_reply(&a, &e);
    assert_eq!(moved["outcome"], "unknown");
    assert_eq!(moved["reason"], "observation_mismatch");
    assert!(moved.get("actual").is_none());
}

#[test]
fn profile_selectors_reach_the_exact_registered_profile() {
    for (selector, expected) in [
        ("prior", verum_proof::paid_prior::PROFILE),
        ("readers", verum_proof::paid_readers::PROFILE),
        ("lifecycle", verum_proof::paid_lifecycle::PROFILE),
    ] {
        let profile = Profile::parse(std::ffi::OsStr::new(selector)).unwrap();
        assert_eq!(profile.identity()["profile"], expected);
    }
    assert!(Profile::parse(std::ffi::OsStr::new("unregistered")).is_none());
}
