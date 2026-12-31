use super::{FORMAT, INPUT_LIMIT, process};
use serde_json::{Value, json};
use std::io::{self, Read};
use verum_proof::{
    admission::{MAX_BYTES, MAX_NODES},
    graph_observations as obs, graph_provenance as graph,
};

fn input() -> Value {
    json!({
        "graph":{"scope":"approved","revision":"source-1","projection":"relations","units":"UTF-16",
            "vertices":["A","B"],"edges":[{"kind":"context","from":0,"to":1},{"kind":"context","from":0,"to":1}],
            "start":0,"targets":[1],"revoked":null},
        "coverage":"closed","representation_revision":"layout-7",
        "observations":[
            {"vertex":0,"field":"body","text":"🔵x","status":"available"},
            {"vertex":0,"field":"body","text":"🔵x","status":"available"},
            {"vertex":1,"field":"tag","text":"z","status":"available"}],
        "bases":[
            {"edge":0,"from":[[0,0,2]],"to":[[2,0,1]]},
            {"edge":1,"from":[[1,0,2]],"to":[[2,0,1]]}]
    })
}

fn approval(fixed: &Value) -> Value {
    json!({"profile":"verum-finite-graph/1","checker":graph::checker_identity().to_hex().as_str(),
        "observation_format":"verum-graph-observations/1","observation_checker":obs::checker_identity().to_hex().as_str(),
        "goal":{"finite":fixed}})
}

fn digest(s: &str) -> Box<str> {
    blake3::hash(s.as_bytes()).to_hex().as_str().into()
}
fn request(fixed: &Value, candidate: &Value, proof: Value) -> Value {
    let a = approval(fixed).to_string();
    let e = json!({"input":candidate,"proof":proof}).to_string();
    let pin = digest(&a);
    let (code, reply) = process(Ok(a.as_bytes()), &pin, e.as_bytes());
    assert_eq!(reply["approval_blake3"], pin.as_ref());
    assert_eq!(reply["evidence_blake3"], digest(&e).as_ref());
    assert_eq!(reply["observation_format"], FORMAT);
    let expected = approval(fixed);
    for key in [
        "profile",
        "checker",
        "observation_format",
        "observation_checker",
    ] {
        assert_eq!(reply[key], expected[key]);
    }
    assert_eq!(code, u8::from(!reply["reason"].is_null()));
    assert_eq!(reply["outcome"] == "unknown", code == 1);
    assert_eq!(reply["end"].is_null(), reply["outcome"] != "reachable");
    reply
}

#[test]
fn independent_confirmation_requires_the_exact_inventory() {
    let a = input();
    let path = json!({"path":[[0,1]]});
    let ok = request(&a, &input(), path.clone());
    assert_eq!(ok["outcome"], "reachable");
    assert_eq!(ok["end"], 1);
    for (key, value) in [
        ("/representation_revision", json!("layout-8")),
        ("/graph/revision", json!("source-2")),
        ("/coverage", json!("open")),
        ("/observations/1/status", json!("revoked")),
        ("/bases/1/from/0/0", json!(0)),
    ] {
        let mut other = input();
        *other.pointer_mut(key).unwrap() = value;
        assert_eq!(
            request(&a, &other, path.clone())["reason"],
            "input_mismatch"
        );
    }
}

#[test]
fn withdrawal_keeps_ids_and_an_incomplete_cut_stays_unknown() {
    let mut a = input();
    a["observations"][0]["status"] = json!("revoked");
    assert_eq!(
        request(&a, &a, json!({"path":[[0,1]]}))["reason"],
        "invalid_path"
    );
    assert_eq!(
        request(&a, &a, json!({"path":[[1,1]]}))["outcome"],
        "reachable"
    );
    let cut = json!({"cut":[0]});
    assert_eq!(request(&a, &a, cut.clone())["reason"], "invalid_cut");
    a["observations"][1]["status"] = json!("pending");
    assert_eq!(request(&a, &a, cut.clone())["reason"], "incomplete");
    a["graph"]["revoked"] = json!(1);
    assert_eq!(request(&a, &a, cut.clone())["outcome"], "separated");
    a["coverage"] = json!("open");
    assert_eq!(request(&a, &a, cut)["reason"], "incomplete");
}

struct Unread;
impl Read for Unread {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        panic!("approval must be checked before reading evidence")
    }
}

#[test]
fn refuse_invalid_reviewer_input_before_reading_evidence() {
    let original = approval(&input());
    let pin = digest(&original.to_string());
    for (key, value, reason) in [
        ("/profile", json!("verum-native/1"), "profile_mismatch"),
        (
            "/observation_format",
            json!("verum-graph-bases/1"),
            "profile_mismatch",
        ),
        ("/checker", json!("unexpected"), "checker_mismatch"),
        (
            "/observation_checker",
            json!("unexpected"),
            "checker_mismatch",
        ),
        ("/goal", json!("source_projection"), "unsupported"),
        ("/goal", json!("all_graphs"), "unsupported"),
        ("/goal/finite/bases/1/from/0/2", json!(1), "invalid_scope"),
        ("/goal/finite/graph/targets", json!([1, 1]), "invalid_scope"),
        (
            "/goal/finite/observations/0/text",
            json!("x".repeat(MAX_BYTES)),
            "resource_exhausted",
        ),
    ] {
        let mut altered = original.clone();
        *altered.pointer_mut(key).unwrap() = value;
        let bytes = altered.to_string();
        let next = digest(&bytes);
        for (expected, why) in [(&pin, "approval_mismatch"), (&next, reason)] {
            let (exit, reply) = process(Ok(bytes.as_bytes()), expected, Unread);
            assert_eq!(exit, 1);
            assert_eq!(reply["reason"], why);
            assert_eq!(reply["outcome"], "unknown");
            assert_eq!(reply["evidence_blake3"], Value::Null);
        }
    }
}

#[test]
fn forbid_missing_duplicate_unknown_and_positional_fields() {
    let file = approval(&input()).to_string();
    let pin = digest(&file);
    let e = json!({"input":input(),"proof":{"path":[[0,1]]}}).to_string();
    let mut missing: Value = serde_json::from_str(&e).unwrap();
    missing["input"]["graph"]
        .as_object_mut()
        .unwrap()
        .remove("revoked");
    let mut positional: Value = serde_json::from_str(&e).unwrap();
    positional["input"]["bases"][0] = json!([0, [[0, 0, 2]], [[2, 0, 1]]]);
    let mut extra: Value = serde_json::from_str(&e).unwrap();
    extra["input"]["graph"]["edges"][0]["extra"] = json!(true);
    for bad in [
        missing.to_string(),
        positional.to_string(),
        extra.to_string(),
        e.replace(
            r#""coverage":"closed""#,
            r#""coverage":"closed","cover\u0061ge":"open""#,
        ),
        e.replace(r#""edge":0"#, r#""edge":0,"index":0"#),
        e.replace(r#""status":"available""#, r#""status":{"available":null}"#),
        e.replace(r#""path":[[0,1]]"#, r#""path":[[0,1]],"cut":[0]"#),
        e.replace(r#""from":[[0,0,2]]"#, r#""from":[[0,0]]"#),
    ] {
        assert_ne!(bad, e);
        let (exit, reply) = process(Ok(file.as_bytes()), &pin, bad.as_bytes());
        assert_eq!(exit, 1);
        assert_eq!(reply["reason"], "malformed", "{bad}");
    }
}

#[test]
fn combined_bytes_and_nested_records_are_bounded_without_truncation() {
    let file = approval(&input()).to_string();
    let pin = digest(&file);
    let e = json!({"input":input(),"proof":{"path":[[0,1]]}}).to_string();
    let extra = INPUT_LIMIT + 1 - (file.len() + e.len()) as u64;
    let (exit, reply) = process(
        Ok(file.as_bytes()),
        &pin,
        e.as_bytes().chain(io::repeat(b' ').take(extra)),
    );
    assert_eq!(exit, 1);
    assert_eq!(reply["reason"], "resource_exhausted");
    assert!(reply["evidence_blake3"].is_null());
    let addresses = "[0,0,2],".repeat(MAX_NODES + 1);
    let excess = e.replacen("[[0,0,2]]", &format!("[{addresses}{{}}]"), 1);
    let (exit, reply) = process(Ok(file.as_bytes()), &pin, excess.as_bytes());
    assert_eq!(exit, 1);
    assert_eq!(reply["reason"], "resource_exhausted");
    let tail = &excess[..excess.len() - 1];
    let (_, reply) = process(Ok(file.as_bytes()), &pin, tail.as_bytes());
    assert_eq!(reply["reason"], "malformed");
}
