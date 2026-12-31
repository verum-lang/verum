//! The tables have two distinct state domains. The only left-enabled cell
//! is silent, and the right has an extra transition where the left has none.
use super::*;
use verum_proof::admission::{MAX_BYTES, MAX_NODES};

fn model() -> Value {
    json!({"source_manifest_sha256":"f".repeat(64),"revision":"session-A",
        "credit":4,"coverage":["closed","closed"],
        "states":[["s"],["t","u"]],"inputs":[["","q","a"],["","q","b"]],
        "replies":[["silent",null],["word","null"]],
        "tables":[{"owner":"left","initial":0,"session":"one","unit":"work","cells":[[0,1,0],null]},
            {"owner":"right","initial":0,"session":"one","unit":"work","cells":[[0,2,1],[1,33,0],[0,1,1],null]}]})
}
fn approved(m: &Value) -> Value {
    json!({"profile":PROFILE,"checker":credit::checker_identity().to_hex().as_str(),"model":m})
}
fn encode(v: &Value) -> Vec<u8> {
    serde_json::to_vec(v).unwrap()
}
fn digest(b: &[u8]) -> String {
    blake3::hash(b).to_hex().to_string()
}
fn evidence(a: &Value) -> Value {
    json!({"approval_blake3":digest(&encode(a)),"model":a["model"],"invariant":[["s","t",4],["s","u",3]]})
}
fn check(a: &Value, e: &Value, reason: Option<&str>, proposal: Option<&str>) -> Value {
    let raw = encode(a);
    let sent = encode(e);
    let (code, reply) = process(Ok(raw.as_slice()), &digest(&raw), sent.as_slice());
    assert_eq!(code, u8::from(reason.is_some()), "{reply}");
    assert_eq!(
        reply["outcome"],
        if code == 0 {
            "all_finite_continuations"
        } else {
            "unknown"
        }
    );
    assert_eq!(reply["reason"], json!(reason));
    assert_eq!(reply["proposal"], json!(proposal));
    assert_eq!(reply["approval_blake3"], digest(&raw));
    if !reply["evidence_blake3"].is_null() {
        assert_eq!(reply["evidence_blake3"], digest(&sent));
    }
    reply
}

#[test]
fn closure_includes_the_second_state_and_distinguishes_silence() {
    let a = approved(&model());
    let mut e = evidence(&a);
    let r = check(&a, &e, None, Some("accepted"));
    assert_eq!(r["transitions"], 2);
    assert_eq!(
        r["first"],
        json!({"after":["s","u"],"answer":"Null","input":0,"residual":"3"})
    );
    e["invariant"][1][2] = json!(4);
    assert_eq!(
        check(&a, &e, Some("insufficient"), Some("rejected"))["site"],
        json!({"pair":0,"input":0})
    );
    e["invariant"].as_array_mut().unwrap().pop();
    check(&a, &e, Some("not_closed"), Some("rejected"));
    for (cell, reason) in [(json!(null), "missing"), (json!([1, 1, 1]), "changed")] {
        let mut m = model();
        m["tables"][1]["cells"][2] = cell;
        let a = approved(&m);
        let reply = check(&a, &evidence(&a), Some(reason), Some("rejected"));
        assert_eq!(reply["site"], json!({"pair":1,"input":0}));
    }
    let mut m = model();
    m["tables"][0]["cells"][0] = Value::Null;
    let a = approved(&m);
    check(&a, &evidence(&a), Some("no_initial_step"), None);
}

#[test]
fn never_substitute_the_approval_for_the_submission() {
    let a = approved(&model());
    let mut e = evidence(&a);
    e["model"]["tables"][1]["cells"][1][1] = json!(34);
    check(&a, &e, Some("input_mismatch"), None);
    let mut e = evidence(&a);
    e["model"]["revision"] = json!("session-B");
    check(&a, &e, Some("input_mismatch"), None);
    let mut e = evidence(&a);
    e["model"]["replies"][1][0] = json!("unused");
    check(&a, &e, Some("input_mismatch"), None);
    let mut e = evidence(&a);
    e["model"]["tables"][1]["cells"]
        .as_array_mut()
        .unwrap()
        .pop();
    check(&a, &e, Some("incomplete"), None);
    let mut e = evidence(&a);
    e["model"]["coverage"][1] = json!("open");
    check(&a, &e, Some("incomplete"), None);
    let mut e = evidence(&a);
    e["model"]["plan"] = json!([]);
    check(&a, &e, Some("malformed"), None);
    let mut e = evidence(&a);
    e["approval_blake3"] = json!("0".repeat(64));
    check(&a, &e, Some("input_mismatch"), None);
}

#[test]
fn pin_and_frame_before_interpreting_a_proposal() {
    let a = approved(&model());
    let raw = encode(&a);
    let pin = digest(&raw);
    let (_, r) = process(Ok(raw.as_slice()), "wrong", io::empty());
    assert_eq!(r["reason"], "approval_mismatch");
    assert!(r["evidence_blake3"].is_null());
    for (key, reason) in [
        ("checker", "checker_mismatch"),
        ("profile", "profile_mismatch"),
    ] {
        let mut revised = a.clone();
        revised[key] = json!("incorrect");
        let r = check(&revised, &evidence(&revised), Some(reason), None);
        assert!(r["evidence_blake3"].is_null());
    }
    let (code, r) = process(
        Ok(raw.as_slice()),
        &pin,
        io::repeat(b' ').take(MAX_BYTES as u64 + 1),
    );
    assert_eq!(
        (code, r["reason"].as_str()),
        (1, Some("resource_exhausted"))
    );
    // Within the byte frame, over the pair × alphabet cap.
    let mut e = evidence(&a);
    e["invariant"] = json!(vec![("s", "u", 0); MAX_NODES / 2 + 1]);
    assert!(encode(&e).len() < MAX_BYTES);
    check(&a, &e, Some("resource_exhausted"), None);
    let dup = String::from_utf8(encode(&evidence(&a))).unwrap().replacen(
        "\"credit\":4",
        r#""credit":4,"cr\u0065dit":4"#,
        1,
    );
    let (code, r) = process(Ok(raw.as_slice()), &pin, dup.as_bytes());
    assert_eq!((code, r["reason"].as_str()), (1, Some("malformed")));
}
