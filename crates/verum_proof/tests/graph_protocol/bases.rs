//! In-memory smoke for the split transport. Generate the approval and fix
//! its digest first. The producer may supply only a separate evidence frame.
#[path = "offer.rs"]
mod offer;

use super::{INPUT_LIMIT, process};
use offer::{OFFER, PATH, SCOPE};
use serde_json::{Value, json};
use std::io::{self, Read};
use verum_proof::{graph_bases as bases, graph_provenance as graph};

fn approval(input: graph::Input<'_>) -> Value {
    json!({
        "profile": "verum-finite-graph/1",
        "checker": graph::checker_identity().to_hex().as_str(),
        "basis_format": "verum-graph-bases/1",
        "basis_checker": bases::checker_identity().to_hex().as_str(),
        "goal": {"finite": input},
    })
}

fn digest(raw: &[u8]) -> String {
    blake3::hash(raw).to_hex().to_string()
}

fn request(fixed: &Value, pin: &str, candidate: impl Read) -> Value {
    let file = fixed.to_string();
    let (exit, reply) = process(Ok(file.as_bytes()), pin, candidate);
    assert_eq!(exit, u8::from(reply["outcome"] == "unknown"), "{reply}");
    assert_eq!(reply["approval_blake3"], digest(file.as_bytes()));
    for key in ["profile", "checker", "basis_format", "basis_checker"] {
        assert_eq!(reply[key], approval(OFFER)[key]);
    }
    reply
}

#[test]
fn approved_bridge_and_physical_substitution() {
    let fixed = approval(OFFER);
    let pin = digest(fixed.to_string().as_bytes());
    let mut e = json!({"input": OFFER, "proof": PATH});
    let raw = e.to_string();
    let ok = request(&fixed, &pin, raw.as_bytes());
    assert_eq!(ok["outcome"], "reachable");
    assert_eq!(ok["end"], 0);
    assert_eq!(ok["reason"], Value::Null);
    assert_eq!(ok["evidence_blake3"], digest(raw.as_bytes()));

    // A different in-bounds span leaves the topology and walk unchanged.
    e["input"]["scope"] = json!(SCOPE.replace("14,24", "14,23"));
    let raw = e.to_string();
    let refused = request(&fixed, &pin, raw.as_bytes());
    assert_eq!(refused["reason"], "input_mismatch");
    assert_eq!(refused["outcome"], "unknown");
    assert_eq!(refused["end"], Value::Null);
    assert_eq!(refused["evidence_blake3"], digest(raw.as_bytes()));
    let mut swapped = fixed;
    swapped["goal"]["finite"] = e["input"].clone();
    let refused = request(&swapped, &pin, Unread);
    assert_eq!(refused["reason"], "approval_mismatch");
    assert_eq!(refused["evidence_blake3"], Value::Null);
}

struct Unread;
impl Read for Unread {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        panic!("evidence must not be read before validating reviewer pins")
    }
}

#[test]
fn no_mode_downgrade_or_candidate_selected_goal() {
    for (key, value, why) in [
        ("profile", "verum-native/1", "profile_mismatch"),
        ("basis_format", "opaque", "profile_mismatch"),
        ("checker", "unapproved", "checker_mismatch"),
        ("basis_checker", "unapproved", "checker_mismatch"),
        ("goal", "all_graphs", "unsupported"),
        ("goal", "source_projection", "unsupported"),
    ] {
        let mut fixed = approval(OFFER);
        fixed[key] = json!(value);
        let pin = digest(fixed.to_string().as_bytes());
        let reply = request(&fixed, &pin, Unread);
        assert_eq!(reply["reason"], why);
        assert_eq!(reply["evidence_blake3"], Value::Null);
    }
    let fixed = approval(OFFER);
    let pin = digest(fixed.to_string().as_bytes());
    let raw = json!({"input": OFFER, "proof": PATH, "goal": {"finite":OFFER}}).to_string();
    assert_eq!(request(&fixed, &pin, raw.as_bytes())["reason"], "malformed");
}

#[test]
fn cut_is_checked_and_both_streams_share_the_byte_limit() {
    let input = graph::Input {
        revoked: Some(1),
        ..OFFER
    };
    let fixed = approval(input);
    let file = fixed.to_string();
    let pin = digest(file.as_bytes());
    let raw = json!({"input":input, "proof":{"cut":[1,4]}}).to_string();
    let result = request(&fixed, &pin, raw.as_bytes());
    assert_eq!(result["outcome"], "separated");
    assert_eq!(result["end"], Value::Null);
    let extra = INPUT_LIMIT + 1 - (file.len() + raw.len()) as u64;
    let bytes = raw.as_bytes().chain(io::repeat(b' ').take(extra));
    let result = request(&fixed, &pin, bytes);
    assert_eq!(result["reason"], "resource_exhausted");
    assert_eq!(result["evidence_blake3"], Value::Null);
}
