//! Protocol tests, including end of stream and wrapper failures. Keep the
//! reviewer's graph separate from the mutable candidate declaration.
use super::{INPUT_LIMIT, process};
use serde_json::{Value as Json, json};
use std::io::{self, Read};
use verum_proof::graph_provenance::checker_identity;

const VERSION: &str = "verum-finite-graph/1";

fn request() -> Json {
    let approved = json!({
        "scope": "offer|budget=7|observations=[]",
        "revision": "review/1",
        "projection": "events/distinctions/sources/details",
        "units": "UTF-16",
        "vertices": ["support/0", "support/1", "trial/2", "target/e", "offer/1/unavailable"],
        "edges": [
            {"kind":"owner", "from":1, "to":4},
            {"kind":"context", "from":0, "to":4}
        ],
        "start": 1,
        "targets": [0],
        "revoked": null
    });
    json!({
        "profile": VERSION,
        "checker": checker_identity().to_hex().to_string(),
        "goal": {"finite": approved},
        "evidence": {"input": approved, "proof": {"path": [[0, 4], [1, 0]]}}
    })
}

fn response(input: impl Read, code: u8, outcome: &str, end: Json, reason: Json) -> Json {
    let (exit, actual) = process(input);
    assert_eq!(exit, code, "{actual}");
    for (key, expected) in [
        ("profile", json!(VERSION)),
        ("checker", json!(checker_identity().to_hex().to_string())),
        ("outcome", json!(outcome)),
        ("end", end),
        ("reason", reason),
    ] {
        // Missing fields must not compare equal to an explicit JSON null.
        assert_eq!(actual.get(key), Some(&expected), "{key} in {actual}");
    }
    actual
}

#[test]
fn digest_covers_the_exact_complete_wire_bytes() {
    let text = request().to_string();
    let padded = format!(" {text}\n");
    for raw in [text.as_bytes(), padded.as_bytes(), b"{"] {
        let (exit, result) = process(raw);
        assert_eq!(exit, u8::from(raw == b"{"));
        let expected = blake3::hash(raw).to_hex().to_string();
        assert_eq!(result["request_blake3"], expected);
    }
}

fn reject(input: impl Read, reason: &str) -> Json {
    response(input, 1, "unknown", Json::Null, json!(reason))
}

fn refused(value: &Json, reason: &str) {
    reject(value.to_string().as_bytes(), reason);
}

#[test]
fn path_and_cut_require_the_same_externally_chosen_query() {
    let mut req = request();
    response(
        req.to_string().as_bytes(),
        0,
        "reachable",
        json!(0),
        Json::Null,
    );
    req["evidence"]["proof"] = json!({"cut":[1, 4]});
    refused(&req, "invalid_cut");
    req["evidence"]["input"]["revoked"] = json!(1);
    refused(&req, "input_mismatch");
    req["goal"]["finite"]["revoked"] = json!(1);
    response(
        req.to_string().as_bytes(),
        0,
        "separated",
        Json::Null,
        Json::Null,
    );
    req["evidence"]["proof"] = json!({"path":[[0, 4], [1, 0]]});
    refused(&req, "invalid_path");
}

#[test]
fn a_refusal_establishes_neither_outcome() {
    for unsupported in ["all_graphs", "source_projection"] {
        let mut req = request();
        req["goal"] = json!(unsupported);
        refused(&req, "unsupported");
    }
    let mut req = request();
    req["goal"]["finite"]["start"] = json!(5);
    req["evidence"]["input"]["start"] = json!(5);
    refused(&req, "invalid_scope");
    let mut req = request();
    req["evidence"]["input"]["edges"][0]["kind"] = json!("copy");
    refused(&req, "input_mismatch");
    let mut req = request();
    req["evidence"]["proof"] = json!({"path":[[0, 4]]});
    refused(&req, "invalid_path");
}

#[test]
fn profile_and_checker_pins_are_independent() {
    let mut req = request();
    req["profile"] = json!("verum-native/1");
    refused(&req, "profile_mismatch");
    let mut req = request();
    let mut wrong = checker_identity().to_hex().to_string();
    let first = if wrong.starts_with('0') { "1" } else { "0" };
    wrong.replace_range(..1, first);
    req["checker"] = json!(wrong);
    refused(&req, "checker_mismatch");
}

#[test]
fn require_explicit_revocation_and_exact_nested_shape() {
    let mut req = request();
    req["goal"] = json!({"all_graphs":null});
    refused(&req, "malformed");
    let mut req = request();
    req["goal"]["finite"]["edges"][0] = json!(["owner", 1, 4]);
    refused(&req, "malformed");
    for path in ["/goal/finite", "/evidence/input"] {
        let mut req = request();
        req.pointer_mut(path)
            .unwrap()
            .as_object_mut()
            .unwrap()
            .remove("revoked");
        refused(&req, "malformed");
    }
    for path in [
        "",
        "/goal",
        "/goal/finite",
        "/evidence",
        "/evidence/input",
        "/evidence/input/edges/1",
    ] {
        let mut req = request();
        req.pointer_mut(path).unwrap()["extra"] = json!(true);
        refused(&req, "malformed");
    }
    for proof in [json!({"cut":[1], "path":[]}), json!({"path":[[0,4,1]]})] {
        let mut req = request();
        req["evidence"]["proof"] = proof;
        refused(&req, "malformed");
    }
    for edge in [
        json!(["owner", 1, 4]),
        json!({"kind":{"owner":null},"from":1,"to":4}),
        json!({"kind":0,"from":1,"to":4}),
    ] {
        let mut req = request();
        req["evidence"]["input"]["edges"][0] = edge;
        refused(&req, "malformed");
    }
    let text = request().to_string();
    let doubled = text.replacen("\"revoked\":null", "\"revoked\":null,\"revoked\":null", 1);
    assert_ne!(text, doubled);
    reject(doubled.as_bytes(), "malformed");
    let escaped = doubled.replacen("revoked", "rev\\u006fked", 1);
    reject(escaped.as_bytes(), "malformed");
    reject(text.as_bytes().chain(text.as_bytes()), "malformed");
}

#[test]
fn bound_all_five_sequences_and_still_require_complete_json() {
    use verum_proof::admission::MAX_NODES;

    // Keep a single compact frame at a time, without constructing a tree
    // of tens of thousands of JSON objects in the test.
    for (field, entry) in [
        ("/goal/finite/vertices", "\"v\","),
        (
            "/evidence/input/edges",
            "{\"kind\":\"copy\",\"from\":0,\"to\":1},",
        ),
        ("/goal/finite/targets", "0,"),
        ("/evidence/proof/path", "[0,4],"),
        ("/evidence/proof/cut", "1,"),
    ] {
        let mut req = request();
        if field.ends_with("/cut") {
            req["evidence"]["proof"] = json!({"cut":[]});
        }
        *req.pointer_mut(field).unwrap() = json!("sequence");
        let text = req.to_string();
        let (prefix, suffix) = text.split_once("\"sequence\"").unwrap();
        let mut wire = prefix.to_owned();
        wire.reserve_exact(entry.len() * (MAX_NODES + 1) + suffix.len() + 8);
        wire.push('[');
        for _ in 0..MAX_NODES {
            wire.push_str(entry);
        }
        // The first excess item is retained and must still have the right type.
        let boundary = wire.len();
        wire.push_str("{}]");
        wire.push_str(suffix);
        reject(wire.as_bytes(), "malformed");

        // At MAX_NODES + 2 the same object can be skipped. Exhaustion comes
        // from the graph bound, not the byte limit of the transport.
        wire.truncate(boundary);
        wire.push_str(entry);
        wire.push_str("{}");
        let skipped = wire.len();
        wire.push(']');
        wire.push_str(suffix);
        assert!((wire.len() as u64) < INPUT_LIMIT);
        let result = reject(wire.as_bytes(), "resource_exhausted");
        assert_eq!(
            result["request_blake3"],
            blake3::hash(wire.as_bytes()).to_hex().to_string()
        );

        wire.truncate(skipped);
        wire.push_str(",[");
        reject(wire.as_bytes(), "malformed");
    }
}

#[test]
fn valid_prefix_does_not_authorize_oversize_or_failed_read() {
    struct Broken;
    impl Read for Broken {
        fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
            Err(io::Error::other("incomplete input"))
        }
    }
    let text = request().to_string();
    let padding = INPUT_LIMIT.checked_sub(text.len() as u64).unwrap();
    let padded = |n| text.as_bytes().chain(io::repeat(b' ').take(n));
    response(padded(padding), 0, "reachable", json!(0), Json::Null);
    for result in [
        reject(padded(padding + 1), "resource_exhausted"),
        reject(text.as_bytes().chain(Broken), "io"),
    ] {
        assert_eq!(result.get("request_blake3"), Some(&Json::Null));
    }
}
