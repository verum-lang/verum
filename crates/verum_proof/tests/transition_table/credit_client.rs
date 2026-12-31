//! Reproducible transport fixture for the two 20-cell tables used by
//! tests/transition_table/intent.rs. The manifest is the external fixture
//! identifier recorded there (0495368a). No source files are interpreted.
use super::*;
use std::{fs::OpenOptions, path::Path};

const DEBTS: [i64; 5] = [0, 1, 2, 4, -16];
const FIRST: [u64; 4] = [1, 1, 1, 20];
const SECOND: [u64; 4] = [2, 2, 3, 0];

fn machine(owner: &str, cost: [u64; 4]) -> Value {
    let mut cells = vec![Value::Null; 20];
    for i in 0..4 {
        cells[4 * i + i] = json!([usize::from(i == 1), cost[i], i + 1]);
    }
    json!({"owner":owner,"session":"session","initial":0,"unit":"work","cells":cells})
}

fn model(kind: &str, n: usize, credit: i64) -> Value {
    json!({
        "source_manifest_sha256":"36fe2ab414642af1c42bdb195f05290ba07f26ce52e5eb93ad75d13f0e0169ca",
        "revision":"prefix-fixture-1","coverage":"closed",
        "states":[["start","s0","t0"],["one","s1","t1"],["two","s2","t2"],["three","s3","t3"],["done","s4","t4"]],
        "inputs":[["op1","prefix0","read","advance"],["op2","prefix1","read","advance"],["op3","prefix2","read","advance"],["op4","prefix3","read","advance"]],
        "replies":[["valid","valid"],["silent",null]],
        "tables":[machine("reference",FIRST),machine("candidate",SECOND)],
        "plan":{"flags":[["a",true],["b",true]],"credit":credit,
                "operations":[[0,[{"Flag":0}]],[1,[{"Flag":1}]],[2,null],[3,null]]},
        "goal":{"kind":kind,"through":n,"end":[n,n],"debt":DEBTS[n]}
    })
}

fn bytes(value: &Value) -> Vec<u8> {
    let mut raw = serde_json::to_vec_pretty(value).unwrap();
    raw.push(b'\n');
    raw
}
fn digest(value: &Value) -> String {
    blake3::hash(&bytes(value)).to_hex().to_string()
}

// Producer-side digest only. The process must independently admit this
// submission against the reviewer-controlled request.
fn producer_digest(candidate: &Value) -> String {
    let Object(submitted): Object<Model> = serde_json::from_slice(&bytes(candidate)).unwrap();
    submitted
        .with_request(|_, req| {
            let matched = intent::admit(req, req).unwrap();
            Ok(matched.input_digest().unwrap().to_hex().to_string())
        })
        .unwrap()
}

fn pair(kind: &str, n: usize, credit: i64) -> (Value, Value) {
    let a = json!({"profile":"verum-prefix-credit/1","checker":credit::checker_identity().to_hex().as_str(),
        "ground_checker":ground::checker_identity().to_hex().as_str(),"model":model(kind,n,credit)});
    let sent = model(kind, n, credit);
    let rows: Vec<_> = (0..n)
        .map(|i| {
            json!([
                [i, i],
                [i + 1, i + 1],
                DEBTS[i],
                i,
                usize::from(i == 1),
                [FIRST[i], SECOND[i]],
                DEBTS[i + 1]
            ])
        })
        .collect();
    let e = json!({"approval_blake3":digest(&a),"input_blake3":producer_digest(&sent),
        "model":sent,"proof":{"initial":[0,0],"steps":rows}});
    (a, e)
}

fn check(a: &Value, e: &Value, reason: Option<&str>) -> Value {
    let (code, reply) = process(
        Ok(bytes(a).as_slice()),
        &digest(a),
        Some(bytes(e).as_slice()),
    );
    assert_eq!(reply["approval_blake3"], digest(a));
    assert_eq!(reply["evidence_blake3"], digest(e));
    assert_eq!(code, u8::from(reason.is_some()), "{reply}");
    assert_eq!(reply["reason"], json!(reason));
    for k in ["profile", "checker", "ground_checker"] {
        assert_eq!(reply[k], a[k]);
    }
    if reason.is_some() {
        assert_eq!(reply["outcome"], "unknown");
        assert!(reply["input_blake3"].is_null() && reply["goal"].is_null());
    } else {
        assert_eq!(reply["outcome"], a["model"]["goal"]["kind"]);
        assert_eq!(reply["goal"], a["model"]["goal"]);
        assert_eq!(reply["input_blake3"], e["input_blake3"]);
    }
    reply
}

fn export(dir: &Path, prefix: &str, a: &Value, e: &Value, reply: &Value) {
    for (suffix, data) in [
        ("approval.json", bytes(a)),
        ("evidence.json", bytes(e)),
        ("reply.json", bytes(reply)),
        ("approval.blake3", format!("{}\n", digest(a)).into_bytes()),
    ] {
        let file = dir.join(format!("{prefix}.{suffix}"));
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(file)
            .unwrap()
            .write_all(&data)
            .unwrap();
    }
}

#[test]
fn export_reviewed_prefix() {
    let dir = env::var_os("VERUM_HORN_CREDIT_SAMPLE_DIR");
    if let Some(ref path) = dir {
        std::fs::create_dir_all(path).unwrap();
    }
    for (name, kind, n, b, reason) in [
        ("cross", "first_over", 2, 1, None),
        ("reach", "reach", 3, 1, None),
        ("whole", "within_plan", 4, 4, None),
        ("late", "first_over", 3, 1, Some("invalid_proof")),
        ("refund", "within_plan", 4, 1, Some("invalid_proof")),
        ("credit0", "first_over", 1, 0, None),
        ("credit1", "first_over", 2, 1, None),
        ("credit2", "first_over", 3, 2, None),
        ("credit3", "first_over", 3, 3, None),
        ("credit4", "within_plan", 4, 4, None),
    ] {
        let (a, e) = pair(kind, n, b);
        let reply = check(&a, &e, reason);
        if let Some(ref path) = dir {
            export(Path::new(path), name, &a, &e, &reply);
        }
    }
}

#[test]
fn every_cell_order_claim_price_and_condition_are_bound() {
    let (a, e) = pair("first_over", 2, 1);
    for (ptr, value, why) in [
        ("/model/tables/1/cells/15/1", json!(1), "input_mismatch"),
        ("/model/tables/0/cells/15", Value::Null, "input_mismatch"),
        ("/model/tables/1/cells/5", Value::Null, "input_mismatch"),
        ("/model/plan/operations/3/0", json!(2), "input_mismatch"),
        ("/model/plan/flags/1/1", json!(false), "input_mismatch"),
        ("/model/revision", json!("changed"), "input_mismatch"),
        ("/model/goal/kind", json!("reach"), "input_mismatch"),
        ("/model/coverage", json!("open"), "incomplete"),
        ("/proof/steps/1/5/1", json!(9), "invalid_proof"),
        ("/proof/steps/1/6", json!(1), "invalid_proof"),
        ("/proof/steps/1/2", json!(0), "invalid_proof"),
        ("/input_blake3", json!("0".repeat(64)), "input_mismatch"),
    ] {
        let mut bad = e.clone();
        *bad.pointer_mut(ptr).unwrap() = value;
        check(&a, &bad, Some(why));
    }
    for side in [0, 1] {
        let mut short = e.clone();
        short["model"]["tables"][side]["cells"]
            .as_array_mut()
            .unwrap()
            .pop();
        check(&a, &short, Some("incomplete"));
    }
    let mut short = e.clone();
    short["proof"]["steps"].as_array_mut().unwrap().pop();
    check(&a, &short, Some("invalid_proof"));
    let mut extra = e.clone();
    extra["proof"]["accepted"] = json!(true);
    check(&a, &extra, Some("malformed"));
}

struct Unread;
impl Read for Unread {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        panic!("evidence read too early")
    }
}

#[test]
fn check_pins_before_stdin_and_never_treat_resource_limits_as_refutation() {
    let (a, e) = pair("reach", 3, 1);
    for (ptr, value, why) in [
        ("/checker", json!("unknown"), "checker_mismatch"),
        ("/ground_checker", json!("unknown"), "checker_mismatch"),
        ("/profile", json!("verum-native/1"), "profile_mismatch"),
        ("/model/coverage", json!("open"), "incomplete"),
        ("/model/goal/kind", json!("all_runs"), "unsupported"),
    ] {
        let mut bad = a.clone();
        *bad.pointer_mut(ptr).unwrap() = value;
        let (code, reply) = process(Ok(bytes(&bad).as_slice()), &digest(&bad), Some(Unread));
        assert_eq!(code, 1);
        assert_eq!(reply["reason"], why);
        assert_eq!(reply["evidence_blake3"], Value::Null);
        let (_, stale) = process(Ok(bytes(&bad).as_slice()), &digest(&a), Some(Unread));
        assert_eq!(stale["reason"], "approval_mismatch");
    }
    let raw = bytes(&e);
    let huge = raw
        .as_slice()
        .chain(io::repeat(b' ').take(MAX_BYTES as u64 + 1));
    let (code, reply) = process(Ok(bytes(&a).as_slice()), &digest(&a), Some(huge));
    assert_eq!(code, 1);
    assert_eq!(reply["outcome"], "unknown");
    assert_eq!(reply["reason"], "resource_exhausted");
}

#[test]
fn approval_alone_determines_the_input_but_never_establishes_reachability() {
    let read = |a: &Value, pin: &str| process(Ok(bytes(a).as_slice()), pin, None::<Unread>);
    let mut pins = Vec::new();
    for credit in 0..=4 {
        let (mut a, _) = pair("reach", 3, credit);
        let original = digest(&a);
        let (code, reply) = read(&a, &original);
        assert_eq!(code, 0);
        assert_eq!(reply["outcome"], "input_digest");
        assert_eq!(reply["evidence_blake3"], Value::Null);
        let input = producer_digest(&a["model"]);
        assert_eq!(reply["input_blake3"], input);
        assert!(!pins.contains(&input));
        pins.push(input);

        a["model"]["source_manifest_sha256"] = json!("a1".repeat(32));
        let (code, stale) = read(&a, &original);
        assert_eq!(code, 1);
        assert_eq!(stale["reason"], "approval_mismatch");
        assert_eq!(stale["input_blake3"], Value::Null);
        let (code, fresh) = read(&a, &digest(&a));
        assert_eq!(code, 0);
        assert_eq!(fresh["input_blake3"], producer_digest(&a["model"]));
        assert_ne!(reply["input_blake3"], fresh["input_blake3"]);
        a["model"]["coverage"] = json!("open");
        let (code, partial) = read(&a, &digest(&a));
        assert_eq!(code, 1);
        assert_eq!(partial["reason"], "incomplete");
        assert_eq!(partial["input_blake3"], Value::Null);
    }
}

#[test]
fn stale_snapshot_cannot_use_a_reissued_approval() {
    let (original, old) = pair("first_over", 2, 1);
    check(&original, &old, None);
    for change in ["revision", "manifest", "session", "matrix_order"] {
        let mut approved = original.clone();
        let model = &mut approved["model"];
        match change {
            "revision" => model["revision"] = json!("prefix-fixture-2"),
            "manifest" => model["source_manifest_sha256"] = json!("ab".repeat(32)),
            "session" => {
                for i in [0usize, 1] {
                    model["tables"][i]["session"] = json!("new-session");
                }
            }
            // Wire positions supply the keys. Exchanging two populated
            // cells outside the proof prefix changes the actual relation.
            _ => model["tables"][1]["cells"]
                .as_array_mut()
                .unwrap()
                .swap(10, 15),
        }
        let pin = digest(&approved);
        assert_ne!(pin, digest(&original));
        let (code, review) = process(Ok(bytes(&approved).as_slice()), &pin, None::<Unread>);
        assert_eq!(code, 0, "{change}: {review}");
        assert_eq!(review["outcome"], "input_digest");
        assert!(review["evidence_blake3"].is_null());
        // Revision belongs to the outer approval, not the typed Horn request.
        let same_input = review["input_blake3"] == old["input_blake3"];
        assert_eq!(same_input, change == "revision", "{change}");
        let mut stale = old.clone();
        stale["approval_blake3"] = json!(pin);
        check(&approved, &stale, Some("input_mismatch"));
        let mut updated = stale.clone();
        updated["model"] = approved["model"].clone();
        if !same_input {
            check(&approved, &updated, Some("input_mismatch"));
        }
        stale["input_blake3"] = review["input_blake3"].clone();
        check(&approved, &stale, Some("input_mismatch"));
        // The same two transitions still prove this goal when the entire
        // input is approved anew. Nothing attests the age of a proof.
        updated["input_blake3"] = review["input_blake3"].clone();
        check(&approved, &updated, None);
    }
}

#[test]
fn mixed_approval_session_fails_before_evidence_in_both_modes() {
    let (mut a, _) = pair("first_over", 2, 1);
    a["model"]["tables"][1]["session"] = json!("different");
    for witness in [None, Some(Unread)] {
        let (code, reply) = process(Ok(bytes(&a).as_slice()), &digest(&a), witness);
        assert_eq!(code, 1, "{reply}");
        assert_eq!(reply["reason"], "invalid_scope");
        assert_eq!(reply["outcome"], "unknown");
        for key in ["goal", "input_blake3", "evidence_blake3"] {
            assert_eq!(reply[key], Value::Null);
        }
    }
}

// Synthetic complete domain, unrelated to any external extraction. Slots
// address the original arrays, even when canonical row order differs on
// each side. The witness establishes only the selected two-step crossing.
fn permuted_credit() -> (Value, Value) {
    let model = json!({
        "source_manifest_sha256":"ab".repeat(32),
        "revision":"synthetic-permuted-1",
        "coverage":"closed",
        "states":[["mid","α","ω"],["one","z","a"],["two","a","z"]],
        "inputs":[["second","h","Ω","act"],["first","h","a","act"]],
        "replies":[["nil",null],["literal","Null"]],
        "tables":[
            {"owner":"left","session":"s","unit":"work","initial":2,
             "cells":[[1,1,2],null,[1,7,1],null,null,[0,0,0]]},
            {"owner":"right","session":"s","unit":"work","initial":1,
             "cells":[[1,3,1],null,null,[0,0,0],[1,7,2],null]}
        ],
        "plan":{"credit":1,"flags":[],"operations":[[1,null],[0,null]]},
        "goal":{"kind":"first_over","through":2,"end":[2,1],"debt":2}
    });
    let approval = json!({
        "profile":PROFILE,"checker":credit::checker_identity().to_hex().as_str(),
        "ground_checker":ground::checker_identity().to_hex().as_str(),"model":model
    });
    let evidence = json!({
        "approval_blake3":digest(&approval),"input_blake3":producer_digest(&model),
        "model":model,"proof":{"initial":[2,1],"steps":[
            [[2,1],[0,0],0,1,0,[0,0],0],
            [[0,0],[2,1],0,0,1,[1,3],2]
        ]}
    });
    (approval, evidence)
}

#[test]
fn permuted_slots_keep_null_reply_distinct_from_absence_and_literal_null() {
    let (mut a, mut e) = permuted_credit();
    // Independent compact serde preimage (4171 bytes), BLAKE3 derive-key
    // context "Verum Horn reviewed input v1".
    let expected = "3025cb2376668243e2910712b936f64737198ca00c54712dcd8b041f2563f552";
    let (code, r) = process(Ok(bytes(&a).as_slice()), &digest(&a), None::<Unread>);
    assert_eq!(code, 0, "{r}");
    assert_eq!(r["input_blake3"], expected);
    assert_eq!(check(&a, &e, None)["input_blake3"], expected);

    // The first move costs zero and emits Null. The second emits Symbol("Null").
    for (step, reply) in [(0usize, 1), (1, 0)] {
        let mut bad = e.clone();
        bad["proof"]["steps"][step][4] = json!(reply);
        check(&a, &bad, Some("invalid_proof"));
    }

    // Reapprove an absent left transition instead of [0,0,0]. The input
    // itself is still complete. Only a real step replay can reject the path.
    a["model"]["tables"][0]["cells"][5] = Value::Null;
    e["approval_blake3"] = json!(digest(&a));
    e["model"] = a["model"].clone();
    e["input_blake3"] = json!(producer_digest(&a["model"]));
    assert_ne!(e["input_blake3"], expected);
    check(&a, &e, Some("invalid_proof"));
}

#[test]
fn permuted_slots_bind_the_price_of_an_unreachable_self_loop() {
    let (mut a, mut e) = permuted_credit();
    // Left state 1 has no incoming transition from 2 or 0 under either
    // input. Its price is still part of the complete approved inventory.
    e["model"]["tables"][0]["cells"][2][1] = json!(8);
    e["input_blake3"] = json!(producer_digest(&e["model"]));
    assert_eq!(
        e["input_blake3"],
        "d39bb8a2953bd5dda21d72df4eab10efc3b5cf7764833e913f885c413de8202c"
    );
    check(&a, &e, Some("input_mismatch"));
    a["model"]["tables"][0]["cells"][2][1] = json!(8);
    e["approval_blake3"] = json!(digest(&a));
    check(&a, &e, None);
}
