use super::*;
use serde_json::{Value, json};
use verum_proof::{
    difference::{
        Evidence::{Cycle, Model},
        Step::{Forward as F, Reverse as R},
    },
    difference_branch::Case,
    difference_branch_load as wire,
};
use verum_source_proof::{
    finite::implication::ordered::Obligation,
    guard_intent::plan::{
        difference::symbolic::{
            Arm::Direct,
            Complete,
            Query::{Domain, Violation},
        },
        file::{FilePlan, Scope},
    },
};

const INT: &str = r#"@verify(formal)
fn unchanged(k: Int) -> Int
    requires k >= 0 && k <= 1000000000
    ensures result == k && result >= 0
{ k }
"#;
const GUARD: &str = r#"@verify(formal)
fn permit(enabled: Bool, now: Int, cutoff: Int) -> Bool
    requires now >= 0
    ensures (!enabled) -> !result
{ enabled && now < cutoff }
"#;

fn approve(source: &str, names: &[&str]) -> List<u8> {
    let file = FilePlan::prepare(source, Scope::WholeFile).unwrap();
    let whole = sha256(line(&file).unwrap().as_slice());
    let mut args = List::from(&["--targets", whole.as_str()][..]);
    args.extend_from_slice(names);
    let (code, p) = run(source, args.as_slice(), |_| {
        panic!("read evidence during planning")
    })
    .unwrap();
    assert_eq!(code, 0);
    p
}
fn value(raw: &[u8]) -> Value {
    serde_json::from_slice(raw).unwrap()
}
fn replay(
    source: &str,
    approved: &List<u8>,
    streams: &[&str],
    mut read: impl FnMut(&str) -> List<u8>,
) -> Result<(u8, Value)> {
    let pin = sha256(approved.as_slice());
    let mut args = List::from(&["--replay", "approval", pin.as_str()][..]);
    args.extend_from_slice(streams);
    run(source, args.as_slice(), |path| {
        Ok(if path == "approval" {
            approved.clone()
        } else {
            read(path)
        })
    })
    .map(|(code, data)| (code, value(data.as_slice())))
}

#[test]
fn pin_and_complete_order_before_loading_evidence() {
    let source = format!("{INT}\n{GUARD}");
    let approved = approve(&source, &["unchanged=symbolic-int", "permit=guard-replay"]);
    let pin = sha256(approved.as_slice());
    let streams = &["first", "second"];
    assert_eq!(
        run(
            &source,
            &["--replay", "approval", "bad", "first", "second"],
            |path| {
                assert_eq!(path, "approval");
                Ok(approved.clone())
            }
        )
        .unwrap_err(),
        "approval_sha256"
    );
    let changed = source.replace("k >= 0", "k > 0");
    assert_eq!(
        replay(&changed, &approved, streams, |_| panic!()).unwrap_err(),
        "file_plan_mismatch"
    );
    assert_eq!(
        replay(&source, &approved, &["one"], |_| panic!()).unwrap_err(),
        "stream_count"
    );
    let mut old = value(approved.as_slice());
    assert_eq!(old["targets"][0]["selectors"].as_array().unwrap().len(), 2);
    old["targets"].as_array_mut().unwrap().swap(0, 1);
    let altered = line(&old).unwrap();
    assert_ne!(pin, sha256(altered.as_slice()));
    // Even with a new digest this reordered inventory is not source-derived.
    assert_eq!(
        replay(&source, &altered, streams, |_| panic!()).unwrap_err(),
        "approval_mismatch"
    );
    let (rc, out) = replay(&source, &approved, &["-", "-"], |_| panic!()).unwrap();
    assert_eq!(rc, 2);
    assert_eq!(out["audit"]["offered_streams"], 0);
    assert_eq!(out["audit"]["expected_components"], 3);
    assert_eq!(out["audit"]["records"][0]["status"], "Missing");
}

#[test]
fn positive_review_replays_all_int_components() {
    let approved = approve(INT, &["unchanged=symbolic-int"]);
    let file = FilePlan::prepare(INT, Scope::WholeFile).unwrap();
    let c = Complete::from_selection(file.selections().next().unwrap()).unwrap();
    let mut stream = List::new();
    for key in c.selectors() {
        for query in [Domain, Violation(Direct)] {
            c.with_request(key, query, |r| {
                let proofs: &[_] = match (query, key.component) {
                    (Domain, _) => &[Model(&[42, -1])],
                    (_, 0) => &[Cycle(&[R(2), F(3)]), Cycle(&[F(2), F(3)])],
                    _ => &[Cycle(&[F(3), R(2), F(0)])],
                };
                let cases: Box<[_]> = proofs
                    .iter()
                    .enumerate()
                    .map(|(index, &evidence)| Case { index, evidence })
                    .collect();
                stream.extend_from_slice(line(&wire::packet(r, &cases)).unwrap().as_slice());
            })
            .unwrap();
        }
    }
    let (rc, out) = replay(INT, &approved, &["proof"], |_| stream.clone()).unwrap();
    assert_eq!(rc, 0);
    assert_eq!(out["outcome"], "projections_checked");
    assert_eq!(out["audit"]["int_clear"], 2);
    stream.pop();
    for bad in [
        stream,
        line(&json!({"outcome":"projections_checked"})).unwrap(),
    ] {
        let (rc, out) = replay(INT, &approved, &["proof"], |_| bad.clone()).unwrap();
        assert_eq!(rc, 2);
        assert_eq!(out["audit"]["int_components_replayed"], 0);
    }
}

#[test]
fn exact_guard_bytes_still_require_external_native_worker() {
    let approved = approve(GUARD, &["permit=guard-replay"]);
    let f = FilePlan::prepare(GUARD, Scope::WholeFile).unwrap();
    let whole = sha256(line(&f).unwrap().as_slice());
    let owner = Approved::whole(GUARD, &whole).unwrap();
    let review = prepare(&owner, &["permit=guard-replay"]).unwrap();
    let mut packet = List::from(review.guard_header(0).unwrap());
    let item = Obligation::from_selection(f.selections().next().unwrap(), 0, 0).unwrap();
    packet.extend_from_slice(line(&item.produce().unwrap()).unwrap().as_slice());
    let (rc, out) = replay(GUARD, &approved, &["proof"], |_| packet.clone()).unwrap();
    assert_eq!(rc, 2);
    assert_eq!(out["audit"]["records"][0]["status"], "NoWorker");
    let (rc, out) = replay(
        GUARD,
        &approved,
        &["--worker", "not-a-worker", "bad", "proof"],
        |_| packet.clone(),
    )
    .unwrap();
    assert_eq!(rc, 2);
    assert_eq!(out["audit"]["records"][0]["status"]["Refused"], "WorkerPin");
    assert_eq!(out["audit"]["guard_accepted"], 0);
}

#[test]
fn counterexample_checks_both_approvals_before_the_original_witness() {
    use verum_source_proof::guard_intent::plan::difference::affine::conditional::{
        Scope::All, Split,
    };
    // Five declarations, seven streams and repeated components with distinct
    // source addresses. A neighboring successful proof cannot approve this row.
    let triple = INT.replace("result >= 0", "result >= 0 && result >= 0");
    let guard = GUARD.replace(
        "    ensures (!enabled) -> !result",
        &"    ensures (!enabled) -> !result\n".repeat(3),
    );
    let split = r#"@verify(formal)
fn extend(now: Int, expiry: Int, ttl: Int) -> Int
    requires ttl >= 1
    ensures (now < expiry) -> result == now + ttl
    ensures !(now < expiry) -> result == expiry
{ if now <= expiry { now + ttl } else { expiry } }
"#;
    let src = format!(
        "{}\n{}\n{guard}\n{split}\n{INT}",
        triple.replace("unchanged", "first_count"),
        triple.replace("unchanged", "next_count")
    );
    let targets = approve(
        &src,
        &[
            "first_count=symbolic-int",
            "next_count=symbolic-int",
            "permit=guard-replay",
            "extend=affine-split",
            "unchanged=symbolic-int",
        ],
    );
    let t = sha256(&targets);
    let file = FilePlan::prepare(&src, Scope::WholeFile).unwrap();
    let whole = sha256(&line(&file).unwrap());
    let single = FilePlan::prepare(&src, Scope::Only(&["extend"])).unwrap();
    let s = single.selections().next().unwrap();
    let plan_pin = sha256(&line(s.plan()).unwrap());
    let goal = Split::from_selection(s, All)
        .unwrap()
        .violation(1, Arm::Then)
        .unwrap()
        .statement(&plan_pin)
        .unwrap()
        .into_bytes();
    let g = sha256(&goal);
    let input = |n: &str| {
        line(&packet::Packet {
            goal_sha256: g.as_str().into(),
            inputs: List::from(&[10, 10, 2][..]),
            result: n.into(),
        })
        .unwrap()
    };
    let args: [&str; 10] = [
        "--counterexample",
        "targets",
        &t,
        &whole,
        "5",
        "1",
        "Then",
        "goal",
        &g,
        "witness",
    ];
    let call = |source: &str, argv: &[&str], proof: verum_common::Maybe<List<u8>>| {
        run(source, argv, |name| match name {
            "targets" => Ok(targets.clone()),
            "goal" => Ok(goal.clone()),
            "witness" => Ok(proof.clone().expect("premature witness read")),
            _ => panic!("unexpected file"),
        })
    };
    let (rc, bytes) = call(&src, &args, Some(input("12"))).unwrap();
    assert_eq!(rc, 1);
    let out = value(&bytes);
    assert_eq!(out["outcome"], "confirmed_counterexample");
    assert_eq!(out["targets_sha256"], t);
    let report = &out["terminal"];
    assert_eq!(report["file_plan_sha256"], whole);
    assert_eq!(report["targets"], value(&targets)["targets"]);
    assert_eq!(report["counterexample"]["goal_sha256"], g);
    assert_eq!(report["counterexample"]["checked"]["result"], "12");
    let rows = report["components"].as_array().unwrap();
    assert_eq!(rows.len(), 13);
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row["file_ordinal"], i);
        assert_eq!(
            row["state"],
            if i == 10 {
                "Counterexample"
            } else {
                "Unchecked"
            }
        );
    }
    assert_eq!(rows[10]["stream"], 5);
    assert_eq!(rows[10]["local_ordinal"], 1);
    for (pos, change, code) in [
        (2, "bad", "approval_sha256"),
        (3, "bad", "file_plan_mismatch"),
        (4, "0", "wrong_client"),
        (5, "01", "invalid_index"),
        (6, "Else", "wrong_query"),
        (8, "bad", "goal_sha256"),
        (9, "-", "missing_witness"),
    ] {
        let mut other = args;
        other[pos] = change;
        assert_eq!(call(&src, &other, None).unwrap_err(), code);
    }
    let mut other = args;
    other[5] = "0";
    other[6] = "Else";
    assert_eq!(call(&src, &other, None).unwrap_err(), "goal_mismatch");
    let narrow = src.replace("ttl >= 1", "ttl >= 1 && now != expiry");
    assert_eq!(
        call(&narrow, &args, None).unwrap_err(),
        "file_plan_mismatch"
    );
    assert_eq!(
        call(&src, &args, Some(List::new())).unwrap_err(),
        "missing_witness"
    );
    assert_eq!(
        call(&src, &args, Some(input("10"))).unwrap_err(),
        "wrong_result"
    );
    assert_eq!(
        call(&src, &args, Some(bytes)).unwrap_err(),
        "malformed_witness"
    );
}
