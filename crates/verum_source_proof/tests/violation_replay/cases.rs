use super::*;
use verum_source_proof::guard_intent::plan::build_integer;

const SOURCE: &str = r#"@verify(formal)
fn extend(enabled: Bool, now: Int, expires_at: Int, ttl: Int) -> Int
    requires now >= 0 && ttl >= 1
    ensures (enabled && now < expires_at) -> result == now + ttl
    ensures !(enabled && now < expires_at) -> result == expires_at
{
    if enabled && now <= expires_at { now + ttl } else { expires_at }
}
"#;

fn plan_pin(src: &str) -> Text {
    sha256(
        line(&build_integer(src, "extend").unwrap())
            .unwrap()
            .as_slice(),
    )
    .into()
}
fn goal(src: &str) -> List<u8> {
    run(
        &["--goal", "extend", plan_pin(src).as_str(), "1", "Then"],
        src,
        |_| panic!("goal opened a packet"),
    )
    .unwrap()
}
fn packet(claim: &[u8], args: &[i64], answer: &str) -> List<u8> {
    line(&Packet {
        goal_sha256: sha256(claim).into(),
        inputs: List::from(args),
        result: answer.into(),
    })
    .unwrap()
}
fn replay(src: &str, approved: &List<u8>, witness: &List<u8>) -> Result<Value> {
    let bytes = run(
        &["--replay", "target", &sha256(approved.as_slice()), "proof"],
        src,
        |path| match path {
            "target" => Ok(approved.clone()),
            "proof" => Ok(witness.clone()),
            _ => panic!(),
        },
    )?;
    Ok(serde_json::from_slice(bytes.as_slice()).unwrap())
}

#[test]
fn explicit_counterexample_and_addressed_no_credit() {
    let g = goal(SOURCE);
    let approved: Value = serde_json::from_slice(g.as_slice()).unwrap();
    assert_eq!(approved["stage"], "goal");
    assert!(approved.get("outcome").is_none());
    assert_eq!(approved["query"], json!({"Inactive":"Then"}));
    assert_eq!(approved["goal"]["profile"], PROFILE);
    assert_eq!(approved["goal"]["scope"], "All");
    let edge = packet(&g, &[1, 10, 10, 2], "12");
    let checked = replay(SOURCE, &g, &edge).unwrap();
    assert_eq!(checked["outcome"], "Counterexample");
    assert_eq!(checked["checked"]["goal"], approved["goal"]);
    assert_eq!(checked["checked"]["result"], "12");
    assert_eq!(checked["checked"]["inputs"], json!([1, 10, 10, 2]));
    assert_eq!(checked["witness_sha256"], sha256(edge.as_slice()));
    for (args, result, code) in [
        (&[1, 10, 10, 2][..], "10", "wrong_result"),
        (&[1, 10, 10][..], "12", "arity"),
        (&[2, 10, 10, 2][..], "12", "invalid_bool"),
        (&[1, 10, 10, 0][..], "10", "outside_domain"),
        (&[1, 11, 10, 2][..], "10", "wrong_arm"),
        (&[1, 9, 10, 2][..], "11", "not_violated"),
        (&[1, 10, 10, 2][..], "012", "invalid_result"),
    ] {
        let err = replay(SOURCE, &g, &packet(&g, args, result)).unwrap_err();
        assert_eq!(err["code"], code);
        assert_eq!(err["reason"], code);
        assert_eq!(err["outcome"], "unknown");
        let a = &err["address"];
        assert_eq!(a["ordinal"], 1);
        assert_eq!(a["slot"], 1);
        assert_eq!(a["component"], 0);
        assert_eq!(a["arm"], "Then");
        assert_eq!(a["id"], approved["goal"]["selector"]["id"]);
        match code {
            "invalid_bool" => assert_eq!(a["parameter"], 0),
            "outside_domain" => assert_eq!(a["requires"], 0),
            "wrong_arm" => assert_eq!(err["actual_arm"], "Else"),
            _ => {}
        }
    }
}

#[test]
fn exact_approval_before_reading_a_witness() {
    let g = goal(SOURCE);
    let reject = |src: &str, approved: &[u8], pin: &str| {
        run(&["--replay", "target", pin, "proof"], src, |path| {
            assert_eq!(path, "target", "opened evidence under an unapproved goal");
            Ok(List::from(approved))
        })
        .unwrap_err()
    };
    let narrow = SOURCE.replace("ttl >= 1", "ttl >= 1 && now != expires_at");
    assert_eq!(reject(SOURCE, &g, "bad")["code"], "goal_sha256");
    assert_eq!(reject(&narrow, &g, &sha256(&g))["code"], "plan_mismatch");
    let raw = std::str::from_utf8(&g).unwrap();
    for (old, new) in [
        ("\"scope\":\"All\"", "\"scope\":\"Point\""),
        ("\"component\":0", "\"component\":1"),
        (PROFILE, "other-profile"),
    ] {
        let bad = raw.replacen(old, new, 1);
        assert_ne!(bad, raw);
        assert_eq!(
            reject(SOURCE, bad.as_bytes(), &sha256(bad.as_bytes()))["code"],
            "goal_mismatch"
        );
    }
    let restricted = goal(&narrow);
    assert_eq!(
        replay(&narrow, &restricted, &packet(&g, &[1, 10, 10, 2], "12")).unwrap_err()["code"],
        "target_mismatch"
    );
    assert_eq!(
        replay(
            &narrow,
            &restricted,
            &packet(&restricted, &[1, 10, 10, 2], "12")
        )
        .unwrap_err()["code"],
        "outside_domain"
    );
    let wrong = run(
        &["--goal", "extend", plan_pin(SOURCE).as_str(), "1", "Else"],
        SOURCE,
        |_| panic!(),
    )
    .unwrap_err();
    assert_eq!(wrong["code"], "wrong_query");
    assert_eq!(wrong["address"]["arm"], "Else");
}

#[test]
fn canonical_single_record_only() {
    let g = goal(SOURCE);
    let good = packet(&g, &[1, 10, 10, 2], "12");
    let raw = std::str::from_utf8(&good).unwrap();
    for (bad, code) in [
        (raw.trim_end().to_owned(), "truncated_packet"),
        (format!("{raw}{raw}"), "malformed_witness"),
        (
            raw.replace("\"result\":", "\"result\":\"12\",\"result\":"),
            "malformed_witness",
        ),
        (
            raw.replace("\"result\":", "\"receipt\":true,\"result\":"),
            "malformed_witness",
        ),
        (
            raw.replace("\"inputs\":", "\"inputs\": "),
            "noncanonical_witness",
        ),
        (raw.replace("[1,10", "[true,10"), "malformed_witness"),
        (raw.replace("\"12\"", "12"), "malformed_witness"),
    ] {
        assert_ne!(bad, raw);
        assert_eq!(
            replay(SOURCE, &g, &List::from(bad.as_bytes())).unwrap_err()["code"],
            code
        );
    }
    assert_eq!(bounded(io::repeat(b' ')).unwrap_err()["code"], "byte_limit");
}
