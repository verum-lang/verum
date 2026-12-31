//! The two names below are whole decisions. The literal signal "null" is
//! measurable, while a JSON null forecast cannot justify choosing that probe.
use super::*;

fn approved() -> Value {
    json!({
        "profile":PROFILE, "checker":checker_identity().to_hex().as_str(), "coverage":"closed",
        "goal":{"scope":"manifest/1","session":"trial","budget":3,
            "probes":[{"id":"a","cost":1,"available":true},{"id":"b","cost":2,"available":true}],
            "worlds":[
                {"id":"w0","decision":"answer@10","predictions":["x","null"]},
                {"id":"w1","decision":"answer@14","predictions":["y",""]}
            ]}
    })
}

fn raw(value: &Value) -> Box<[u8]> {
    serde_json::to_vec(value).unwrap().into_boxed_slice()
}

fn digest(bytes: &[u8]) -> Name {
    blake3::hash(bytes).to_hex().to_string().into_boxed_str()
}

fn propose(a: &Value) -> Value {
    let x = json!({"kind":"decide","decision":"answer@10","worlds":["w0"]});
    let y = json!({"kind":"decide","decision":"answer@14","worlds":["w1"]});
    json!({"approval_blake3":digest(&raw(a)),"input":a["goal"],"worst_cost":3,"nodes":[
        {"kind":"ask","probe":0,"cost":1,"branches":[["x",1],["y",2]],"absent":3},
        x,y,
        {"kind":"ask","probe":1,"cost":2,"branches":[["null",4],["",5]],"absent":null},
        x,y
    ]})
}

fn check(a: &Value, e: &Value, reason: Option<&str>) -> Value {
    let (approval, proof) = (raw(a), raw(e));
    let pin = digest(&approval);
    let (exit, r) = process(Ok(approval.as_ref()), &pin, proof.as_ref());
    assert_eq!(r["reason"], json!(reason), "{r}");
    assert_eq!(r["approval_blake3"], json!(pin));
    assert_eq!(exit, u8::from(reason.is_some()));
    assert_eq!(
        r["outcome"],
        if exit == 0 {
            "finite_one_loss"
        } else {
            "unknown"
        }
    );
    if !r["evidence_blake3"].is_null() {
        assert_eq!(r["evidence_blake3"], json!(digest(&proof)));
    }
    r
}

#[test]
fn loss_remains_chargeable_and_every_world_stays_live() {
    let a = approved();
    let e = propose(&a);
    let reply = check(&a, &e, None);
    assert_eq!(reply["evidence_blake3"], json!(digest(&raw(&e))));
    assert_eq!(reply["histories"], 4);
    assert_eq!(reply["worst_cost"], "3");
    assert_eq!(reply["nodes"], 6);
    for (path, change, reason, node) in [
        ("/nodes/0/absent", Value::Null, "loss_coverage", 0),
        ("/nodes/3/absent", json!(4), "loss_coverage", 3),
        (
            "/nodes/3/branches",
            json!([["null", 4]]),
            "branch_coverage",
            3,
        ),
        ("/nodes/3/probe", json!(0), "repeated_probe", 3),
        ("/nodes/0/cost", json!(0), "price_mismatch", 0),
        ("/nodes/3/branches/0/1", json!(3), "invalid_tree", 3),
        ("/nodes/4/decision", json!("answer@14"), "wrong_decision", 4),
    ] {
        let mut forged = e.clone();
        *forged.pointer_mut(path).unwrap() = change;
        assert_eq!(
            check(&a, &forged, Some(reason))["site"],
            json!({"node":node})
        );
    }
    let mut forged = e.clone();
    forged["worst_cost"] = json!(2);
    check(&a, &forged, Some("worst_cost_mismatch"));
    for (path, change, reason) in [
        ("/goal/budget", json!(2), "over_budget"),
        (
            "/goal/probes/1/available",
            json!(false),
            "unavailable_probe",
        ),
        (
            "/goal/worlds/0/predictions/1",
            Value::Null,
            "unknown_forecast",
        ),
    ] {
        let mut revised = a.clone();
        *revised.pointer_mut(path).unwrap() = change;
        let r = check(&revised, &propose(&revised), Some(reason));
        assert_eq!(r["site"]["node"], 3);
        if reason == "unknown_forecast" {
            assert_eq!(r["site"]["world"], 0);
        }
    }
}

#[test]
fn receiver_binds_approval_and_input_before_success() {
    let a = approved();
    let e = propose(&a);
    for (key, change, reason) in [
        ("coverage", "open", "open"),
        ("coverage", "universal", "unsupported"),
        ("profile", "no-loss", "profile_mismatch"),
        ("checker", "other", "checker_mismatch"),
    ] {
        let mut changed = a.clone();
        changed[key] = json!(change);
        assert!(check(&changed, &e, Some(reason))["evidence_blake3"].is_null());
    }
    let mut uncertain = a.clone();
    uncertain["goal"]["probes"][0]["available"] = Value::Null;
    check(&uncertain, &propose(&uncertain), Some("open"));
    for path in [
        "/input/scope",
        "/input/session",
        "/input/worlds/0/id",
        "/approval_blake3",
    ] {
        let mut changed = e.clone();
        *changed.pointer_mut(path).unwrap() = json!("other");
        check(&a, &changed, Some("input_mismatch"));
    }
    let mut changed = e.clone();
    changed["nodes"][3]
        .as_object_mut()
        .unwrap()
        .remove("absent");
    check(&a, &changed, Some("malformed"));
    let mut changed = e.clone();
    changed["nodes"][1]["extra"] = json!(1);
    check(&a, &changed, Some("malformed"));
    let data = raw(&a);
    let pin = digest(&data);
    let (exit, r) = process(Ok(data.as_ref()), "wrong", io::empty());
    assert_eq!(exit, 1);
    assert_eq!(r["reason"], "approval_mismatch");
    assert!(r["evidence_blake3"].is_null());
    let dup = e
        .to_string()
        .replacen(r#""cost":1"#, r#""cost":1,"c\u006fst":1"#, 1);
    let (_, r) = process(Ok(data.as_ref()), &pin, dup.as_bytes());
    assert_eq!(r["reason"], "malformed");
    for evidence in [true, false] {
        let huge = io::repeat(b' ').take(MAX_BYTES as u64 + 1);
        let (exit, r) = if evidence {
            process(Ok(data.as_ref()), &pin, huge)
        } else {
            process(Ok(huge), &pin, io::empty())
        };
        assert_eq!(exit, 1);
        assert_eq!(r["reason"], "resource_exhausted");
        assert!(r["evidence_blake3"].is_null());
    }
    let mut huge = a.clone();
    huge["goal"]["worlds"] =
        Value::Array(std::iter::repeat_n(a["goal"]["worlds"][0].clone(), 129).collect());
    assert!(check(&huge, &e, Some("resource_exhausted"))["evidence_blake3"].is_null());
}
