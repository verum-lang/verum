//! Invoke the real client with separately supplied pins, table, tree and log.
use super::*;

fn raw(v: &Value) -> Box<[u8]> {
    serde_json::to_vec(v).unwrap().into_boxed_slice()
}

fn digest(v: &Value) -> Name {
    blake3::hash(&raw(v)).to_hex().to_string().into_boxed_str()
}

fn mask_of(value: u128) -> Value {
    json!(format!("{value:032x}"))
}

fn approval() -> Value {
    // Two fine keys have identical form and slot. A fixed frame alone
    // cannot witness that their distinct contexts agree.
    json!({
        "profile":PROFILE,"checker":checker_identity().to_hex().as_str(),"coverage":"closed",
        "goal":{"scope":"manifest@17","session":"trial","budget":3,
            "probes":[{"id":"a","cost":1,"available":true},{"id":"b","cost":2,"available":true}],
            "worlds":[
                {"id":"w0","decision":"left","predictions":["x","null"]},
                {"id":"w1","decision":"right","predictions":["y","z"]}
            ]},
        "inventory":{"frames":["f","g"],"keys":[
            {"form":"copy","slot":9,"context":"alpha","frame":0},
            {"form":"copy","slot":9,"context":"beta","frame":0},
            {"form":"copy","slot":11,"context":"gamma","frame":1}],
            "readers":[
                {"id":"r0","kind":"fine","menus":[mask_of(6),mask_of(6)]},
                {"id":"r1","kind":"fine","menus":[mask_of(5),mask_of(5)]},
                {"id":"r2","kind":"fixed","menus":[mask_of(2),mask_of(2)]}
            ]}
    })
}

fn tree(a: &Value) -> Value {
    let x = json!({"kind":"decide","decision":"left","worlds":["w0"]});
    let y = json!({"kind":"decide","decision":"right","worlds":["w1"]});
    json!({"approval_blake3":digest(a),"input":a["goal"],"inventory":a["inventory"],"worst_cost":3,"nodes":[
        {"kind":"ask","probe":0,"cost":1,"branches":[["x",1],["y",2]],"absent":3},
        x,y,
        {"kind":"ask","probe":1,"cost":2,"branches":[["null",4],["z",5]],"absent":null},
        x,y
    ]})
}

fn plan(a: &Value, t: &Value) -> Value {
    let bytes = raw(t);
    let (rc, r) = process(
        Ok(raw(a).as_ref()),
        &digest(a),
        || Ok(bytes.as_ref()),
        None,
        io::empty(),
    );
    assert_eq!(rc, u8::from(r["outcome"] != "checked_plan"));
    assert_eq!(r["journal"], "not_reached");
    r
}

fn play(a: &Value, t: &Value, p: &Value, journal_pin: &str, j: impl Read) -> Value {
    let bytes = raw(t);
    let tree_pin = digest(t);
    let pins = (
        tree_pin.as_ref(),
        p["plan_blake3"].as_str().unwrap(),
        "w0",
        journal_pin,
    );
    let (rc, r) = process(
        Ok(raw(a).as_ref()),
        &digest(a),
        || Ok(bytes.as_ref()),
        Some(pins),
        j,
    );
    assert_eq!(rc, u8::from(r["outcome"] != "determined"));
    r
}

#[test]
fn frame_and_strategy_gates_are_distinct_and_check_the_loss_branch() {
    let a = approval();
    let mut t = tree(&a);
    let p = plan(&a, &t);
    assert_eq!(p["frames"], "not_excluded");
    assert_eq!(p["support"][1]["keys"], mask_of(4));
    assert_eq!(p["tree"], "checked");
    t["inventory"]["readers"].as_array_mut().unwrap().pop();
    assert_eq!(plan(&a, &t)["reason"], "inventory_mismatch");
    let mut t = tree(&a);
    t["inventory"]["keys"][2]["frame"] = json!(0);
    assert_eq!(plan(&a, &t)["reason"], "inventory_mismatch");
    let mut t = tree(&a);
    t["nodes"][3]["cost"] = json!(1);
    let r = plan(&a, &t);
    assert_eq!(r["frames"], "not_excluded");
    assert_eq!(r["reason"], "price_mismatch");
    assert_eq!(r["site"]["node"], 3);
    for (key, value, reason) in [
        ("/inventory/keys/2/frame", Value::Null, "missing_projection"),
        ("/inventory/readers/1/menus/1", Value::Null, "open"),
        ("/inventory/readers/2/menus/1", mask_of(1), "no_common_key"),
        ("/inventory/readers/2/menus/1", mask_of(4), "invalid_scope"),
        (
            "/goal/worlds/0/predictions/1",
            Value::Null,
            "unknown_forecast",
        ),
    ] {
        let mut b = a.clone();
        *b.pointer_mut(key).unwrap() = value;
        let r = plan(&b, &tree(&b));
        assert_eq!(r["outcome"], "unknown");
        assert_eq!(r["reason"], reason);
        if reason == "no_common_key" {
            assert_eq!(r["frames"], "incompatible");
            assert_eq!(r["tree"], "not_reached");
            assert_eq!(r["site"], json!({"node":3,"probe":1,"first_empty":2}));
        }
    }
}

#[test]
fn pending_prefix_and_paid_loss_are_separate_from_a_null_prediction() {
    let a = approval();
    let t = tree(&a);
    let p = plan(&a, &t);
    let mut log = json!({"approval_blake3":digest(&a),"tree_blake3":digest(&t),
         "plan_blake3":p["plan_blake3"],"world":"w0","entries":[]});
    let replay = |j: &Value| play(&a, &t, &p, &digest(j), raw(j).as_ref());
    let start = replay(&log);
    assert_eq!(start["journal"], "pending");
    assert_eq!(start["spent"], "0");
    assert_eq!(start["next"]["probe"], "a");
    assert!(start["next"].get("world").is_none());
    log["entries"] = json!([start["next"]]);
    assert_eq!(replay(&log)["reason"], "malformed");
    log["entries"][0]["observed"] = Value::Null;
    let paid = replay(&log);
    assert_eq!(paid["journal"], "pending");
    assert_eq!(paid["loss_used"], true);
    assert_eq!(paid["spent"], "1");
    assert_eq!(paid["live"], mask_of(3));
    assert_eq!(paid["next"]["probe"], "b");
    assert_eq!(paid["journal_comparison"], "matched");

    // Both prefixes are legal in the same world and cost the same.
    // A last-turn loss cannot be replaced by the forecast or vice versa.
    let mut delivered = log.clone();
    delivered["entries"][0]["observed"] = json!("x");
    let finish = replay(&delivered);
    assert_eq!(finish["outcome"], "determined");
    assert_eq!(finish["spent"], paid["spent"]);
    for (saved, other) in [(&log, &delivered), (&delivered, &log)] {
        let rejected = play(&a, &t, &p, &digest(saved), raw(other).as_ref());
        assert_eq!(rejected["reason"], "journal_mismatch");
        assert_eq!(rejected["journal"], "unknown");
        assert_eq!(rejected["journal_comparison"], "mismatch");
        assert_eq!(rejected["journal_blake3"], json!(digest(other)));
        assert!(rejected.get("spent").is_none());
        assert!(rejected.get("decision").is_none());
    }
    log["entries"]
        .as_array_mut()
        .unwrap()
        .push(paid["next"].clone());
    log["entries"][1]["observed"] = json!("null");
    let done = replay(&log);
    assert_eq!(done["decision"], "left");
    assert_eq!(done["spent"], "3");
    assert_eq!(done["remaining"], "0");
    for (key, value, reason, spent) in [
        ("/world", json!("w1"), "world_mismatch", "0"),
        ("/entries/1/cost", json!(1), "price_mismatch", "1"),
        ("/entries/1/observed", Value::Null, "loss_exceeded", "3"),
        (
            "/entries/1/observed",
            json!("z"),
            "observation_mismatch",
            "3",
        ),
        (
            "/entries/1/plan_blake3",
            json!(digest(&a)),
            "offer_plan_mismatch",
            "1",
        ),
    ] {
        let mut other = log.clone();
        *other.pointer_mut(key).unwrap() = value;
        let r = replay(&other);
        assert_eq!(r["reason"], reason);
        assert_eq!(r["spent"], spent);
        assert_eq!(r["journal"], "unknown");
    }
    let mut long = log;
    long["entries"] = Value::Array((0..130).map(|_| long["entries"][0].clone()).collect());
    assert_eq!(replay(&long)["reason"], "resource_exhausted");
    assert_eq!(
        play(&a, &t, &p, &digest(&a), io::repeat(0))["reason"],
        "resource_exhausted"
    );
}

struct Unread;
impl Read for Unread {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
        panic!("read before admission")
    }
}

#[test]
fn equal_cost_rename_and_unvisited_subtree_are_bound_before_journal_read() {
    let a = approval();
    let t = tree(&a);
    let p = plan(&a, &t);
    let (_, bad) = process(
        Ok(raw(&a).as_ref()),
        &digest(&t),
        || Ok(Unread),
        None,
        Unread,
    );
    assert_eq!(bad["reason"], "approval_mismatch");
    let raw_tree = raw(&t);
    let (_, bad) = process(
        Ok(raw(&a).as_ref()),
        &digest(&a),
        || Ok(raw_tree.as_ref()),
        Some((
            &digest(&a),
            p["plan_blake3"].as_str().unwrap(),
            "w0",
            &digest(&a),
        )),
        Unread,
    );
    assert_eq!(bad["reason"], "tree_mismatch");

    let mut renamed = a.clone();
    renamed["goal"]["probes"][1]["id"] = json!("renamed");
    let mut reordered = t.clone();
    reordered["nodes"][3]["branches"]
        .as_array_mut()
        .unwrap()
        .reverse();
    for (x, y) in [(&renamed, tree(&renamed)), (&a, reordered)] {
        let other = plan(x, &y);
        assert_eq!(other["tree"], "checked");
        assert_eq!(other["worst_cost"], p["worst_cost"]);
        assert_ne!(other["plan_blake3"], p["plan_blake3"]);
        let rejected = play(x, &y, &p, &digest(&a), Unread);
        assert_eq!(rejected["reason"], "plan_mismatch");
        assert!(rejected["journal_blake3"].is_null());
        assert_eq!(rejected["journal_comparison"], "not_reached");
    }
}

#[test]
fn fixed_only_inventory_reports_missing_authority_before_any_charge() {
    let mut a = approval();
    a["inventory"] = json!({
        "frames":["X"], "keys":[],
        "readers":[{"id":"r","kind":"fixed","menus":[mask_of(1),mask_of(1)]}]
    });
    let rejected = |input: &Value, reason: &str, site: Value| {
        let t = tree(input);
        let pin = digest(input);
        let result = play(input, &t, &json!({"plan_blake3":pin}), &pin, Unread);
        assert_eq!(result["outcome"], "unknown");
        assert_eq!(result["reason"], reason);
        assert_eq!(result["site"], site);
        assert_eq!(result["tree"], "not_reached");
        assert_eq!(result["journal_comparison"], "not_reached");
        assert!(result.get("spent").is_none());
    };
    rejected(&a, "missing_fine_keys", Value::Null);
    a["inventory"]["keys"] = json!([
        {"form":"copy","slot":7,"context":"a","frame":0},
        {"form":"copy","slot":7,"context":"b","frame":null}
    ]);
    rejected(&a, "missing_projection", json!({"key":1}));
    // Omission is a malformed envelope, unlike an explicit unknown projection.
    let mut missing = a.clone();
    missing["inventory"]["keys"][1]
        .as_object_mut()
        .unwrap()
        .remove("frame");
    rejected(&missing, "malformed", Value::Null);
    a["inventory"]["keys"][1]["frame"] = json!(1);
    rejected(&a, "invalid_scope", Value::Null);
    a["inventory"]["keys"][1]["frame"] = json!(0);
    assert_eq!(plan(&a, &tree(&a))["support"][0]["keys"], mask_of(3));
    a["inventory"]["readers"][0]["menus"][0] = Value::Null;
    rejected(&a, "open", Value::Null);
    a["inventory"]["readers"][0]["menus"][0] = mask_of(0);
    rejected(
        &a,
        "no_common_key",
        json!({"node":0,"probe":0,"first_empty":0}),
    );
}
