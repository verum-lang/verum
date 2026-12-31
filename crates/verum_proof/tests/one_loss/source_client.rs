//! Black-box frame order with independently retained source and address pins.
use super::*;

fn raw(v: &Value) -> Box<[u8]> {
    serde_json::to_vec(v).unwrap().into_boxed_slice()
}
fn digest(v: &Value) -> Name {
    blake3::hash(&raw(v)).to_hex().to_string().into_boxed_str()
}

struct Trial {
    binding: Value,
    approval: Value,
    tree: Value,
    journal: Value,
    source: &'static [u8],
    evidence: Value,
}

fn trial(len: usize) -> Trial {
    let l = r#"["lena"]"#;
    let n = r#"["nina"]"#;
    let x = json!({"kind":"decide","decision":"yes","worlds":["u"]});
    let y = json!({"kind":"decide","decision":"no","worlds":["v"]});
    let approval = json!({
        "profile":EXECUTION,"checker":execution_identity().to_hex().as_str(),"coverage":"closed",
        "goal":{"scope":"record/revision","session":"trial","budget":3,
            "probes":[{"id":"p","cost":1,"available":true},{"id":"q","cost":2,"available":true}],
            "worlds":[
                {"id":"u","decision":"yes","predictions":[l,l]},
                {"id":"v","decision":"no","predictions":[n,n]}
            ]},
        "inventory":{"frames":["X"],"keys":[{"form":"one","slot":1,"context":"alpha","frame":0}],
            "readers":[{"id":"r","kind":"fixed","menus":[format!("{:032x}",1),format!("{:032x}",1)]}]}
    });
    let tree = json!({"approval_blake3":digest(&approval),"input":approval["goal"],
    "inventory":approval["inventory"],"worst_cost":3,"nodes":[
        {"kind":"ask","probe":0,"cost":1,"branches":[[l,1],[n,2]],"absent":3},
        x,y,
        {"kind":"ask","probe":1,"cost":2,"branches":[[l,4],[n,5]],"absent":null},
        x,y
    ]});
    // Approve the actual typed policy before constructing any journal.
    let probes = [
        Probe {
            id: "p",
            cost: 1,
            available: Some(true),
        },
        Probe {
            id: "q",
            cost: 2,
            available: Some(true),
        },
    ];
    let worlds = [
        World {
            id: "u",
            decision: "yes",
            predictions: &[Some(l), Some(l)],
        },
        World {
            id: "v",
            decision: "no",
            predictions: &[Some(n), Some(n)],
        },
    ];
    let input = Input {
        scope: "record/revision",
        session: "trial",
        budget: 3,
        probes: &probes,
        worlds: &worlds,
    };
    let u = Node::Decide {
        decision: "yes",
        worlds: &["u"],
    };
    let v = Node::Decide {
        decision: "no",
        worlds: &["v"],
    };
    let nodes = [
        Node::Ask {
            probe: 0,
            cost: 1,
            branches: &[(l, 1), (n, 2)],
            absent: Some(3),
        },
        u,
        v,
        Node::Ask {
            probe: 1,
            cost: 2,
            branches: &[(l, 4), (n, 5)],
            absent: None,
        },
        u,
        v,
    ];
    let checked = one_loss::replay(
        one_loss::Goal::Closed(input),
        &one_loss::Evidence {
            input,
            nodes: &nodes,
            worst_cost: 3,
        },
    )
    .unwrap();
    let p = blake3::Hash::from_bytes(execution::plan_digest(&checked)).to_hex();
    let p = p.as_str();
    let source = b"Lena:LENA";
    let places = [
        json!({"kind":"loss"}),
        json!({"kind":"reply","start":0,"end":4}),
    ];
    let entries = [
        json!({"plan_blake3":p,"node":0,"probe":"p","cost":1,"observed":null}),
        json!({"plan_blake3":p,"node":3,"probe":"q","cost":2,"observed":l}),
    ];
    let journal = json!({"approval_blake3":digest(&approval),"tree_blake3":digest(&tree),
        "plan_blake3":p,"world":"u","entries":&entries[..len]});
    let binding = json!({"profile":PROFILE,"checker":checker_identity().to_hex().as_str(),
        "approval_blake3":digest(&approval),"tree_blake3":digest(&tree),
        "plan_blake3":p,"world":"u","journal_blake3":digest(&journal),
        "source_blake3":blake3::hash(source).to_hex().as_str(),
        "rule":source::RULE,"locations":&places[..len]});
    let evidence = json!({"rule":source::RULE,"locations":&places[..len]});
    Trial {
        binding,
        approval,
        tree,
        journal,
        source,
        evidence,
    }
}

impl Trial {
    fn review(&self) -> Value {
        let a = raw(&self.approval);
        let t = raw(&self.tree);
        let j = raw(&self.journal);
        let (rc, reply) = process(
            Ok(raw(&self.binding).as_ref()),
            &digest(&self.binding),
            |part| {
                Ok(match part {
                    Part::Approval => a.as_ref(),
                    Part::Tree => t.as_ref(),
                    Part::Journal => j.as_ref(),
                    Part::Source => self.source,
                })
            },
            raw(&self.evidence).as_ref(),
        );
        assert_eq!(rc, u8::from(reply["outcome"] != "determined"));
        reply
    }
    fn refused(&self, reason: &str) -> Value {
        let r = self.review();
        assert_eq!(r["reason"], reason, "{r}");
        assert_eq!(r["outcome"], "unknown");
        for field in [
            "decision",
            "next",
            "spent",
            "remaining",
            "live",
            "used",
            "loss_used",
        ] {
            assert!(r.get(field).is_none(), "{r}");
        }
        r
    }
}

#[test]
fn pending_offer_missing_event_and_paid_loss_are_distinct() {
    let empty = trial(0).review();
    assert_eq!(empty["execution"], "pending");
    assert_eq!(empty["spent"], "0");
    assert_eq!(empty["loss_used"], false);
    assert_eq!(empty["next"]["probe"], "p");
    let paid = trial(1).review();
    assert_eq!(paid["execution"], "pending");
    assert_eq!(paid["spent"], "1");
    assert_eq!(paid["loss_used"], true);
    assert_eq!(paid["next"]["probe"], "q");
    let done = trial(2).review();
    assert_eq!(done["projection"], "checked");
    assert_eq!(done["execution"], "determined");
    assert_eq!(done["decision"], "yes");
    assert_eq!(done["spent"], "3");
    let mut missing = trial(1);
    missing.journal["entries"][0]
        .as_object_mut()
        .unwrap()
        .remove("observed");
    missing.binding["journal_blake3"] = json!(digest(&missing.journal));
    assert_eq!(missing.refused("malformed")["execution"], "not_reached");
    let mut incomplete = trial(1);
    incomplete.evidence["locations"] = json!([]);
    assert_eq!(incomplete.refused("coverage")["execution"], "not_reached");
}

#[test]
fn same_signal_cannot_move_or_rewrite_an_approved_source() {
    let mut t = trial(2);
    t.source = b"LENA:LENA";
    let r = t.refused("source_mismatch");
    assert_eq!(r["projection"], "unknown");
    assert_eq!(r["execution"], "not_reached");
    t.source = b"Lena:LENA";
    t.evidence["locations"][1] = json!({"kind":"reply","start":5,"end":9});
    let moved = t.refused("location_mismatch");
    assert_eq!(moved["site"]["turn"], 1);
    assert_eq!(moved["execution"], "not_reached");
    t.binding["locations"] = t.evidence["locations"].clone();
    assert_eq!(t.review()["decision"], "yes");
}

#[test]
fn unsupported_and_wrong_prediction_leave_no_settlement() {
    let mut t = trial(2);
    t.evidence["rule"] = json!("other");
    t.refused("rule_mismatch");
    t.binding["rule"] = json!("other");
    assert_eq!(t.refused("unsupported_rule")["execution"], "not_reached");
    let mut t = trial(2);
    t.journal["entries"][1]["observed"] = json!(r#"["nina"]"#);
    t.refused("journal_mismatch");
    t.binding["journal_blake3"] = json!(digest(&t.journal));
    t.refused("projection_mismatch");
    t.source = b"Nina:LENA";
    t.binding["source_blake3"] = json!(blake3::hash(t.source).to_hex().as_str());
    let r = t.refused("observation_mismatch");
    assert_eq!(r["projection"], "checked");
    assert_eq!(r["execution"], "unknown");
}

#[test]
fn approval_precedes_opening_any_input_and_pins_all_fields() {
    let mut t = trial(2);
    let pin = digest(&t.binding);
    t.binding["locations"][1]["end"] = json!(3);
    let (rc, r) = process(
        Ok(raw(&t.binding).as_ref()),
        &pin,
        |_| -> io::Result<io::Empty> { panic!("opened input before approval") },
        io::empty(),
    );
    assert_eq!(rc, 1);
    assert_eq!(r["reason"], "bindings_mismatch");
    assert_eq!(r["execution"], "not_reached");
    for (key, reason) in [
        ("approval_blake3", "approval_mismatch"),
        ("tree_blake3", "tree_mismatch"),
        ("plan_blake3", "plan_mismatch"),
        ("world", "world_mismatch"),
        ("journal_blake3", "journal_mismatch"),
        ("source_blake3", "source_mismatch"),
    ] {
        let mut t = trial(2);
        t.binding[key] = json!("0".repeat(64));
        t.refused(reason);
    }
}
