use verum_proof::{
    one_loss_execution::{Entry, Offer},
    one_loss_source::{Approval, Evidence, Failure::*, Location::*, RULE, check},
};

const SOURCE: &[u8] = b"@Lena:LENA";
const LOCATIONS: &[verum_proof::one_loss_source::Location] = &[
    Reply { start: 1, end: 5 },
    Loss,
    Reply { start: 6, end: 10 },
];
const A: Evidence<'static> = Evidence {
    source: SOURCE,
    rule: RULE,
    locations: LOCATIONS,
};
const OBSERVED: Option<&str> = Some(r#"["lena"]"#);

fn approve(e: Evidence<'_>) -> Approval<'_> {
    Approval {
        source_blake3: *blake3::hash(e.source).as_bytes(),
        rule: e.rule,
        locations: e.locations,
    }
}

fn journal() -> [Entry<'static>; 3] {
    let entry = |node, probe, observed| Entry {
        issued: Offer {
            plan: [0; 32],
            node,
            probe,
            cost: 1,
        },
        observed,
    };
    [
        entry(0, "b", OBSERVED),
        entry(1, "a", None),
        entry(2, "c", OBSERVED),
    ]
}

#[test]
fn equivalent_signals_do_not_authorize_other_bytes_or_addresses() {
    let j = journal();
    let approved = approve(A);
    assert_eq!(check(approved, A, &j), Ok(()));
    for source in [b"@LENA:LENA", b"@Lena:Lena", b"!Lena:LENA"] {
        let b = Evidence { source, ..A };
        assert_eq!(check(approved, b, &j), Err(SourceMismatch));
        assert_eq!(check(approve(b), b, &j), Ok(()));
    }
    let first = Evidence {
        locations: &LOCATIONS[..1],
        ..A
    };
    let moved = Evidence {
        locations: &LOCATIONS[2..],
        ..A
    };
    assert_eq!(
        check(approve(first), moved, &j[..1]),
        Err(LocationMismatch(0))
    );
    assert_eq!(check(approve(moved), moved, &j[..1]), Ok(()));
}

#[test]
fn reject_incomplete_or_malformed_rosters_before_reducing_a_reply() {
    let mut j = journal();
    j[0].observed = Some("wrong");
    assert_eq!(check(approve(A), A, &j[..2]), Err(Coverage));
    for last in [
        Reply { start: 5, end: 5 },
        Reply { start: 6, end: 4 },
        Reply { start: 1, end: 5 },
        Reply {
            start: 6,
            end: usize::MAX,
        },
    ] {
        let locations = [LOCATIONS[0], Loss, last];
        let b = Evidence {
            locations: &locations,
            ..A
        };
        assert_eq!(check(approve(A), b, &j), Err(LocationMismatch(2)));
        assert_eq!(check(approve(b), b, &j), Err(InvalidSpan(2)));
    }
    let many = [Loss; 129];
    let b = Evidence {
        locations: &many,
        ..A
    };
    assert_eq!(check(approve(b), b, &j), Err(ResourceExhausted));
}

#[test]
fn no_implicit_loss_or_projection_fallback() {
    let b = Evidence { rule: "other", ..A };
    assert_eq!(check(approve(A), b, &journal()), Err(RuleMismatch));
    assert_eq!(check(approve(b), b, &journal()), Err(UnsupportedRule));
    let b = Evidence {
        source: b"@Len!:LENA",
        ..A
    };
    assert_eq!(check(approve(b), b, &journal()), Err(UnsupportedReply(0)));
    let mut j = journal();
    j[1].observed = Some("null");
    assert_eq!(check(approve(A), A, &j), Err(ObservationMismatch(1)));
    for observed in [
        None,
        Some("lena"),
        Some(r#"["Lena"]"#),
        Some(r#"["lena" ]"#),
    ] {
        let mut j = journal();
        j[2].observed = observed;
        assert_eq!(check(approve(A), A, &j), Err(ObservationMismatch(2)));
    }
}

#[test]
fn same_paid_execution_does_not_imply_same_source() {
    use verum_proof::{
        one_loss::{self, Node::*, Probe, World},
        one_loss_execution as execution,
    };
    let (l, n) = (r#"["lena"]"#, r#"["nina"]"#);
    let probes = ["p", "q"].map(|id| Probe {
        id,
        available: Some(true),
        cost: 1,
    });
    let worlds = [
        World {
            id: "u",
            decision: "U",
            predictions: &[Some(l), Some(l)],
        },
        World {
            id: "v",
            decision: "V",
            predictions: &[Some(n), Some(n)],
        },
    ];
    let input = one_loss::Input {
        scope: "s",
        session: "trial",
        budget: 2,
        probes: &probes,
        worlds: &worlds,
    };
    let u = Decide {
        decision: "U",
        worlds: &["u"],
    };
    let v = Decide {
        decision: "V",
        worlds: &["v"],
    };
    let nodes = [
        Ask {
            probe: 0,
            cost: 1,
            branches: &[(l, 1), (n, 2)],
            absent: Some(3),
        },
        u,
        v,
        Ask {
            probe: 1,
            cost: 1,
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
            worst_cost: 2,
        },
    )
    .unwrap();
    let plan = execution::plan_digest(&checked);
    let pin = execution::Approval { plan, world: "u" };
    let log = [
        Entry {
            issued: Offer {
                plan,
                node: 0,
                probe: "p",
                cost: 1,
            },
            observed: None,
        },
        Entry {
            issued: Offer {
                plan,
                node: 3,
                probe: "q",
                cost: 1,
            },
            observed: Some(l),
        },
    ];
    let a = Evidence {
        source: b"Lena",
        locations: &[Loss, Reply { start: 0, end: 4 }],
        rule: RULE,
    };
    let b = Evidence {
        source: b"LENA",
        ..a
    };
    let expected = approve(a);
    assert_eq!(check(expected, a, &log), Ok(()));
    let result = execution::replay(pin, &checked, "u", &log).unwrap();
    assert_eq!(result.status(), execution::Status::Determined("U"));
    assert_eq!(result.spent(), 2);
    assert!(result.loss_used());
    assert_eq!(check(expected, b, &log), Err(SourceMismatch));
    assert_eq!(check(approve(b), b, &log), Ok(()));
}
