use verum_proof::{
    paid_orientation_agreement::{Agreement::*, Checked, Evidence, Failure::*, Plan, freeze},
    paid_provenance::orientation::{self as signed, Failure as Inner, Path, Program, Reference},
    paid_suffix::Span,
};

const fn s(start: usize, end: usize) -> Span {
    Span { start, end }
}
const PLAN: Plan<'static> = Plan {
    closed: true,
    owners: ["lesson-a", "lesson-b", "trial"],
    orientation: signed::Plan {
        lessons: ["A B X Y. Ask X Y? A B.", "Y X D E. Ask X Y? D E."],
        facts: "C F X Y.",
        question: "Ask X Y?",
        programs: &[
            Program {
                id: "edge",
                rule_json: r#"{"slots":[1,2],"pivot":0,"axis":1,"edge":0,"offset":0,"width":2,"via":null}"#,
            },
            Program {
                id: "near",
                rule_json: r#"{"pivot":1,"axis":2,"offset":-2,"width":2,"via":null}"#,
            },
        ],
    },
};
const LEFT: Path<'static> = Path {
    window: 0,
    program: "edge",
    query: s(13, 14),
    anchor: s(4, 5),
    event: s(0, 7),
    sign: 1,
    reference: Some(Reference {
        query: s(15, 16),
        anchor: s(6, 7),
    }),
    mention: s(0, 3),
    source: s(0, 3),
    value: &["a", "b"],
};
const RIGHT: Path<'static> = Path {
    window: 1,
    anchor: s(2, 3),
    sign: -1,
    reference: Some(Reference {
        query: s(15, 16),
        anchor: s(0, 1),
    }),
    mention: s(4, 7),
    source: s(4, 7),
    value: &["d", "e"],
    ..LEFT
};
const FIRST: Path<'static> = Path {
    window: 2,
    query: s(4, 5),
    reference: Some(Reference {
        query: s(6, 7),
        anchor: s(6, 7),
    }),
    value: &["c", "f"],
    ..LEFT
};
const NEXT: Path<'static> = Path {
    event: s(9, 16),
    anchor: s(11, 12),
    sign: -1,
    reference: Some(Reference {
        query: s(6, 7),
        anchor: s(9, 10),
    }),
    mention: s(13, 16),
    source: s(13, 16),
    ..FIRST
};

fn approve(plan: Plan<'_>) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key("verum-ascii-orientation-agreement/1");
    for label in plan.owners {
        h.update(&(label.len() as u64).to_le_bytes());
        h.update(label.as_bytes());
    }
    h.update(&plan.orientation.pin().unwrap());
    let pin = h.finalize().into();
    assert_eq!(plan.pin(), Ok(pin));
    pin
}

fn prove(
    plan: Plan<'_>,
    paths: &[Path<'_>],
) -> Result<Checked, verum_proof::paid_orientation_agreement::Failure> {
    let pin = approve(plan);
    freeze(plan, pin)?.verify(Evidence {
        pin,
        closed: true,
        orientation: signed::Evidence {
            pin: plan.orientation.pin().unwrap(),
            paths,
        },
    })
}

#[test]
fn source_agreement_does_not_erase_repeated_physical_pivots() {
    let near = |p: Path<'static>| Path {
        program: "near",
        ..p
    };
    let rows = [LEFT, near(LEFT), RIGHT, near(RIGHT), FIRST, near(FIRST)];
    let a = prove(PLAN, &rows).unwrap();
    assert_eq!(
        (a.agreement, a.witness, a.repeated_pivot),
        (SingleAddress, None, None)
    );

    // Two X positions in one physical row use the same Y and the same edge.
    let mut p = PLAN;
    p.orientation.programs = &PLAN.orientation.programs[..1];
    p.orientation.facts = "C F X X Y.";
    let x = Path {
        event: s(0, 9),
        reference: Some(Reference {
            query: s(6, 7),
            anchor: s(8, 9),
        }),
        ..FIRST
    };
    let y = Path {
        anchor: s(6, 7),
        ..x
    };
    let b = prove(p, &[LEFT, RIGHT, x, y]).unwrap();
    assert_eq!(
        (b.agreement, b.witness, b.repeated_pivot),
        (SingleAddress, None, Some([2, 3]))
    );
    assert_eq!(
        prove(p, &[LEFT, RIGHT, x]),
        Err(Orientation(Inner::Missing(3)))
    );
    assert_eq!(
        prove(p, &[LEFT, RIGHT, x, x]),
        Err(Orientation(Inner::Position(3)))
    );
}

#[test]
fn one_contact_can_drive_two_different_approved_rules() {
    let mut plan = PLAN;
    for (facts, value, verdict) in [
        ("C F C F X Y.", &["c", "f"], CompetingAddresses),
        ("C F F C X Y.", &["f", "c"], ConflictingText),
    ] {
        plan.orientation.facts = facts;
        let edge = Path {
            event: s(0, 11),
            anchor: s(8, 9),
            reference: Some(Reference {
                query: s(6, 7),
                anchor: s(10, 11),
            }),
            ..FIRST
        };
        let near = Path {
            program: "near",
            mention: s(4, 7),
            source: s(4, 7),
            value,
            ..edge
        };
        let paths = [
            LEFT,
            Path {
                program: "near",
                ..LEFT
            },
            RIGHT,
            Path {
                program: "near",
                ..RIGHT
            },
            edge,
            near,
        ];
        let checked = prove(plan, &paths).unwrap();
        assert_eq!(
            (checked.agreement, checked.witness, checked.repeated_pivot),
            (verdict, Some([4, 5]), None)
        );
        assert_eq!(
            prove(plan, &paths[..5]),
            Err(Orientation(Inner::Missing(5)))
        );
    }
}

#[test]
fn boundary_reflection_keeps_both_physical_sources_in_forward_word_order() {
    const RULES: [Program<'static>; 1] = [Program {
        id: "edge",
        rule_json: r#"{"pivot":1,"axis":"boundary","offset":2,"width":2,"via":null}"#,
    }];
    let mut plan = PLAN;
    plan.orientation.lessons = ["A B Y X. Ask X Y? A B.", "X Y D E. Ask X Y? D E."];
    plan.orientation.programs = &RULES;
    plan.orientation.facts = "C F Y X. X Y C F.";
    let a = Path {
        anchor: s(6, 7),
        sign: -1,
        reference: None,
        ..LEFT
    };
    let b = Path {
        anchor: s(0, 1),
        sign: 1,
        reference: None,
        ..RIGHT
    };
    let c = Path {
        anchor: a.anchor,
        sign: -1,
        reference: None,
        ..FIRST
    };
    let d = Path {
        anchor: s(9, 10),
        sign: 1,
        reference: None,
        ..NEXT
    };
    let got = prove(plan, &[a, b, c, d]).unwrap();
    assert_eq!(
        (got.agreement, got.repeated_pivot),
        (CompetingAddresses, Some([2, 3]))
    );
    plan.orientation.facts = "C F X Y.";
    assert_eq!(
        freeze(plan, approve(plan)).err(),
        Some(Orientation(Inner::Unoriented {
            window: 2,
            program: 0
        }))
    );
}

#[test]
fn witness_addresses_precede_the_first_different_text_and_never_hide_a_bad_tail() {
    let mut p = PLAN;
    p.orientation.programs = &PLAN.orientation.programs[..1];
    p.orientation.facts = "C F X Y. Y X c f.";
    let mut paths = [LEFT, RIGHT, FIRST, NEXT];
    let b = prove(p, &paths).unwrap();
    assert_eq!((b.agreement, b.witness), (CompetingAddresses, Some([2, 3])));
    paths[3].reference = FIRST.reference;
    assert_eq!(prove(p, &paths), Err(Orientation(Inner::SecondContact(3))));
    paths[3] = Path { sign: 1, ..NEXT };
    assert_eq!(prove(p, &paths), Err(Orientation(Inner::Sign(3))));
    paths[3] = Path {
        source: FIRST.source,
        ..NEXT
    };
    assert_eq!(prove(p, &paths), Err(Orientation(Inner::CopyMismatch(3))));

    p.orientation.facts = "C F X Y. Y X c f. Y X F C.";
    let last = Path {
        event: s(18, 25),
        anchor: s(20, 21),
        reference: Some(Reference {
            query: s(6, 7),
            anchor: s(18, 19),
        }),
        mention: s(22, 25),
        source: s(22, 25),
        value: &["f", "c"],
        ..NEXT
    };
    let c = prove(p, &[LEFT, RIGHT, FIRST, NEXT, last]).unwrap();
    assert_eq!(
        (c.agreement, c.witness, c.repeated_pivot),
        (ConflictingText, Some([2, 4]), Some([2, 3]))
    );
    let bad = Path {
        value: &["c", "f"],
        ..last
    };
    assert_eq!(
        prove(p, &[LEFT, RIGHT, FIRST, NEXT, bad]),
        Err(Orientation(Inner::CopyMismatch(4)))
    );
}

#[test]
fn raw_owners_closed_roster_and_both_pins_are_independent_obligations() {
    let pin = approve(PLAN);
    let mut other = PLAN;
    other.owners[2] = "trial-2";
    let changed = approve(other);
    assert_ne!(pin, changed);
    assert_eq!(freeze(other, pin).err(), Some(Approval));
    let mut proof = Evidence {
        closed: true,
        pin,
        orientation: signed::Evidence {
            pin: PLAN.orientation.pin().unwrap(),
            paths: &[],
        },
    };
    assert_eq!(freeze(other, changed).unwrap().verify(proof), Err(Approval));
    proof.closed = false;
    assert_eq!(freeze(PLAN, pin).unwrap().verify(proof), Err(Open));
    proof.closed = true;
    proof.orientation.pin[0] ^= 1;
    assert_eq!(
        freeze(PLAN, pin).unwrap().verify(proof),
        Err(Orientation(Inner::Approval))
    );
    other.owners[2] = other.owners[0];
    assert_eq!(other.pin(), Err(Owner(2)));
    assert_eq!(
        freeze(
            Plan {
                closed: false,
                ..PLAN
            },
            pin
        )
        .err(),
        Some(Open)
    );
    other = PLAN;
    other.orientation.programs = &PLAN.orientation.programs[..1];
    assert_eq!(freeze(other, pin).err(), Some(Approval));
    other.orientation.facts = "C F X Y Y.";
    assert_eq!(
        freeze(other, approve(other)).err(),
        Some(Orientation(Inner::Unoriented {
            window: 2,
            program: 0
        }))
    );
}
