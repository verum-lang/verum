use verum_proof::{
    paid_provenance::variable_interval::{
        Agreement::*, Evidence, Failure::*, Lesson, Opposite, Path, Plan, Program, freeze, verify,
    },
    paid_suffix::Span,
};

const fn s(start: usize, end: usize) -> Span {
    Span { start, end }
}

const CONTACT: Program<'static> = Program {
    id: "pair",
    rule_json: r#"{"pivot":1,"via":null,"interval":{"side":"left","inset":0,"opposite":{"kind":"contact","slot":2,"inset":0}}}"#,
};
const BASE: Plan<'static> = Plan {
    lessons: [
        Lesson {
            owner: "a",
            text: "X A Y. Ask X Y? A.",
        },
        Lesson {
            owner: "b",
            text: "X B C Y. Ask X Y? B C.",
        },
    ],
    owner: "c",
    facts: "X D E F Y.",
    question: "Ask X Y?",
    programs: &[CONTACT],
};

const A: Path<'static> = Path {
    window: 0,
    program: "pair",
    event: s(0, 5),
    context: s(0, 5),
    query: s(11, 12),
    anchor: s(0, 1),
    opposite: Opposite::Contact {
        query: s(13, 14),
        anchor: s(4, 5),
    },
    source: s(2, 3),
    mention: s(2, 3),
    value: &["a"],
};
const B: Path<'static> = Path {
    window: 1,
    event: s(0, 7),
    context: s(0, 7),
    query: s(13, 14),
    opposite: Opposite::Contact {
        query: s(15, 16),
        anchor: s(6, 7),
    },
    source: s(2, 5),
    mention: s(2, 5),
    value: &["b", "c"],
    ..A
};
const C: Path<'static> = Path {
    window: 2,
    event: s(0, 9),
    context: s(0, 9),
    query: s(4, 5),
    opposite: Opposite::Contact {
        query: s(6, 7),
        anchor: s(8, 9),
    },
    source: s(2, 7),
    mention: s(2, 7),
    value: &["d", "e", "f"],
    ..A
};

#[test]
fn opposite_operand_is_fixed_before_paths_and_does_not_inherit_a_width() {
    let plan = BASE;
    let pin = plan.pin().unwrap();
    freeze(plan, pin).unwrap();
    let evidence = Evidence {
        pin,
        paths: &[A, B, C],
    };
    let checked = verify(plan, pin, evidence).unwrap();
    assert_eq!(
        (checked.paths, checked.scene_paths, checked.agreement),
        (3, 1, SingleAddress)
    );

    let changed = Plan {
        programs: &[Program {
            id: "pair",
            rule_json: r#"{"pivot":1,"via":null,"interval":{"side":"left","inset":0,"opposite":{"kind":"contact","slot":2,"inset":1}}}"#,
        }],
        ..plan
    };
    let fresh = changed.pin().unwrap();
    assert_ne!(pin, fresh);
    assert_eq!(freeze(changed, pin), Err(Approval));
    assert_eq!(verify(changed, pin, evidence), Err(Approval));
    assert_eq!(verify(changed, fresh, evidence), Err(Approval));
    assert_eq!(
        freeze(changed, fresh),
        Err(Uncovered {
            window: 0,
            program: 0
        })
    );
    assert_eq!(
        verify(
            changed,
            fresh,
            Evidence {
                pin: fresh,
                ..evidence
            }
        ),
        Err(Uncovered {
            window: 0,
            program: 0
        })
    );
    let swapped = Plan {
        lessons: [plan.lessons[1], plan.lessons[0]],
        ..plan
    };
    let pin = swapped.pin().unwrap();
    assert_eq!(
        verify(
            swapped,
            pin,
            Evidence {
                pin,
                paths: &[Path { window: 0, ..B }, Path { window: 1, ..A }, C,]
            }
        )
        .unwrap()
        .agreement,
        SingleAddress
    );
}

#[test]
fn identical_copies_remain_two_addresses_with_both_physical_contacts() {
    let plan = Plan {
        facts: "X D E F Y. X D E F Y.",
        ..BASE
    };
    let pin = plan.pin().unwrap();
    let second = Path {
        event: s(11, 20),
        context: s(11, 20),
        anchor: s(11, 12),
        opposite: Opposite::Contact {
            query: s(6, 7),
            anchor: s(19, 20),
        },
        source: s(13, 18),
        mention: s(13, 18),
        ..C
    };
    let replay = |paths: &[Path<'_>]| verify(plan, pin, Evidence { pin, paths });
    let checked = replay(&[A, B, C, second]).unwrap();
    assert_eq!(
        (checked.scene_paths, checked.agreement),
        (2, CompetingAddresses)
    );
    assert_eq!(replay(&[A, B, C]), Err(Missing(3)));
    assert_eq!(replay(&[A, B, second, C]), Err(Position(2)));
    assert_eq!(replay(&[A, B, C, second, C]), Err(Extra(4)));
    assert_eq!(
        replay(&[
            A,
            B,
            C,
            Path {
                opposite: C.opposite,
                ..second
            }
        ]),
        Err(OppositeMismatch(3))
    );
    let other_query = Opposite::Contact {
        query: C.query,
        anchor: s(19, 20),
    };
    assert_eq!(
        replay(&[
            A,
            B,
            C,
            Path {
                opposite: other_query,
                ..second
            }
        ]),
        Err(OppositeMismatch(3))
    );
    for source in [C.source, s(13, 13), s(18, 13), s(13, 16)] {
        assert_eq!(
            replay(&[
                A,
                B,
                C,
                Path {
                    source,
                    mention: source,
                    ..second
                }
            ]),
            Err(CopyMismatch(3))
        );
    }
}

#[test]
fn unavailable_or_duplicate_landmarks_leave_no_partial_execution() {
    for facts in [
        "X Y.",
        "Y D E F X.",
        "X X D E Y.",
        "X D E Y Y.",
        "X D E F Y. X Y.",
        "X D. E Y.",
        "X D Ask Y.",
    ] {
        let plan = Plan { facts, ..BASE };
        assert_eq!(
            freeze(plan, plan.pin().unwrap()),
            Err(Uncovered {
                window: 2,
                program: 0
            }),
            "{facts}"
        );
    }
    let mut plan = BASE;
    plan.lessons[0].text = "X A A Y. Ask X Y? A.";
    assert_eq!(freeze(plan, plan.pin().unwrap()), Err(AmbiguousLesson(0)));
    plan.lessons[0].text = "X A A Y. Ask X Y? A A.";
    assert_eq!(freeze(plan, plan.pin().unwrap()), Err(NoContrast));
    plan.lessons[0].owner = "b";
    assert_eq!(freeze(plan, plan.pin().unwrap()), Err(Roster));
}

#[test]
fn a_missing_or_conflicting_neighbor_cannot_be_replaced_by_the_edge() {
    let plan = Plan {
        lessons: [
            Lesson {
                owner: "a",
                text: "X A P. Ask X? A.",
            },
            Lesson {
                owner: "b",
                text: "X B C P. Ask X? B C.",
            },
        ],
        programs: &[
            Program {
                id: "edge",
                rule_json: r#"{"pivot":1,"via":null,"interval":{"side":"left","inset":0,"opposite":{"kind":"edge","inset":1}}}"#,
            },
            Program {
                id: "word",
                rule_json: r#"{"pivot":1,"via":null,"interval":{"side":"left","inset":0,"opposite":{"kind":"literal","word":"p"}}}"#,
            },
        ],
        question: "Ask X?",
        facts: "X D E P F.",
        ..BASE
    };
    let pin = plan.pin().unwrap();
    let paths = [
        Path {
            program: "edge",
            opposite: Opposite::Edge { at: 5 },
            ..A
        },
        Path {
            program: "word",
            opposite: Opposite::Literal { anchor: s(4, 5) },
            ..A
        },
        Path {
            program: "edge",
            opposite: Opposite::Edge { at: 7 },
            ..B
        },
        Path {
            program: "word",
            opposite: Opposite::Literal { anchor: s(6, 7) },
            ..B
        },
        Path {
            program: "edge",
            opposite: Opposite::Edge { at: 9 },
            value: &["d", "e", "p"],
            ..C
        },
        Path {
            program: "word",
            opposite: Opposite::Literal { anchor: s(6, 7) },
            source: s(2, 5),
            mention: s(2, 5),
            value: &["d", "e"],
            ..C
        },
    ];
    let receipt = verify(plan, pin, Evidence { pin, paths: &paths }).unwrap();
    assert_eq!(
        (receipt.scene_paths, receipt.agreement),
        (2, ConflictingText)
    );
    assert_eq!(
        verify(
            plan,
            pin,
            Evidence {
                pin,
                paths: &paths[..5]
            }
        ),
        Err(Missing(5))
    );
    for facts in ["X D E F R.", "X D E F P P."] {
        let changed = Plan { facts, ..plan };
        assert_eq!(
            freeze(changed, changed.pin().unwrap()),
            Err(Uncovered {
                window: 2,
                program: 1
            })
        );
    }
}

#[test]
fn right_pivot_keeps_physical_word_order_and_rejects_mixed_encodings() {
    let plan = Plan {
        programs: &[Program {
            id: "pair",
            rule_json: r#"{"pivot":2,"via":null,"interval":{"side":"right","inset":0,"opposite":{"kind":"edge","inset":1}}}"#,
        }],
        ..BASE
    };
    let pin = plan.pin().unwrap();
    let paths = [A, B, C].map(|p| {
        let Opposite::Contact { query, anchor } = p.opposite else {
            unreachable!()
        };
        Path {
            query,
            anchor,
            opposite: Opposite::Edge { at: 0 },
            ..p
        }
    });
    assert_eq!(
        verify(plan, pin, Evidence { pin, paths: &paths })
            .unwrap()
            .agreement,
        SingleAddress
    );
    for rule_json in [
        r#"{"pivot":1,"via":null,"width":1,"interval":{"side":"left","inset":0,"opposite":{"kind":"edge","inset":1}}}"#,
        r#"{"pivot":1,"via":null,"interval":{"side":"left","inset":0,"opposite":{"kind":"contact","slot":2,"inset":0,"inset":1}}}"#,
        r#"{"pivot":1,"via":null,"interval":{"side":"left","inset":0,"opposite":{"kind":"contact","slot":1,"inset":0}}}"#,
        r#"{"pivot":1,"via":null,"interval":{"side":"left","inset":0,"opposite":{"kind":"edge","inset":-1}}}"#,
        r#"{"pivot":1,"via":null,"interval":["left",0,{"kind":"edge","inset":1}]}"#,
        r#"{"pivot":1,"via":null,"interval":{"side":"left","inset":0,"opposite":{"kind":"contact","slot":2}}}"#,
    ] {
        let programs = [Program {
            id: "pair",
            rule_json,
        }];
        let changed = Plan {
            programs: &programs,
            ..BASE
        };
        assert_eq!(freeze(changed, changed.pin().unwrap()), Err(Unsupported));
    }
}
