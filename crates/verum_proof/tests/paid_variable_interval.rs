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

mod reflected {
    use super::*;
    use r::Failure::{ExtraSign, Interval, MissingSign, Sign};
    use verum_proof::paid_provenance::variable_interval::reflected as r;

    const BOTH: Plan<'static> = Plan {
        facts: "X D E F Y. Y D E F X.",
        ..BASE
    };
    const D: Path<'static> = Path {
        anchor: s(19, 20),
        event: s(11, 20),
        context: s(11, 20),
        opposite: Opposite::Contact {
            query: s(6, 7),
            anchor: s(11, 12),
        },
        mention: s(13, 18),
        source: s(13, 18),
        ..C
    };

    fn register(interval: Plan<'_>) -> r::Plan<'_> {
        r::Plan {
            closed: true,
            interval,
        }
    }

    fn replay(
        interval: Plan<'_>,
        paths: &[Path<'_>],
        signs: &[i8],
    ) -> Result<r::Checked, r::Failure> {
        let plan = register(interval);
        let pin = blake3::derive_key(r::PROFILE, &interval.pin().unwrap());
        assert_eq!(plan.pin(), Ok(pin));
        r::freeze(plan, pin)?.verify(r::Evidence {
            closed: true,
            pin,
            paths,
            signs,
        })
    }

    #[test]
    fn contact_reversal_is_explicit_and_requires_both_complete_witnesses() {
        let direct = BOTH.pin().unwrap();
        assert_eq!(
            freeze(BOTH, direct),
            Err(Uncovered {
                window: 2,
                program: 0
            })
        );
        let plan = register(BOTH);
        assert_eq!(r::freeze(plan, direct).err(), Some(r::Failure::Approval));
        let pin = plan.pin().unwrap();
        assert_eq!(freeze(BOTH, pin), Err(Approval));
        let paths = [A, B, C, D];
        let signs = [1, 1, 1, -1];
        let ok = replay(BOTH, &paths, &signs).unwrap();
        assert_eq!(
            (ok.scene_paths, ok.reflected_scene_paths, ok.agreement),
            (2, 1, CompetingAddresses)
        );
        assert_eq!(replay(BOTH, &paths, &[1; 4]), Err(Sign(3)));
        assert_eq!(replay(BOTH, &paths, &signs[..3]), Err(MissingSign(3)));
        assert_eq!(replay(BOTH, &paths, &[1, 1, 1, -1, 1]), Err(ExtraSign(4)));
        assert_eq!(
            replay(BOTH, &paths[..3], &signs[..3]),
            Err(Interval(Missing(3)))
        );
        assert_eq!(
            replay(BOTH, &[A, B, D, C], &[1, 1, -1, 1]),
            Err(Interval(Position(2)))
        );
        let tail = |d| replay(BOTH, &[A, B, C, d], &signs);
        for opposite in [
            C.opposite,
            Opposite::Contact {
                query: C.query,
                anchor: s(11, 12),
            },
        ] {
            assert_eq!(
                tail(Path { opposite, ..D }),
                Err(Interval(OppositeMismatch(3)))
            );
        }
        assert_eq!(
            tail(Path {
                source: C.source,
                ..D
            }),
            Err(Interval(CopyMismatch(3)))
        );
        assert_eq!(
            tail(Path {
                value: &["f", "e", "d"],
                ..D
            }),
            Err(Interval(CopyMismatch(3)))
        );
        let packet = r::Evidence {
            closed: true,
            pin,
            paths: &paths,
            signs: &signs,
        };
        let frozen = || r::freeze(plan, pin).unwrap();
        assert_eq!(
            frozen().verify(r::Evidence {
                closed: false,
                ..packet
            }),
            Err(r::Failure::Open)
        );
        assert_eq!(
            frozen().verify(r::Evidence {
                pin: direct,
                ..packet
            }),
            Err(r::Failure::Approval)
        );
        let moved = register(Plan {
            facts: "X D E F Y.  Y D E F X.",
            ..BASE
        });
        assert_eq!(r::freeze(moved, pin).err(), Some(r::Failure::Approval));
        assert_eq!(
            replay(moved.interval, &paths, &signs),
            Err(Interval(Position(3)))
        );
    }

    #[test]
    fn asymmetric_inset_follows_the_pivot_and_values_keep_physical_order() {
        let mut p = BASE;
        p.lessons[0].text = "X P A Y. Ask X Y? A.";
        p.lessons[1].text = "Y B C P X. Ask X Y? B C.";
        p.programs = &[Program {
            id: "pair",
            rule_json: r#"{"pivot":1,"via":null,"interval":{"side":"left","inset":1,"opposite":{"kind":"contact","slot":2,"inset":0}}}"#,
        }];
        p.facts = "Y D E F P X.";
        let a = Path {
            event: s(0, 7),
            context: s(0, 7),
            query: s(13, 14),
            source: s(4, 5),
            mention: s(4, 5),
            opposite: Opposite::Contact {
                query: s(15, 16),
                anchor: s(6, 7),
            },
            ..A
        };
        let b = Path {
            event: s(0, 9),
            context: s(0, 9),
            query: s(15, 16),
            anchor: s(8, 9),
            opposite: Opposite::Contact {
                query: s(17, 18),
                anchor: s(0, 1),
            },
            ..B
        };
        let c = Path {
            event: s(0, 11),
            context: s(0, 11),
            anchor: s(10, 11),
            opposite: Opposite::Contact {
                query: s(6, 7),
                anchor: s(0, 1),
            },
            ..C
        };
        let signs = [1, -1, -1];
        let ok = replay(p, &[a, b, c], &signs).unwrap();
        assert_eq!(ok.reflected_scene_paths, 1);
        let wrong = Path {
            source: s(4, 9),
            mention: s(4, 9),
            value: &["e", "f", "p"],
            ..c
        };
        assert_eq!(
            replay(p, &[a, b, wrong], &signs),
            Err(Interval(CopyMismatch(2)))
        );
        p.programs = &[Program {
            id: "pair",
            rule_json: r#"{"pivot":1,"via":null,"interval":{"side":"left","inset":0,"opposite":{"kind":"contact","slot":2,"inset":1}}}"#,
        }];
        assert_eq!(
            r::freeze(register(p), ok.pin).err(),
            Some(r::Failure::Approval)
        );
        assert_eq!(
            replay(p, &[a, b, wrong], &signs),
            Err(Interval(LessonMismatch {
                window: 0,
                program: 0
            }))
        );
    }

    #[test]
    fn no_skipped_row_or_choice_by_sign() {
        for facts in [
            "Y X.",
            "Y D E X. X Y.",
            "Y D X X.",
            "Y Y E X.",
            "X D. F Y.",
            "Y Ask X.",
            "X A Y. Y.",
        ] {
            let p = register(Plan { facts, ..BASE });
            assert_eq!(
                r::freeze(p, p.pin().unwrap()).err(),
                Some(Interval(Uncovered {
                    window: 2,
                    program: 0
                })),
                "{facts}"
            );
        }
        let edge = Program {
            id: "edge",
            rule_json: r#"{"pivot":1,"via":null,"interval":{"side":"left","inset":0,"opposite":{"kind":"edge","inset":1}}}"#,
        };
        for programs in [&[edge][..], &[CONTACT, edge][..]] {
            let plan = Plan { programs, ..BASE };
            freeze(plan, plan.pin().unwrap()).unwrap();
            let p = register(plan);
            assert_eq!(
                r::freeze(p, p.pin().unwrap()).err(),
                Some(Interval(Unsupported))
            );
        }
        let p = register(Plan { owner: "a", ..BASE });
        assert_eq!(
            r::freeze(p, p.pin().unwrap()).err(),
            Some(Interval(Unsupported))
        );
    }

    #[test]
    fn mirrored_insertions_agree_with_fixed_copy_for_both_lesson_orders() {
        // Each answer occurs at three physical addresses. The byte table
        // specifies the copy before, between and after the two landmarks.
        // Only the landmark labels move. No tokenizer or interval search.
        let cases = [
            (
                ["D X D Y D.", "D Y D X D."],
                2,
                6,
                [s(0, 1), s(4, 5), s(8, 9)],
                &["d"][..],
            ),
            (
                ["D E X D E Y D E.", "D E Y D E X D E."],
                4,
                10,
                [s(0, 3), s(6, 9), s(12, 15)],
                &["d", "e"][..],
            ),
            (
                ["D E F X D E F Y D E F.", "D E F Y D E F X D E F."],
                6,
                14,
                [s(0, 5), s(8, 13), s(16, 21)],
                &["d", "e", "f"][..],
            ),
        ];
        let contact = |i| Opposite::Contact {
            query: s(6, 7),
            anchor: s(i, i + 1),
        };
        let uncovered = Err(Uncovered {
            window: 2,
            program: 0,
        });
        for ([forward, reverse], left, right, [before, source, after], value) in cases {
            let event = s(0, after.end);
            for (facts, pivot, other, sign) in
                [(forward, left, right, 1i8), (reverse, right, left, -1)]
            {
                let claim = Path {
                    event,
                    context: event,
                    anchor: s(pivot, pivot + 1),
                    source,
                    mention: source,
                    value,
                    opposite: contact(other),
                    ..C
                };
                for order in [0, 1] {
                    let mut plan = Plan { facts, ..BASE };
                    let mut paths = [A, B, claim];
                    plan.lessons.swap(0, order);
                    paths.swap(0, order);
                    paths[0].window = 0;
                    paths[1].window = 1;
                    let signs = [1, 1, sign];
                    let got = replay(plan, &paths, &signs).unwrap();
                    assert_eq!((got.agreement, got.scene_paths), (SingleAddress, 1));
                    assert_eq!(got.reflected_scene_paths, usize::from(sign < 0));
                    let pin = plan.pin().unwrap();
                    let direct = verify(plan, pin, Evidence { pin, paths: &paths });
                    if sign == 1 {
                        let fixed = direct.unwrap();
                        assert_eq!(
                            (fixed.agreement, fixed.scene_paths),
                            (got.agreement, got.scene_paths)
                        );
                    } else {
                        assert_eq!(direct, uncovered);
                    }

                    let reject = |last, why| {
                        let mut bad = paths;
                        bad[2] = last;
                        assert_eq!(replay(plan, &bad, &signs), Err(Interval(why)));
                    };
                    for wrong in [
                        before,
                        after,
                        s(source.start, source.start),
                        s(source.end, source.start),
                    ] {
                        let wrong_copy = Path {
                            source: wrong,
                            mention: wrong,
                            ..claim
                        };
                        reject(wrong_copy, CopyMismatch(2));
                    }
                    let bad_pivot = Path {
                        anchor: s(other, other + 1),
                        ..claim
                    };
                    let bad_reference = Path {
                        opposite: contact(pivot),
                        ..claim
                    };
                    reject(bad_pivot, Position(2));
                    reject(bad_reference, OppositeMismatch(2));
                    for false_sign in [0, -sign] {
                        assert_eq!(replay(plan, &paths, &[1, 1, false_sign]), Err(Sign(2)));
                    }
                }
            }
        }
    }

    #[test]
    fn two_opposite_readings_of_the_same_word_cannot_determine_the_sign() {
        // Each D lies between X and Y. Choosing the other occurrence
        // would preserve the words and flip the sign. Refuse before any path is submitted.
        let reject = |interval, window| {
            let p = register(interval);
            let error = Interval(Uncovered { window, program: 0 });
            assert_eq!(r::freeze(p, p.pin().unwrap()).err(), Some(error));
        };
        for facts in ["X D Y D x.", "Y D X D y."] {
            reject(Plan { facts, ..BASE }, 2);
        }
        // Exactly two physical hits cannot resolve equal query spellings.
        let mut plan = BASE;
        plan.question = "Ask X X?";
        plan.lessons[0].text = "X A x. Ask X X? A.";
        plan.lessons[1].text = "x B C X. Ask X X? B C.";
        plan.facts = "X D x.";
        reject(plan, 0);
    }

    #[test]
    fn identical_copy_offsets_do_not_authorize_the_other_contact_order() {
        // Same question, same copied bytes, same two source ranges.
        // Only the two contact labels in each physical row have changed places.
        let changed = Plan {
            facts: "Y D E F X. X D E F Y.",
            ..BOTH
        };
        let second = |anchor| Opposite::Contact {
            query: s(6, 7),
            anchor,
        };
        let left = Path {
            anchor: s(8, 9),
            opposite: second(s(0, 1)),
            ..C
        };
        let right = Path {
            anchor: s(11, 12),
            opposite: second(s(19, 20)),
            ..D
        };
        let paths = [A, B, left, right];
        let signs = [1, 1, -1, 1];
        let old = replay(BOTH, &[A, B, C, D], &[1, 1, 1, -1]).unwrap();
        assert_eq!(
            r::freeze(register(changed), old.pin).err(),
            Some(r::Failure::Approval)
        );
        let new = replay(changed, &paths, &signs).unwrap();
        assert_ne!(old.pin, new.pin);
        assert_eq!(
            (new.scene_paths, new.reflected_scene_paths, new.agreement),
            (2, 1, CompetingAddresses)
        );
        // Refreshing the approval or the signs cannot transplant either path.
        assert_eq!(
            replay(changed, &[A, B, C, D], &signs),
            Err(Interval(Position(2)))
        );
        assert_eq!(
            replay(changed, &[A, B, left, D], &signs),
            Err(Interval(Position(3)))
        );
        assert_eq!(replay(changed, &paths, &[1, 1, 1, -1]), Err(Sign(2)));
        assert_eq!(
            replay(changed, &[A, B, right], &[1, 1, 1]),
            Err(Interval(Position(2)))
        );
        assert_eq!(
            replay(changed, &paths[..3], &signs),
            Err(Interval(Missing(3)))
        );
        assert_eq!(replay(changed, &paths, &signs[..3]), Err(MissingSign(3)));
    }
}
