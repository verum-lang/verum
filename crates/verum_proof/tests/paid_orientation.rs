use verum_proof::{
    paid_provenance::orientation::{
        Evidence, Failure::*, Path, Plan, Program, Reference, freeze, verify,
    },
    paid_suffix::Span,
};

const fn s(start: usize, end: usize) -> Span {
    Span { start, end }
}

const BOX: Plan<'static> = Plan {
    lessons: [
        "A tags box. Who tags box? A.",
        "Box holds B. Who tags box? B.",
    ],
    facts: "C tags box.",
    question: "Who tags box?",
    programs: &[
        Program {
            id: "relative",
            rule_json: r#"{"pivot":0,"axis":"boundary","slots":[2],"via":null,"offset":2,"width":1}"#,
        },
        Program {
            id: "edge",
            rule_json: r#"{"pivot":0,"axis":"boundary","slots":[2],"via":null,"offset":0,"edge":-1,"width":1}"#,
        },
    ],
};

const A: Path<'static> = Path {
    window: 0,
    program: "relative",
    query: s(21, 24),
    anchor: s(7, 10),
    event: s(0, 10),
    sign: -1,
    reference: None,
    mention: s(0, 1),
    source: s(0, 1),
    value: &["a"],
};
const B: Path<'static> = Path {
    window: 1,
    query: s(22, 25),
    anchor: s(0, 3),
    event: s(0, 11),
    sign: 1,
    mention: s(10, 11),
    source: s(10, 11),
    value: &["b"],
    ..A
};
const C: Path<'static> = Path {
    window: 2,
    query: s(9, 12),
    value: &["c"],
    ..A
};
const D: Path<'static> = Path {
    window: 2,
    query: s(9, 12),
    value: &["d"],
    ..B
};

fn pair(path: Path<'static>) -> [Path<'static>; 2] {
    [
        path,
        Path {
            program: "edge",
            ..path
        },
    ]
}

fn approval(plan: Plan<'_>) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key("verum-direct-ascii-orientation/1");
    h.update(&(plan.programs.len() as u64).to_le_bytes());
    let mut push = |text: &str| {
        h.update(&(text.len() as u64).to_le_bytes());
        h.update(text.as_bytes());
    };
    for field in [plan.lessons[0], plan.lessons[1], plan.facts, plan.question] {
        push(field);
    }
    for p in plan.programs {
        push(p.id);
        push(p.rule_json);
    }
    h.finalize().into()
}

#[test]
fn both_boundary_directions_and_history_orders_are_frozen_before_evidence() {
    for (facts, target) in [(BOX.facts, C), ("Box holds D.", D)] {
        for reversed in [false, true] {
            let mut plan = Plan { facts, ..BOX };
            let mut lessons = [A, B];
            if reversed {
                plan.lessons.reverse();
                lessons.reverse();
            }
            let root = approval(plan);
            assert_eq!(freeze(plan, root), Ok(()));
            let paths = [
                pair(Path {
                    window: 0,
                    ..lessons[0]
                }),
                pair(Path {
                    window: 1,
                    ..lessons[1]
                }),
                pair(target),
            ]
            .concat();
            let evidence = Evidence {
                pin: root,
                paths: &paths,
            };
            let checked = verify(plan, root, evidence).unwrap();
            assert_eq!((checked.paths, checked.scene_paths), (6, 2));
            assert_eq!(
                verify(
                    plan,
                    root,
                    Evidence {
                        paths: &paths[..5],
                        ..evidence
                    }
                ),
                Err(Missing(5))
            );
            let mut altered = paths.clone();
            altered[4].sign *= -1;
            assert_eq!(
                verify(
                    plan,
                    root,
                    Evidence {
                        paths: &altered,
                        ..evidence
                    }
                ),
                Err(Sign(4))
            );
            altered[4] = Path {
                reference: Some(Reference {
                    query: A.query,
                    anchor: A.anchor,
                }),
                ..target
            };
            assert_eq!(
                verify(
                    plan,
                    root,
                    Evidence {
                        paths: &altered,
                        ..evidence
                    }
                ),
                Err(SecondContact(4))
            );
            altered[4] = target;
            altered.push(target);
            assert_eq!(
                verify(
                    plan,
                    root,
                    Evidence {
                        paths: &altered,
                        ..evidence
                    }
                ),
                Err(Extra(6))
            );
            let changed = Plan {
                facts: "Box holds E.",
                ..plan
            };
            assert_eq!(verify(changed, root, evidence), Err(Approval));
            assert_eq!(verify(changed, approval(changed), evidence), Err(Approval));
        }
    }
}

#[test]
fn a_future_scene_cannot_supply_missing_contrast_or_resolve_a_boundary() {
    let same = Plan {
        lessons: [BOX.lessons[0], BOX.lessons[0]],
        facts: "Box holds D.",
        ..BOX
    };
    assert_eq!(freeze(same, approval(same)), Err(NoContrast(0)));
    for facts in ["C box waits.", "Box."] {
        let plan = Plan { facts, ..BOX };
        assert_eq!(
            freeze(plan, approval(plan)),
            Err(Unoriented {
                window: 2,
                program: 0
            })
        );
    }
    let incomplete = Plan {
        facts: "C tags box. C box waits.",
        ..BOX
    };
    let pin = approval(incomplete);
    assert_eq!(
        verify(incomplete, pin, Evidence { pin, paths: &[] }),
        Err(Unoriented {
            window: 2,
            program: 0
        })
    );
    let two = Plan {
        lessons: ["A tags box. A tags box. Who tags box? A.", BOX.lessons[1]],
        ..BOX
    };
    assert_eq!(
        freeze(two, approval(two)),
        Err(AmbiguousLesson {
            window: 0,
            program: 0
        })
    );
}

const MEETING: Plan<'static> = Plan {
    lessons: [
        "Kira Tor met Olin by the river. Who met Olin? Kira Tor.",
        "At the market Olin met Vera Busk. Who met Olin? Vera Busk.",
    ],
    facts: "Cora Hill met Olin in Oslo.",
    question: "Who met Olin?",
    programs: &[
        Program {
            id: "met-relative",
            rule_json: r#"{"pivot":1,"axis":2,"offset":-2,"width":2,"via":null}"#,
        },
        Program {
            id: "met-edge",
            rule_json: r#"{"pivot":1,"axis":2,"offset":0,"edge":0,"width":2,"via":null}"#,
        },
        Program {
            id: "olin-relative",
            rule_json: r#"{"pivot":2,"axis":1,"offset":2,"width":2,"via":null}"#,
        },
        Program {
            id: "olin-edge",
            rule_json: r#"{"pivot":2,"axis":1,"offset":0,"edge":-2,"width":2,"via":null}"#,
        },
    ],
};

// Each pair of reference addresses is fixed independently of the checker.
// Query words in lessons have document-local offsets. The held-out question
// occupies its own byte string even at the second fact of a scene.
const KIRA: Path<'static> = Path {
    window: 0,
    program: "met-relative",
    query: s(36, 39),
    anchor: s(9, 12),
    event: s(0, 30),
    sign: 1,
    reference: Some(Reference {
        query: s(40, 44),
        anchor: s(13, 17),
    }),
    mention: s(0, 8),
    source: s(0, 8),
    value: &["kira", "tor"],
};
const VERA: Path<'static> = Path {
    window: 1,
    query: s(38, 41),
    anchor: s(19, 22),
    event: s(0, 32),
    sign: -1,
    reference: Some(Reference {
        query: s(42, 46),
        anchor: s(14, 18),
    }),
    mention: s(23, 32),
    source: s(23, 32),
    value: &["vera", "busk"],
    ..KIRA
};
const CORA: Path<'static> = Path {
    window: 2,
    query: s(4, 7),
    anchor: s(10, 13),
    event: s(0, 26),
    sign: 1,
    reference: Some(Reference {
        query: s(8, 12),
        anchor: s(14, 18),
    }),
    mention: s(0, 9),
    source: s(0, 9),
    value: &["cora", "hill"],
    ..KIRA
};
const JAN: Path<'static> = Path {
    window: 2,
    query: s(4, 7),
    anchor: s(20, 23),
    event: s(0, 32),
    sign: -1,
    reference: Some(Reference {
        query: s(8, 12),
        anchor: s(15, 19),
    }),
    mention: s(24, 32),
    source: s(24, 32),
    value: &["jan", "west"],
    ..KIRA
};

fn four(path: Path<'static>) -> [Path<'static>; 4] {
    let other = path.reference.unwrap();
    let opposite = Path {
        program: "olin-relative",
        query: other.query,
        anchor: other.anchor,
        reference: Some(Reference {
            query: path.query,
            anchor: path.anchor,
        }),
        sign: -path.sign,
        ..path
    };
    [
        path,
        Path {
            program: "met-edge",
            ..path
        },
        opposite,
        Path {
            program: "olin-edge",
            ..opposite
        },
    ]
}

#[test]
fn signed_width_two_intervals_preserve_order_for_either_pivot() {
    for (facts, target) in [
        (MEETING.facts, CORA),
        ("Near the coast Olin met Jan West.", JAN),
    ] {
        for reverse in [false, true] {
            let mut plan = Plan { facts, ..MEETING };
            let mut lessons = [KIRA, VERA];
            if reverse {
                plan.lessons.reverse();
                lessons.reverse();
            }
            let pin = approval(plan);
            assert_eq!(freeze(plan, pin), Ok(()));
            let paths = [
                four(Path {
                    window: 0,
                    ..lessons[0]
                }),
                four(Path {
                    window: 1,
                    ..lessons[1]
                }),
                four(target),
            ]
            .concat();
            let e = Evidence { pin, paths: &paths };
            let checked = verify(plan, pin, e).unwrap();
            assert_eq!((checked.paths, checked.scene_paths), (12, 4));
            let mut altered = paths.clone();
            altered[8].value = if target.sign > 0 {
                &["hill", "cora"]
            } else {
                &["west", "jan"]
            };
            assert_eq!(
                verify(
                    plan,
                    pin,
                    Evidence {
                        pin,
                        paths: &altered
                    }
                ),
                Err(CopyMismatch(8))
            );
            altered[8] = Path {
                reference: None,
                ..target
            };
            assert_eq!(
                verify(
                    plan,
                    pin,
                    Evidence {
                        pin,
                        paths: &altered
                    }
                ),
                Err(SecondContact(8))
            );
            altered[8] = Path {
                sign: -target.sign,
                ..target
            };
            assert_eq!(
                verify(
                    plan,
                    pin,
                    Evidence {
                        pin,
                        paths: &altered
                    }
                ),
                Err(Sign(8))
            );
            altered[8] = target;
            altered.swap(8, 9);
            assert_eq!(
                verify(
                    plan,
                    pin,
                    Evidence {
                        pin,
                        paths: &altered
                    }
                ),
                Err(Position(8))
            );
        }
    }
}

#[test]
fn a_second_occurrence_with_identical_spelling_is_not_the_approved_reference() {
    let plan = Plan {
        facts: "Cora Hill met Olin. Cora Hill met Olin.",
        programs: &MEETING.programs[..1],
        ..MEETING
    };
    let pin = approval(plan);
    let first = Path {
        event: s(0, 18),
        ..CORA
    };
    let next = Path {
        event: s(20, 38),
        anchor: s(30, 33),
        reference: Some(Reference {
            query: s(8, 12),
            anchor: s(34, 38),
        }),
        mention: s(20, 29),
        source: s(20, 29),
        ..CORA
    };
    let mut paths = [KIRA, VERA, first, next];
    let check = |paths: &[Path<'_>]| verify(plan, pin, Evidence { pin, paths });
    assert_eq!(check(&paths).unwrap().scene_paths, 2);
    assert_eq!(check(&paths[..3]), Err(Missing(3)));
    assert_eq!(check(&[KIRA, VERA, next]), Err(Position(2)));
    paths[3].reference = first.reference;
    assert_eq!(check(&paths), Err(SecondContact(3)));
    paths[3].reference = Some(Reference {
        query: s(4, 7),
        anchor: s(34, 38),
    });
    assert_eq!(check(&paths), Err(SecondContact(3)));
    paths[3] = Path {
        source: first.source,
        mention: first.source,
        ..next
    };
    assert_eq!(check(&paths), Err(CopyMismatch(3)));
    let changed = [Program {
        id: "met-relative",
        rule_json: r#"{"pivot":0,"axis":1,"slots":[1,2],"offset":-2,"width":2,"via":null}"#,
    }];
    let projected = Plan {
        programs: &changed,
        ..plan
    };
    let other = approval(projected);
    paths[3] = next;
    assert_eq!(
        verify(projected, pin, Evidence { pin, paths: &paths }),
        Err(Approval)
    );
    assert_eq!(
        verify(projected, other, Evidence { pin, paths: &paths }),
        Err(Approval)
    );
    assert_eq!(
        verify(
            projected,
            other,
            Evidence {
                pin: other,
                paths: &paths
            }
        )
        .unwrap()
        .paths,
        4
    );
}

#[test]
fn references_are_unique_in_one_full_site_and_never_recovered_from_the_reply() {
    for (facts, reason) in [
        (
            "Tina Moss met Olin Olin.",
            Unoriented {
                window: 2,
                program: 0,
            },
        ),
        (
            "Tina Moss met. Olin arrives.",
            Uncovered {
                window: 2,
                program: 0,
            },
        ),
        (
            "Olin met.",
            Uncovered {
                window: 2,
                program: 0,
            },
        ),
        (
            "Who met Olin.",
            Uncovered {
                window: 2,
                program: 0,
            },
        ),
        ("Tina Moss met Olin. Who met Olin? Tina Moss.", Unsupported),
    ] {
        let plan = Plan { facts, ..MEETING };
        assert_eq!(freeze(plan, approval(plan)), Err(reason));
    }
    for rule_json in [
        r#"{"pivot":1,"axis":1,"offset":-2,"width":2,"via":null}"#,
        r#"{"pivot":1,"axis":"side","offset":-2,"width":2,"via":null}"#,
        r#"{"pivot":1,"axis":2,"offset":-2,"width":2,"via":null,"slots":null}"#,
        r#"{"pivot":1,"axis":2,"axis":2,"offset":-2,"width":2,"via":null}"#,
        r#"{"pivot":1,"axis":2,"offset":-2,"width":2,"via":null,"sign":1}"#,
        r#"{"pivot":1,"axis":2,"offset":-2,"width":2,"via":null,"edge":0}"#,
        r#"{"pivot":1,"axis":2,"offset":-2,"width":2,"via":null,"edge":null}"#,
    ] {
        let programs = [Program {
            id: "changed",
            rule_json,
        }];
        let plan = Plan {
            programs: &programs,
            ..MEETING
        };
        assert_eq!(freeze(plan, approval(plan)), Err(Unsupported));
    }
}
