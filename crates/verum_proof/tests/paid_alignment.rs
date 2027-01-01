//! Independent physical paths for a common subsequence. No program or
//! source span is obtained from the implementation under test.
use verum_proof::{
    paid_provenance::{
        Program,
        alignment::{Basis, Checked, Evidence, Failure::*, Plan, Window, verify},
    },
    paid_suffix::Span,
};

const FIRST: Window<'static> = Window {
    text: "A tags box. Who tags box? A.",
    mask: &[1, 2],
};
const SECOND: Window<'static> = Window {
    text: "B lifts box. Who tags box? B.",
    mask: &[2],
};
const SCENE: Window<'static> = Window {
    text: "C tags box. K lifts box. Who tags box?",
    mask: &[1, 2],
};
const RELATIVE: Program<'static> = Program {
    id: "left",
    cue: r#"["?","who",1]"#,
    rule_json: r#"{"pivot":0,"offset":-2,"width":1,"via":null}"#,
};
const EDGE: Program<'static> = Program {
    id: "first",
    cue: RELATIVE.cue,
    rule_json: r#"{"pivot":0,"offset":0,"width":1,"via":null,"edge":0}"#,
};
const PLAN: Plan<'static> = Plan {
    lessons: &[FIRST, SECOND],
    scene: SCENE,
    slots: &[2],
    programs: &[RELATIVE, EDGE],
};

const fn span(start: usize, end: usize) -> Span {
    Span { start, end }
}
const A: Basis<'static> = Basis {
    window: 0,
    program: "left",
    slot: 2,
    query: span(12, 25),
    anchor: span(21, 24),
    event: span(0, 11),
    mention: span(7, 10),
    source: span(0, 1),
    value: "a",
};
const B: Basis<'static> = Basis {
    window: 1,
    query: span(13, 26),
    anchor: span(22, 25),
    event: span(0, 12),
    mention: span(8, 11),
    value: "b",
    ..A
};
const C: Basis<'static> = Basis {
    window: 2,
    query: span(25, 38),
    anchor: span(34, 37),
    value: "c",
    ..A
};
const K: Basis<'static> = Basis {
    event: span(12, 24),
    mention: span(20, 23),
    source: span(12, 13),
    value: "k",
    ..C
};
const PATHS: [Basis<'static>; 8] = [
    A,
    Basis {
        program: "first",
        ..A
    },
    B,
    Basis {
        program: "first",
        ..B
    },
    C,
    Basis {
        program: "first",
        ..C
    },
    K,
    Basis {
        program: "first",
        ..K
    },
];

fn approved() -> [u8; 32] {
    // Independent framing of three raw windows, masks, alignment and roster.
    let mut h = blake3::Hasher::new_derive_key("verum-direct-ascii-alignment/1");
    let text = |h: &mut blake3::Hasher, s: &str| {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    };
    h.update(&2u64.to_le_bytes());
    for (source, indices) in [
        (FIRST.text, &[2u64, 1, 2][..]),
        (SECOND.text, &[1, 2]),
        (SCENE.text, &[2, 1, 2]),
    ] {
        text(&mut h, source);
        for n in indices {
            h.update(&n.to_le_bytes());
        }
    }
    for n in [1u64, 2, 2] {
        h.update(&n.to_le_bytes());
    }
    for p in [RELATIVE, EDGE] {
        for field in [p.id, p.cue, p.rule_json] {
            text(&mut h, field);
        }
    }
    h.finalize().into()
}

fn check(
    plan: Plan<'_>,
    bases: &[Basis<'_>],
) -> Result<Checked, verum_proof::paid_provenance::alignment::Failure> {
    let pin = plan.pin()?;
    verify(plan, pin, Evidence { pin, bases })
}

#[test]
fn projection_keeps_both_candidates_even_where_tags_absent() {
    let pin = approved();
    let evidence = Evidence { pin, bases: &PATHS };
    assert_eq!(
        verify(PLAN, pin, evidence),
        Ok(Checked {
            pin,
            bases: 8,
            scene_bases: 4
        })
    );
    assert_eq!(check(PLAN, &PATHS[..7]), Err(Missing(7)));
    for index in [0, 2, 4, 6] {
        let mut paths = PATHS;
        paths.swap(index, index + 1);
        assert_eq!(check(PLAN, &paths), Err(Mismatch(index)));
    }
    for bad in [
        Basis { slot: 1, ..C },
        Basis {
            query: A.query,
            ..C
        },
        Basis {
            anchor: span(29, 33),
            ..C
        },
        Basis {
            event: K.event,
            ..C
        },
        Basis {
            mention: K.mention,
            ..C
        },
        Basis {
            source: K.source,
            ..C
        },
        Basis { value: "k", ..C },
        Basis { window: 0, ..C },
    ] {
        let mut paths = PATHS;
        paths[4] = bad;
        assert_eq!(check(PLAN, &paths), Err(Mismatch(4)));
    }
}

#[test]
fn changing_bytes_masks_slots_or_programs_needs_new_approval_and_replay() {
    let pin = approved();
    let evidence = Evidence { pin, bases: &PATHS };
    let changed = Plan {
        scene: Window {
            text: "c tags box. K lifts box. Who tags box?",
            ..SCENE
        },
        ..PLAN
    };
    let hidden = Plan {
        scene: Window {
            mask: &[2],
            ..SCENE
        },
        ..PLAN
    };
    let slots = Plan {
        slots: &[1],
        ..PLAN
    };
    let crossed = Plan {
        programs: &[EDGE, RELATIVE],
        ..PLAN
    };
    let other = Program {
        rule_json: r#"{"pivot":0,"offset":-1,"width":1,"via":null}"#,
        ..RELATIVE
    };
    let changed_rule = Plan {
        programs: &[other, EDGE],
        ..PLAN
    };
    for plan in [changed, hidden, slots, crossed, changed_rule] {
        assert_eq!(verify(plan, pin, evidence), Err(Approval));
        assert_eq!(verify(plan, plan.pin().unwrap(), evidence), Err(Approval));
    }
    assert!(check(changed, &PATHS).is_ok());
    assert_eq!(check(hidden, &PATHS), Err(Mask(2)));
    assert_eq!(check(slots, &PATHS), Err(Slots));
    assert_eq!(check(crossed, &PATHS), Err(Mismatch(0)));
    assert_eq!(
        check(changed_rule, &PATHS),
        Err(Uncovered {
            window: 0,
            program: 0
        })
    );
    let altered = Window {
        text: "B lifts box. Who tags box? A.",
        ..SECOND
    };
    assert_eq!(
        check(
            Plan {
                lessons: &[FIRST, altered],
                ..PLAN
            },
            &PATHS
        ),
        Err(Lesson {
            window: 1,
            program: 0
        })
    );
}

#[test]
fn slot_addresses_are_absolute_and_strictly_increasing() {
    for slots in [&[][..], &[2, 2], &[2, 1]] {
        assert_eq!(check(Plan { slots, ..PLAN }, &PATHS), Err(Slots));
    }
    let rule = Program {
        cue: r#"["?","who",2]"#,
        rule_json: r#"{"pivot":1,"offset":-2,"width":1,"via":null}"#,
        ..RELATIVE
    };
    let plan = Plan {
        lessons: &[FIRST],
        slots: &[1, 2],
        programs: &[rule],
        ..PLAN
    };
    let paths = [A, Basis { window: 1, ..C }, Basis { window: 1, ..K }];
    assert_eq!(check(plan, &paths).unwrap().scene_bases, 2);
    let mut altered = paths;
    altered[0].slot = 1;
    assert_eq!(check(plan, &altered), Err(Mismatch(0)));
    assert_eq!(
        check(
            Plan {
                programs: &[rule],
                ..PLAN
            },
            &PATHS
        ),
        Err(Unsupported)
    );
}

#[test]
fn repeated_mentions_survive_shared_source_and_shared_spelling() {
    let plan = Plan {
        programs: &[EDGE],
        scene: Window {
            text: "C tags box box. C lifts box. Who tags box?",
            ..SCENE
        },
        ..PLAN
    };
    let first = Basis {
        program: "first",
        query: span(29, 42),
        anchor: span(38, 41),
        event: span(0, 15),
        ..C
    };
    let second = Basis {
        mention: span(11, 14),
        ..first
    };
    let third = Basis {
        event: span(16, 28),
        mention: span(24, 27),
        source: span(16, 17),
        ..first
    };
    let paths = [PATHS[1], PATHS[3], first, second, third];
    assert_eq!(check(plan, &paths).unwrap().scene_bases, 3);
    let mut moved = paths;
    moved[3] = first;
    assert_eq!(check(plan, &moved), Err(Mismatch(3)));
    moved[3] = Basis {
        source: third.source,
        ..second
    };
    assert_eq!(check(plan, &moved), Err(Mismatch(3)));
    let mut extra = paths.to_vec();
    extra.push(third);
    assert_eq!(check(plan, &extra), Err(Extra(5)));
}

#[test]
fn strict_requires_a_real_small_lesson_and_strict_reduction_within_lessons() {
    use verum_proof::paid_provenance::alignment::{freeze_strict, verify_strict};
    let pin = blake3::derive_key("verum-direct-ascii-strict-alignment/1", &approved());
    assert_eq!(freeze_strict(PLAN, pin), Ok(()));
    assert_eq!(freeze_strict(PLAN, approved()), Err(Approval));
    let e = Evidence { pin, bases: &PATHS };
    assert_eq!(verify(PLAN, pin, e), Err(Approval));
    assert_eq!(verify_strict(PLAN, pin, e).unwrap().bases, 8);
    for n in 0..PATHS.len() {
        let truncated = Evidence {
            pin,
            bases: &PATHS[..n],
        };
        assert_eq!(verify_strict(PLAN, pin, truncated), Err(Missing(n)));
    }
    let mut moved = PATHS;
    moved[6] = PATHS[4];
    assert_eq!(
        verify_strict(PLAN, pin, Evidence { pin, bases: &moved }),
        Err(Mismatch(6))
    );

    // A larger scene cannot establish a strict reduction among lessons.
    for scene in [
        SCENE,
        Window {
            text: "C moves box. Who tags box?",
            mask: &[2],
        },
    ] {
        let same = Plan {
            lessons: &[SECOND, SECOND],
            scene,
            ..PLAN
        };
        assert_eq!(
            freeze_strict(same, same.strict_pin().unwrap()),
            Err(NoReduction)
        );
    }
    // Both real masks contain [2], but only the scene has exactly [2].
    let small = Window {
        text: "C moves box. Who tags box lifts?",
        mask: &[2],
    };
    let incomparable = Plan {
        lessons: &[
            Window {
                text: "A tags box. Who tags box lifts? A.",
                mask: &[1, 2],
            },
            Window {
                text: "B lifts box. Who tags box lifts? B.",
                mask: &[2, 3],
            },
        ],
        scene: small,
        ..PLAN
    };
    let root = incomparable.strict_pin().unwrap();
    assert_eq!(freeze_strict(incomparable, root), Err(NoSmallLesson));
    assert_eq!(
        verify_strict(
            incomparable,
            root,
            Evidence {
                pin: root,
                bases: &[]
            }
        ),
        Err(NoSmallLesson)
    );
}

#[test]
fn other_forms_are_explicitly_unsupported() {
    for text in [
        "É tags box. Who tags box?",
        "C tags box. Who tags box? C.",
        "Who tags box?",
    ] {
        assert_eq!(
            check(
                Plan {
                    scene: Window { text, ..SCENE },
                    ..PLAN
                },
                &PATHS
            ),
            Err(Unsupported)
        );
    }
    for rule_json in [
        r#"{"pivot":0,"offset":-2,"width":1,"via":"two-hop"}"#,
        r#"{"pivot":0,"offset":-2,"width":2,"via":null}"#,
        r#"{"pivot":0,"pivot":0,"offset":-2,"width":1,"via":null}"#,
    ] {
        let rule = Program {
            rule_json,
            ..RELATIVE
        };
        assert_eq!(
            check(
                Plan {
                    programs: &[rule],
                    ..PLAN
                },
                &PATHS
            ),
            Err(Unsupported)
        );
    }
}
