use super::{cross::ledger, *};
use verum_proof::{
    paid_embedding_cross::{self as bridge, Error, Evidence, Goal},
    paid_embedding_equal as equal, paid_embedding_joint as joint,
    paid_provenance::renaming::{self as r, Lesson, Pair, Program, Record},
};

// Both programs fit both lessons and each has one physical anchor.
// After insertion the relative rule would copy RED, a question word.
const PAIR: Pair<'static> = Pair {
    lessons: [
        Lesson {
            owner: "a",
            text: "A tags box. Who tags box? A.",
            mask: &[1, 2],
        },
        Lesson {
            owner: "b",
            text: "B lifts lid. Who tags lid? B.",
            mask: &[2],
        },
    ],
    slots: &[2],
    pattern: &[L("who"), L("tags"), V(2)],
    programs: &[
        Program {
            id: "first",
            rule_json: r#"{"pivot":0,"offset":0,"edge":0,"width":1,"via":null}"#,
        },
        Program {
            id: "back",
            rule_json: r#"{"pivot":0,"offset":-2,"width":1,"via":null}"#,
        },
    ],
};

pub(super) fn run(
    program: usize,
    wide: bool,
    repeated: bool,
    split: bool,
    check: impl FnOnce([u8; 32], Goal<'_>, Submission<'_>, Evidence<'_>),
) {
    let pp = PAIR.pin().unwrap();
    let choice = bridge::choice(equal::pin(pp), program);
    let (mut prior, mut selection, extension, item) = fixture();
    let bindings = [
        anchor::Binding {
            positions: [1, 1],
            mask_ranks: [0, 0],
            image: PATH[1],
        },
        BINDINGS[0],
    ];
    if wide {
        selection.slots = &[1, 2];
        selection.pivot = 1;
    }
    prior.anchor_pin = selection.pin().unwrap();
    prior.sources[1].facts = if split {
        "B tags RED red. B lifts lid."
    } else if repeated {
        "B tags RED red lid LID."
    } else {
        "B tags RED red lid."
    };
    let goal = Goal {
        pair: PAIR,
        program,
        prior,
        selection,
        extension,
    };
    let jp = joint::pin(prior.pin().unwrap());
    let pin = bridge::pin(choice, jp);

    // Independent byte positions and a complete lesson roster.
    let seed_log = ledger(0, "A tags box.", "Who tags box?", 12, "a")
        .chain(ledger(1, "B lifts lid.", "Who tags lid?", 13, "b"))
        .flat_map(|r| {
            let other = match r {
                Record::Copy {
                    slot,
                    query,
                    anchor,
                    source,
                    value,
                    ..
                } => Some(Record::Copy {
                    program: "back",
                    slot,
                    query,
                    anchor,
                    source,
                    value,
                }),
                _ => None,
            };
            std::iter::once(r).chain(other)
        })
        .collect::<Box<[_]>>();
    let pivot = equal::Pivot {
        rank: 0,
        position: 2,
        mask_ranks: [1, 0],
        anchors: [s(7, 10), s(8, 11)],
        sources: [s(0, 1); 2],
    };
    let seeds = equal::Evidence {
        closed: true,
        lessons: r::Evidence {
            pin: pp,
            closed: true,
            records: &seed_log,
        },
        words: &[
            Image {
                left: s(12, 15),
                right: s(13, 16),
            },
            Image {
                left: s(16, 20),
                right: s(17, 21),
            },
            Image {
                left: s(21, 24),
                right: s(22, 25),
            },
        ],
        pivots: &[pivot, pivot],
    };
    let mut contacts = ALL;
    if repeated {
        contacts[8] = hit(1, 4, s(17, 20), 0, s(19, 22));
    }
    if split {
        contacts[7] = hit(1, 4, s(17, 20), 1, s(24, 27));
    }
    let mut facts = proof(prior, &contacts[..8 + usize::from(repeated)]);
    facts.anchor.bindings = &bindings[usize::from(!wide)..];
    let rows = [
        joint::Row {
            side: 0,
            row: 0,
            event: s(0, 10),
            indices: &[0, 1],
        },
        joint::Row {
            side: 1,
            row: 0,
            event: s(0, if repeated { 22 } else { 18 }),
            indices: &[2, 3, 6, 7],
        },
    ];
    let joint = joint::Evidence {
        pin: jp,
        closed: true,
        facts,
        rows: &rows[..if split { 1 } else { 2 }],
    };
    let log = ledger(2, prior.sources[0].facts, item.plan.left.text, 0, "a")
        .chain(ledger(
            3,
            prior.sources[1].facts,
            item.plan.right.text,
            0,
            "b",
        ))
        .map(|r| match r {
            Record::Copy {
                slot,
                query,
                anchor,
                source,
                value,
                ..
            } => Record::Copy {
                program: PAIR.programs[program].id,
                slot,
                query,
                anchor,
                source,
                value,
            },
            _ => r,
        })
        .collect::<Box<[_]>>();
    let ledger = r::Evidence {
        pin,
        closed: true,
        records: &log,
    };
    check(
        pin,
        goal,
        item,
        Evidence {
            seeds,
            joint,
            ledger,
        },
    );
}

#[test]
fn both_red_slots_survive_and_every_copy_is_checked() {
    run(0, false, false, false, |pin, goal, item, evidence| {
        let check = |e| bridge::verify(pin, goal, item, e);
        let ok = check(evidence).unwrap();
        let pivot = ok.joint.facts.anchor.pivot;
        assert_eq!(pivot.positions, [2, 4]);
        assert_eq!(pivot.mask_ranks, [1, 3]);
        assert_eq!(pivot.image, PATH[2]);
        assert_eq!(ok.joint.facts.contacts, [2, 6]);
        for (i, slot, query, anchor, value) in [
            (0, 2, s(9, 12), s(7, 10), "a"),
            (1, 4, s(17, 20), s(15, 18), "b"),
        ] {
            assert_eq!(
                ok.copies[i],
                Record::Copy {
                    program: "first",
                    slot,
                    query,
                    anchor,
                    source: s(0, 1),
                    value,
                }
            );
        }
        let mut bad = evidence;
        bad.ledger.closed = false;
        assert_eq!(check(bad), Err(Error::Ledger(r::Failure::Open)));
        let mut bad = evidence;
        bad.ledger.records = &bad.ledger.records[..11];
        assert_eq!(check(bad), Err(Error::Ledger(r::Failure::Missing(11))));
        let mut log = Box::<[_]>::from(evidence.ledger.records);
        log.swap(6, 8); // same red mention, different query position
        let change = |records| {
            bridge::verify(
                pin,
                goal,
                item,
                Evidence {
                    ledger: r::Evidence {
                        records,
                        ..evidence.ledger
                    },
                    ..evidence
                },
            )
            .err()
        };
        assert_eq!(change(&log), Some(Error::Ledger(r::Failure::Mismatch(6))));
        let mut copied = Box::<[_]>::from(evidence.ledger.records);
        copied[11] = copied[3];
        assert_eq!(
            change(&copied),
            Some(Error::Ledger(r::Failure::Mismatch(11)))
        );
        let mut bad = evidence;
        bad.joint.facts.contacts = &ALL[..7];
        assert_eq!(
            check(bad),
            Err(Error::Joint(joint::Error::Facts(facts::Error::Missing(7))))
        );
        let wrong = Goal { program: 1, ..goal };
        assert_eq!(
            bridge::verify(pin, wrong, item, evidence),
            Err(Error::Approval)
        );
    });
}

#[test]
fn fresh_joint_approval_does_not_rebind_the_rank_or_repair_the_rule() {
    run(0, true, false, false, |pin, goal, item, evidence| {
        // [1,2] with pivot 1 has exactly the same final binding as [2] with pivot 0.
        assert_eq!(bridge::verify(pin, goal, item, evidence), Err(Error::Slots));
    });
    run(1, false, false, false, |pin, goal, item, evidence| {
        assert_eq!(
            bridge::verify(pin, goal, item, evidence),
            Err(Error::Ledger(r::Failure::Uncovered {
                window: 3,
                program: 1
            }))
        );
    });
    run(0, false, false, true, |pin, goal, item, evidence| {
        assert_eq!(
            bridge::verify(pin, goal, item, evidence),
            Err(Error::Split(1))
        );
    });
}

#[test]
fn two_pivots_with_one_edge_source_require_both_copies_before_ambiguity() {
    run(0, false, true, false, |pin, goal, item, evidence| {
        assert_eq!(
            bridge::verify(pin, goal, item, evidence),
            Err(Error::Ambiguous(1))
        );
        let mut cut = evidence;
        cut.ledger.records = &cut.ledger.records[..13];
        assert_eq!(
            bridge::verify(pin, goal, item, cut),
            Err(Error::Ledger(r::Failure::Missing(13)))
        );
    });
}

#[path = "registry_cases.rs"]
mod registry_cases;

#[path = "support.rs"]
mod support;
