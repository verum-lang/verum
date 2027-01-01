use super::*;
use verum_proof::paid_embedding_support::{self as masks, Error as E, Lessons};

// A second observed reduction [0,1,2] -> [1,2]. The final variable and
// projected pivot coincide with the existing pair's [1,2] -> [2].
const OTHER: Pair<'static> = Pair {
    lessons: [
        Lesson {
            owner: "j",
            text: "J who tags pan. Who tags pan? J.",
            mask: &[0, 1, 2],
        },
        Lesson {
            owner: "k",
            text: "K tags cup. Who tags cup? K.",
            mask: &[1, 2],
        },
    ],
    slots: &[1, 2],
    pattern: PAIR.pattern,
    programs: &[Program {
        id: "first",
        rule_json: r#"{"pivot":1,"offset":0,"edge":0,"width":1,"via":null}"#,
    }],
};

#[test]
fn same_unique_image_and_pivot_do_not_justify_choosing_a_mask() {
    run(0, false, false, false, |_, goal, item, evidence| {
        let records = ledger(0, "J who tags pan.", "Who tags pan?", 16, "j")
            .chain(ledger(1, "K tags cup.", "Who tags cup?", 12, "k"))
            .collect::<Box<[_]>>();
        let proof = equal::Evidence {
            closed: true,
            lessons: r::Evidence {
                pin: OTHER.pin().unwrap(),
                closed: true,
                records: &records,
            },
            words: &[
                Image {
                    left: s(16, 19),
                    right: s(12, 15),
                },
                Image {
                    left: s(20, 24),
                    right: s(16, 20),
                },
                Image {
                    left: s(25, 28),
                    right: s(21, 24),
                },
            ],
            pivots: &[equal::Pivot {
                rank: 1,
                position: 2,
                mask_ranks: [2, 1],
                anchors: [s(11, 14), s(7, 10)],
                sources: [s(0, 1); 2],
            }],
        };
        let a = Lessons {
            pair: goal.pair,
            proof: evidence.seeds,
        };
        let b = Lessons { pair: OTHER, proof };
        let pins = [
            equal::pin(PAIR.pin().unwrap()),
            equal::pin(OTHER.pin().unwrap()),
        ];
        let both = masks::Approval {
            closed: true,
            lesson_pins: &pins,
            pair: 0,
            program: 0,
            anchor_pin: goal.prior.anchor_pin,
        };
        let admit = |approval, entries: &[Lessons<'_>]| {
            masks::freeze(approval, entries, goal.selection, goal.extension)
        };
        let alone = masks::Approval {
            lesson_pins: &pins[..1],
            ..both
        };
        let check = || admit(alone, &[a]).unwrap();
        let anchor = evidence.joint.facts.anchor;
        let got = check().verify(item, anchor).unwrap();
        assert_eq!(got.pivot.positions, [2, 4]);
        assert_eq!(got.extension.embedding.outcome, path::Outcome::Unique);
        let mut wrong = BINDINGS[0];
        wrong.positions[1] = 2;
        assert_eq!(
            check().verify(
                item,
                anchor::Evidence {
                    bindings: &[wrong],
                    ..anchor
                }
            ),
            Err(anchor::Error::Position { slot: 0, side: 1 })
        );

        // No new submission or guessed path reaches either refusal.
        for pair in [0, 1] {
            assert_eq!(
                admit(masks::Approval { pair, ..both }, &[a, b]).err(),
                Some(E::Ambiguous {
                    first: 0,
                    second: 1
                })
            );
        }
        assert_eq!(admit(both, &[a]).err(), Some(E::Count));
        assert_eq!(
            admit(
                masks::Approval {
                    closed: false,
                    ..both
                },
                &[a, b]
            )
            .err(),
            Some(E::Open)
        );
        assert_eq!(
            admit(both, &[b, a]).err(),
            Some(E::Lessons(0, equal::Error::Approval))
        );
        let mut cut = b;
        cut.proof.lessons.records = &records[..records.len() - 1];
        assert!(matches!(
            admit(both, &[a, cut]),
            Err(E::Lessons(1, equal::Error::Lessons(r::Failure::Missing(_))))
        ));
        // An earlier conflict cannot excuse incomplete evidence at the tail.
        let mut late = a;
        late.pair.lessons[0].owner = "third_a";
        late.proof.lessons.pin = late.pair.pin().unwrap();
        late.proof.closed = false;
        let all_pins = [pins[0], pins[1], equal::pin(late.proof.lessons.pin)];
        let all = masks::Approval {
            lesson_pins: &all_pins,
            ..both
        };
        assert_eq!(
            admit(all, &[a, b, late]).err(),
            Some(E::Lessons(2, equal::Error::Open))
        );
    });
}

#[test]
fn repeated_support_is_one_mask_but_resealed_larger_slots_are_not_it() {
    run(0, false, false, false, |_, goal, _, evidence| {
        let one = Lessons {
            pair: goal.pair,
            proof: evidence.seeds,
        };
        let mut two = one;
        two.pair.lessons[0].owner = "other_a";
        two.pair.lessons[1].owner = "other_b";
        two.proof.lessons.pin = two.pair.pin().unwrap();
        let approved = masks::Approval {
            closed: true,
            lesson_pins: &[
                equal::pin(one.pair.pin().unwrap()),
                equal::pin(two.pair.pin().unwrap()),
            ],
            pair: 1,
            program: 1,
            anchor_pin: goal.prior.anchor_pin,
        };
        masks::freeze(approved, &[one, two], goal.selection, goal.extension).unwrap();
        let wide = anchor::Approval {
            slots: &[1, 2],
            pivot: 1,
            ..goal.selection
        };
        let changed = masks::Approval {
            anchor_pin: wide.pin().unwrap(),
            ..approved
        };
        assert_eq!(
            masks::freeze(changed, &[one, two], wide, goal.extension).err(),
            Some(E::Slots)
        );
    });
}

#[test]
fn a_unique_extension_cannot_supply_variation_missing_from_the_lessons() {
    run(0, false, false, false, |_, goal, item, evidence| {
        // Keep all ledger addresses and both masks. Reapprove the actual
        // lesson texts so no stale pin can explain the semantic rejection.
        let admit = |text: &'static str| {
            let mut pair = PAIR;
            pair.lessons[1].text = text;
            let mut proof = evidence.seeds;
            proof.lessons.pin = pair.pin().unwrap();
            let approved = masks::Approval {
                closed: true,
                lesson_pins: &[equal::pin(proof.lessons.pin)],
                pair: 0,
                program: 0,
                anchor_pin: goal.prior.anchor_pin,
            };
            masks::freeze(
                approved,
                &[Lessons { pair, proof }],
                goal.selection,
                goal.extension,
            )
            .map(|_| ())
        };
        assert_eq!(admit("B lifts lid. Who tags lid? B."), Ok(()));
        for text in [
            "B lifts box. Who tags box? B.",
            "B lifts BOX. Who tags BOX? B.",
        ] {
            assert_eq!(
                admit(text),
                Err(E::Lessons(0, equal::Error::Lessons(r::Failure::Pattern(2))))
            );
        }
        // Independent control. The two proposed questions alone still
        // yield the unique mapping of box to lid at 2 -> 4.
        let checked = ext::verify(goal.selection.extension_pin, goal.extension, item).unwrap();
        assert_eq!(checked.embedding.outcome, path::Outcome::Unique);
    });
}

#[test]
fn one_registered_support_still_requires_both_extrema_for_each_red_count() {
    use verum_proof::paid_embedding_slots::Failure as SlotFailure;
    const ONE: &[Count<'static>] = &[
        count("Who", 1, 0),
        count("tags", 1, 1),
        count("red", 1, 1),
        count("lid", 1, 1),
    ];
    const LO: &[Image] = &[
        PATH[0],
        PATH[1],
        Image {
            left: s(9, 12),
            right: s(9, 12),
        },
    ];
    const HI: &[Image] = &[
        PATH[0],
        PATH[1],
        Image {
            left: s(9, 12),
            right: s(13, 16),
        },
    ];

    run(0, false, false, false, |_, goal, original, prior| {
        let pins = [equal::pin(PAIR.pin().unwrap())];
        let entries = [Lessons {
            pair: PAIR,
            proof: prior.seeds,
        }];
        for two in [true, false] {
            let mut item = original;
            let mut x = goal.extension;
            // Independent right-hand counts, full matrix and proposed latest
            // image. In the single-red case box may also map to red.
            if two {
                item.plan.right.text = "Who tags red red lid?";
                item.scope_bytes = b"1,2\n1,2,3,4\n";
            } else {
                item.plan.right.text = "Who tags red lid?";
                item.plan.relation = &[A, F, F, F, F, A, F, F, F, F, A, A];
                item.scopes[1] = Scope {
                    mask: &[1, 2, 3],
                    counts: ONE,
                    closed: true,
                };
                item.scope_bytes = b"1,2\n1,2,3\n";
                x.slot.masks[1] = item.scopes[1].mask;
                x.embedding = &[0, 1, 3];
                x.projected = &[1, 3];
                x.expanded = &[L("Who"), L("tags"), L("red"), V(3)];
            }
            assert_eq!(item.plan.left.text, "Who tags box?");
            item.plan_bytes = if two {
                b"Who tags box?\nWho tags red red lid?\n"
            } else {
                b"Who tags box?\nWho tags red lid?\n"
            };
            x.slot.root = item.plan.pin().unwrap();
            x.slot.ppin = blake3::hash(item.plan_bytes).into();
            x.slot.spin = blake3::hash(item.scope_bytes).into();
            x.slot.budget = if two { 10 } else { 7 };
            let admit = |extension: ext::Approval<'_>| {
                let selection = anchor::Approval {
                    extension_pin: extension.pin().unwrap(),
                    ..goal.selection
                };
                let approved = masks::Approval {
                    closed: true,
                    lesson_pins: &pins,
                    pair: 0,
                    program: 0,
                    anchor_pin: selection.pin().unwrap(),
                };
                (selection, approved)
            };
            let (selection, approved) = admit(x);
            let mut cut = x;
            cut.slot.masks[1] = if two { &[1, 2, 3] } else { &[1, 2] };
            assert_eq!(
                masks::freeze(approved, &entries, selection, cut).err(),
                Some(E::Approval)
            );
            let (other, changed) = admit(cut);
            assert_eq!(
                masks::freeze(changed, &entries, other, cut).err(),
                Some(E::UnsupportedChoice)
            );

            let freeze = || masks::freeze(approved, &entries, selection, x).unwrap();
            let frozen = freeze();
            let (lo, hi) = if two { (PATH, PATH) } else { (LO, HI) };
            item.evidence = path::Evidence {
                pin: x.slot.root,
                earliest: Witness::Full(lo),
                latest: Witness::Full(hi),
            };
            let binding = anchor::Binding {
                positions: [2, x.embedding[2]],
                mask_ranks: [1, if two { 3 } else { 2 }],
                image: hi[2],
            };
            let proof = anchor::Evidence {
                pin: approved.anchor_pin,
                bindings: &[binding],
            };
            let checked = frozen.verify(item, proof);
            let failure = |why| {
                Err(anchor::Error::Extension(ext::Error::Replay(
                    SlotFailure::Replay(0, why),
                )))
            };
            if two {
                let got = checked.unwrap();
                assert_eq!(got.pivot, BINDINGS[0]);
                assert_eq!(got.extension.embedding.steps, 10);
                assert_eq!(&*got.extension.inserted, &[2, 3]);
            } else {
                assert_eq!(
                    checked,
                    Err(anchor::Error::Extension(ext::Error::Ambiguous))
                );
                let mut forged = item;
                forged.evidence.earliest = Witness::Full(hi);
                assert_eq!(
                    freeze().verify(forged, proof),
                    failure(path::Failure::Mismatch(path::Direction::Earliest))
                );
            }
            let mut partial = item;
            partial.evidence.latest = Witness::Missing;
            assert_eq!(
                freeze().verify(partial, proof),
                failure(path::Failure::Incomplete)
            );
            let mut low = x;
            low.slot.budget -= 1;
            let (selection, approved) = admit(low);
            let frozen = masks::freeze(approved, &entries, selection, low).unwrap();
            assert_eq!(
                frozen.verify(
                    item,
                    anchor::Evidence {
                        pin: approved.anchor_pin,
                        ..proof
                    }
                ),
                failure(path::Failure::Budget)
            );
        }
    });
}

fn with_stable_lesson(
    check: impl FnOnce([Lessons<'_>; 2], Goal<'_>, Submission<'_>, Evidence<'_>),
) {
    // Both variables genuinely change in the lessons. In the new questions
    // only position 2 changes (box -> lid), while tags stays at position 1.
    const WIDE: Pair<'static> = Pair {
        lessons: [
            Lesson {
                text: "J who read pan. Who read pan? J.",
                ..OTHER.lessons[0]
            },
            Lesson {
                text: "K sees cup. Who sees cup? K.",
                ..OTHER.lessons[1]
            },
        ],
        pattern: &[L("who"), V(1), V(2)],
        ..OTHER
    };
    run(0, false, false, false, |_, goal, item, evidence| {
        let records = ledger(0, "J who read pan.", "Who read pan?", 16, "j")
            .chain(ledger(1, "K sees cup.", "Who sees cup?", 12, "k"))
            .collect::<Box<[_]>>();
        let proof = equal::Evidence {
            closed: true,
            lessons: r::Evidence {
                pin: WIDE.pin().unwrap(),
                closed: true,
                records: &records,
            },
            words: &[
                Image {
                    left: s(16, 19),
                    right: s(12, 15),
                },
                Image {
                    left: s(20, 24),
                    right: s(16, 20),
                },
                Image {
                    left: s(25, 28),
                    right: s(21, 24),
                },
            ],
            pivots: &[equal::Pivot {
                rank: 1,
                position: 2,
                mask_ranks: [2, 1],
                anchors: [s(11, 14), s(7, 10)],
                sources: [s(0, 1); 2],
            }],
        };
        let entries = [
            Lessons {
                pair: goal.pair,
                proof: evidence.seeds,
            },
            Lessons { pair: WIDE, proof },
        ];
        check(entries, goal, item, evidence);
    });
}

#[test]
fn a_lesson_variable_that_stays_literal_across_widths_is_not_a_contender() {
    with_stable_lesson(|entries, goal, item, evidence| {
        let Lessons { pair, proof } = entries[1];
        let pins = entries.map(|e| equal::pin(e.pair.pin().unwrap()));
        assert!(equal::verify(pins[1], pair, proof).is_ok());
        let approved = masks::Approval {
            closed: true,
            lesson_pins: &pins,
            pair: 0,
            program: 0,
            anchor_pin: goal.selection.pin().unwrap(),
        };
        let token = masks::freeze(approved, &entries, goal.selection, goal.extension).unwrap();
        let checked = token.verify(item, evidence.joint.facts.anchor).unwrap();
        assert_eq!(checked.extension.embedding.outcome, path::Outcome::Unique);
        assert_eq!(checked.pivot.positions, [2, 4]);

        // Keep the same final pivot, but bind the other support and its rank.
        let wide = anchor::Approval {
            slots: pair.slots,
            pivot: 1,
            ..goal.selection
        };
        let other = masks::Approval {
            pair: 1,
            anchor_pin: wide.pin().unwrap(),
            ..approved
        };
        assert_eq!(
            masks::freeze(other, &entries, wide, goal.extension).err(),
            Some(E::UnsupportedChoice)
        );

        // A fresh approval cannot turn the unchanged spelling into a change.
        let forced = ext::Approval {
            pattern: &[L("Who"), V(1), V(2)],
            expanded: &[L("Who"), V(1), L("red"), L("red"), V(4)],
            ..goal.extension
        };
        assert_eq!(
            ext::verify(forced.pin().unwrap(), forced, item),
            Err(ext::Error::Pattern(1))
        );
    });
}

#[path = "stable.rs"]
mod stable_profile;

#[path = "stable_joint.rs"]
mod stable_joint;
