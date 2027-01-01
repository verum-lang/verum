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
