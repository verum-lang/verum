//! The equal-width contract preserves classes within a pair. The extension
//! names each changed class once. A matching tag at every index is insufficient.
use super::*;
use verum_proof::{
    paid_embedding::{
        self as path,
        Cell::{Allowed as A, Forbidden as F},
        Sequence, Witness,
    },
    paid_embedding_anchor as anchor, paid_embedding_extension as ext,
    paid_embedding_scope::{Count, Scope},
    paid_embedding_slots::{Failure as SlotFailure, Slot, Submission},
    paid_embedding_support::{self as support, Error as E, Lessons},
};

struct Seed {
    pair: Pair<'static>,
    words: [Image; 5],
    pivots: [Pivot; 1],
    records: Box<[Record<'static>]>,
}

impl Seed {
    // Variants 0,1 put the same words in opposite physical order.
    // Variant 2 has two equal nonpivot variables, despite different case.
    fn new(wide: bool, variant: usize) -> Self {
        let (a, b) = match (wide, variant) {
            (false, 0) => (
                "A tags red wet box. Who tags red wet box? A.",
                "B lifts tan sky lid. Who tags tan sky lid? B.",
            ),
            (false, 1) => (
                "A tags wet red box. Who tags wet red box? A.",
                "B lifts sky tan lid. Who tags sky tan lid? B.",
            ),
            (false, 2) => (
                "A tags red red box. Who tags red RED box? A.",
                "B lifts tan tan lid. Who tags tan TAN lid? B.",
            ),
            (true, 0) => (
                "A who tags red wet box. Who tags red wet box? A.",
                "B tags tan sky lid. Who tags tan sky lid? B.",
            ),
            (true, 1) => (
                "A who tags wet red box. Who tags wet red box? A.",
                "B tags sky tan lid. Who tags sky tan lid? B.",
            ),
            (true, 2) => (
                "A who tags red red box. Who tags red RED box? A.",
                "B tags tan tan lid. Who tags tan TAN lid? B.",
            ),
            _ => unreachable!(),
        };
        let masks: [&[usize]; 2] = if wide {
            [&[0, 1, 2, 3, 4], &[1, 2, 3, 4]]
        } else {
            [&[1, 2, 3, 4], &[2, 3, 4]]
        };
        let pair = Pair {
            lessons: [
                Lesson {
                    owner: "a",
                    text: a,
                    mask: masks[0],
                },
                Lesson {
                    owner: "b",
                    text: b,
                    mask: masks[1],
                },
            ],
            slots: masks[1],
            pattern: &[L("who"), L("tags"), V(2), V(3), V(4)],
            programs: if wide {
                &[Program {
                    id: "first",
                    rule_json: r#"{"pivot":3,"width":1,"offset":0,"edge":0,"via":null}"#,
                }]
            } else {
                &[Program {
                    id: "first",
                    rule_json: r#"{"pivot":2,"width":1,"offset":0,"edge":0,"via":null}"#,
                }]
            },
        };
        let starts = if wide { [24, 20] } else { [20, 21] };
        let words = [(0, 3), (4, 4), (9, 3), (13, 3), (17, 3)]
            .map(|(k, n)| image(starts[0] + k, starts[1] + k, n));
        let records = starts
            .into_iter()
            .enumerate()
            .flat_map(|(side, q)| {
                let base = q - 13;
                let repeated = variant == 2;
                [
                    Some(row(side, q - 2)),
                    (wide && side == 0).then(|| contact(0, q, 2, 3)),
                    (side == 0 || wide).then(|| contact(1, q + 4, base - 5, 4)),
                    Some(contact(2, q + 9, base, 3)),
                    repeated.then(|| contact(2, q + 9, base + 4, 3)),
                    repeated.then(|| contact(3, q + 13, base, 3)),
                    Some(contact(3, q + 13, base + 4, 3)),
                    Some(contact(4, q + 17, base + 8, 3)),
                    Some(copy("first", 4, q + 17, base + 8, ["a", "b"][side])),
                ]
                .into_iter()
                .flatten()
            })
            .collect();
        let pivots = [Pivot {
            rank: if wide { 3 } else { 2 },
            position: 4,
            mask_ranks: if wide { [4, 3] } else { [3, 2] },
            anchors: starts.map(|q| s(q - 5, q - 2)),
            sources: [s(0, 1); 2],
        }];
        Self {
            pair,
            words,
            pivots,
            records,
        }
    }
    fn entry(&self) -> Lessons<'_> {
        Lessons {
            pair: self.pair,
            proof: Evidence {
                closed: true,
                lessons: seeds(self.pair, &self.records),
                words: &self.words,
                pivots: &self.pivots,
            },
        }
    }
}

#[test]
fn singleton_transfer_must_not_hide_another_support() {
    // The two fresh singleton positions must be distinct in the lessons too.
    // Both literal words are shared. The two inserted copies have total 2,
    // leaving exactly three ordered destinations for the three changed words.
    let plan = path::Plan {
        closed: true,
        left: Sequence {
            owner: "short",
            text: "Who tags old big box?",
        },
        right: Sequence {
            owner: "long",
            text: "Who tags sun sun hot wet lid?",
        },
        relation: &[
            A, F, F, F, F, F, F, F, A, F, F, F, F, F, F, F, F, F, A, A, A, F, F, F, F, A, A, A, F,
            F, F, F, A, A, A,
        ],
    };
    let masks: [&[usize]; 2] = [&[1, 2, 3, 4], &[1, 2, 3, 4, 5, 6]];
    let count = |word: &'static str| Count {
        word,
        total: if word == "sun" { 2 } else { 1 },
        selected: match word {
            "Who" => 0,
            "sun" => 2,
            _ => 1,
        },
    };
    let left = ["Who", "tags", "old", "big", "box"].map(count);
    let right = ["Who", "tags", "sun", "hot", "wet", "lid"].map(count);
    let images = [
        image(0, 0, 3),
        image(4, 4, 4),
        image(9, 17, 3),
        image(13, 21, 3),
        image(17, 25, 3),
    ];
    let item = Submission {
        id: 7,
        plan,
        plan_bytes: b"plan",
        scope_bytes: b"scope",
        scopes: [
            Scope {
                mask: masks[0],
                counts: &left,
                closed: true,
            },
            Scope {
                mask: masks[1],
                counts: &right,
                closed: true,
            },
        ],
        evidence: path::Evidence {
            pin: plan.pin().unwrap(),
            earliest: Witness::Full(&images),
            latest: Witness::Full(&images),
        },
    };
    let mut counts = [0; 3];
    for first in 0..6 {
        for second in 0..6 {
            let set = [first, second].map(|k| Seed::new(k >= 3, k % 3));
            let entries = set.each_ref().map(Seed::entry);
            let pins = entries.map(|e| equal::pin(e.proof.lessons.pin));
            for pair in 0..2 {
                let candidate = [first, second][pair];
                let wide = candidate >= 3;
                let slot = Slot {
                    id: item.id,
                    root: item.evidence.pin,
                    masks,
                    budget: 14,
                    ppin: blake3::hash(item.plan_bytes).into(),
                    spin: blake3::hash(item.scope_bytes).into(),
                };
                let x = ext::Approval {
                    closed: true,
                    slot,
                    embedding: &[0, 1, 4, 5, 6],
                    projected: &[1, 4, 5, 6],
                    pattern: &[L("Who"), L("tags"), V(2), V(3), V(4)],
                    expanded: &[L("Who"), L("tags"), L("sun"), L("sun"), V(4), V(5), V(6)],
                };
                let selection = anchor::Approval {
                    extension_pin: x.pin().unwrap(),
                    slots: entries[pair].pair.slots,
                    pivot: if wide { 3 } else { 2 },
                };
                let approved = support::Approval {
                    closed: true,
                    lesson_pins: &pins,
                    pair,
                    program: 0,
                    anchor_pin: selection.pin().unwrap(),
                };
                let got = support::freeze(approved, &entries, selection, x);
                // Two independent bits describe the oracle: the fixed contact
                // belongs to the minor mask, or the two variables coincide.
                if (first >= 3) != (second >= 3) {
                    assert_eq!(
                        got.err(),
                        Some(E::Ambiguous {
                            first: 0,
                            second: 1
                        })
                    );
                    counts[0] += 1;
                    continue;
                }
                if candidate % 3 == 2 {
                    assert_eq!(got.err(), Some(E::UnsupportedChoice));
                    counts[1] += 1;
                    continue;
                }
                let bindings = [1, 2, 3, 4].map(|i| anchor::Binding {
                    positions: [i, if i == 1 { 1 } else { i + 2 }],
                    mask_ranks: [i - 1, if i == 1 { 0 } else { i + 1 }],
                    image: images[i],
                });
                let proof = anchor::Evidence {
                    pin: approved.anchor_pin,
                    bindings: &bindings[usize::from(!wide)..],
                };
                let checked = got.unwrap().verify(item, proof).unwrap();
                assert_eq!(checked.pivot, bindings[3]);
                assert_eq!(checked.extension.embedding.steps, 14);
                counts[2] += 1;
                if first != 0 || second != 1 || pair != 0 {
                    continue;
                }

                // Fixed registration, swapped equal-length lesson packets.
                assert_eq!(
                    support::freeze(approved, &[entries[1], entries[0]], selection, x).err(),
                    Some(E::Lessons(0, Error::Approval))
                );
                for budget in [0, 13, 14, usize::MAX] {
                    let x = ext::Approval {
                        slot: Slot { budget, ..slot },
                        ..x
                    };
                    let a = anchor::Approval {
                        extension_pin: x.pin().unwrap(),
                        ..selection
                    };
                    let p = support::Approval {
                        anchor_pin: a.pin().unwrap(),
                        ..approved
                    };
                    let replay = |input| {
                        support::freeze(p, &entries, a, x).unwrap().verify(
                            input,
                            anchor::Evidence {
                                pin: p.anchor_pin,
                                ..proof
                            },
                        )
                    };
                    for (changed, err) in [
                        (Submission { id: 8, ..item }, SlotFailure::Order(0)),
                        (
                            Submission {
                                plan_bytes: b"plan ",
                                ..item
                            },
                            SlotFailure::PlanPin(0),
                        ),
                        (
                            Submission {
                                scope_bytes: b"scope ",
                                ..item
                            },
                            SlotFailure::ScopePin(0),
                        ),
                    ] {
                        assert_eq!(
                            replay(changed).unwrap_err(),
                            anchor::Error::Extension(ext::Error::Replay(err))
                        );
                    }
                    if budget < 14 {
                        assert_eq!(
                            replay(item).unwrap_err(),
                            anchor::Error::Extension(ext::Error::Replay(SlotFailure::Replay(
                                0,
                                path::Failure::Budget
                            )))
                        );
                    } else {
                        assert_eq!(replay(item).unwrap().extension.embedding.steps, 14);
                    }
                }
            }
        }
    }
    assert_eq!(counts, [36, 12, 24]);
}
