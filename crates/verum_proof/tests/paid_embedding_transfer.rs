//! Enumerate every increasing injection independently of the replay scans.
use verum_proof::{
    paid_embedding::{
        Cell, Direction, Evidence, Failure, Image, Plan, Sequence,
        Witness::{Blocked, Full},
    },
    paid_embedding_scope::{Count, Scope},
    paid_embedding_slots::{self as slots, Registry, Slot, Submission},
    paid_embedding_transfer::{Outcome, verify},
    paid_suffix::Span,
};

const MASKS: [&[usize]; 8] = [&[], &[0], &[1], &[0, 1], &[2], &[0, 2], &[1, 2], &[0, 1, 2]];
fn site(start: usize) -> Span {
    Span {
        start,
        end: start + 3,
    }
}
fn image(i: usize, j: usize) -> Image {
    Image {
        left: site(4 * i),
        right: site([1, 5, 11][j]),
    }
}

#[test]
fn every_two_by_three_relation_and_all_pairs_of_masks() {
    let mut cases = 0;
    let mut supported = 0;
    let mut globally_ambiguous = 0;
    for bits in 0u8..64 {
        let allows = |i: usize, j: usize| bits & (1u8 << (i * 3 + j)) != 0;
        let cells: [Cell; 6] = std::array::from_fn(|k| {
            if allows(k / 3, k % 3) {
                Cell::Allowed
            } else {
                Cell::Forbidden
            }
        });
        let plan = Plan {
            left: Sequence {
                owner: "a",
                text: "red red?",
            },
            right: Sequence {
                owner: "b",
                text: " red\tred   red?\n",
            },
            relation: &cells,
            closed: true,
        };
        let root = plan.pin().unwrap();
        let mut paths = [[0; 2]; 3];
        let mut count = 0;
        for a in 0..3 {
            for b in a + 1..3 {
                if allows(0, a) && allows(1, b) {
                    paths[count] = [a, b];
                    count += 1;
                }
            }
        }
        let paths = &paths[..count];
        // The three possible full maps in these dimensions form a chain
        // in coordinate order. Otherwise only empty or one-step paths exist.
        let full = |p: Option<&[usize; 2]>| p.map(|&[a, b]| [image(0, a), image(1, b)]);
        let lo = full(paths.first());
        let hi = full(paths.last());
        let f = (0..3).find(|&j| allows(0, j)).map(|j| image(0, j));
        let b = (0..3).rfind(|&j| allows(1, j)).map(|j| image(1, j));
        let earliest = match &lo {
            Some(path) => Full(path),
            None => Blocked {
                path: f.as_slice(),
                at: site(if f.is_some() { 4 } else { 0 }),
            },
        };
        let latest = match &hi {
            Some(path) => Full(path),
            None => Blocked {
                path: b.as_slice(),
                at: site(if b.is_some() { 0 } else { 4 }),
            },
        };
        let evidence = Evidence {
            pin: root,
            earliest,
            latest,
        };
        for (l, &left) in MASKS[..4].iter().enumerate() {
            for (r, &right) in MASKS.iter().enumerate() {
                // These opaque bytes stand for the test registrar's fixed
                // encoding of relation bits and two mask bitsets, not JSON.
                let plan_bytes = [bits];
                let scope_bytes = [bits, l as u8, r as u8];
                let slot = Slot {
                    id: 0,
                    ppin: blake3::hash(&plan_bytes).into(),
                    spin: blake3::hash(&scope_bytes).into(),
                    root,
                    masks: [left, right],
                    budget: 6,
                };
                let lc = [Count {
                    word: "red",
                    total: 2,
                    selected: left.len(),
                }];
                let rc = [Count {
                    word: "red",
                    total: 3,
                    selected: right.len(),
                }];
                let item = Submission {
                    id: 0,
                    plan_bytes: &plan_bytes,
                    scope_bytes: &scope_bytes,
                    plan,
                    evidence,
                    scopes: [
                        Scope {
                            mask: left,
                            counts: &lc,
                            closed: true,
                        },
                        Scope {
                            mask: right,
                            counts: &rc,
                            closed: true,
                        },
                    ],
                };
                let registry = Registry {
                    slots: &[slot],
                    closed: true,
                };
                let result = verify(registry, &[item]).unwrap();
                assert_eq!(result.len(), 1);
                assert_eq!(result[0].embedding.slot, slot);
                let outcome = result[0].transfer;
                let carries = |p: &[usize; 2]| left.iter().map(|&i| p[i]).eq(right.iter().copied());
                if paths.is_empty() {
                    assert_eq!(outcome, Outcome::NoEmbedding);
                } else if left.len() != right.len() {
                    assert_eq!(outcome, Outcome::DifferentSizes);
                } else if left.is_empty() {
                    assert_eq!(outcome, Outcome::EmptyMasks);
                } else if paths.iter().all(carries) {
                    assert_eq!(outcome, Outcome::Universal);
                    supported += 1;
                    globally_ambiguous += usize::from(paths.len() > 1);
                } else {
                    let Outcome::Counterexample {
                        direction,
                        rank,
                        image: actual_site,
                        actual,
                        required,
                    } = outcome
                    else {
                        panic!("missing counterexample {bits}/{l}/{r}");
                    };
                    let path = match direction {
                        Direction::Earliest => paths.first(),
                        Direction::Latest => paths.last(),
                    }
                    .unwrap();
                    assert!(!carries(path));
                    assert_eq!(actual, path[left[rank]]);
                    assert_eq!(required, right[rank]);
                    assert_ne!(actual, required);
                    assert_eq!(actual_site, image(left[rank], actual));
                }
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 2048);
    // 20 relations admit one map (3 nonempty source masks each). Eight
    // admit two maps with a shared selected position. The four relations
    // with three maps have no shared position.
    assert_eq!((supported, globally_ambiguous), (68, 8));
}

#[test]
fn incomparable_embeddings_preserve_direction_before_rank_across_masks() {
    use Cell::{Allowed as A, Forbidden as F};
    use verum_proof::paid_embedding::Outcome::Ambiguous;

    // Four full maps [0 or 1, 2, 3 or 4]. Only the middle image is fixed.
    // The 2 x 3 exhaustive test above cannot express incomparable paths.
    let plan = Plan {
        left: Sequence { owner: "a", text: "red red red?" },
        right: Sequence { owner: "b", text: " red\tred   red red red?\n" },
        relation: &[A, A, F, F, F, F, F, A, F, F, F, F, F, A, A],
        closed: true,
    };
    let root = plan.pin().unwrap();
    let end = |start| Image { left: site(8), right: site(start) };
    let lo = [image(0, 0), image(1, 2), end(15)];
    let hi = [image(0, 1), image(1, 2), end(19)];
    let plan_bytes = b"red red red?\n red\tred   red red red?\n11000/00100/00011";
    let masks: [[&[usize]; 2]; 3] = [
        [&[1], &[2]],
        [&[1, 2], &[2, 3]],
        [&[0, 2], &[0, 4]],
    ];
    let files: [&[u8]; 3] = [b"1/2", b"12/23", b"02/04"];
    let slots: [_; 3] = std::array::from_fn(|i| Slot {
        id: i as u64,
        ppin: blake3::hash(plan_bytes).into(),
        spin: blake3::hash(files[i]).into(),
        root,
        masks: masks[i],
        budget: 8,
    });
    let counts = masks.map(|[a, b]| [
        [Count { word: "red", total: 3, selected: a.len() }],
        [Count { word: "red", total: 5, selected: b.len() }],
    ]);
    let mut items: [_; 3] = std::array::from_fn(|i| Submission {
        id: slots[i].id,
        plan_bytes,
        scope_bytes: files[i],
        plan,
        scopes: std::array::from_fn(|side| Scope {
            mask: masks[i][side],
            counts: &counts[i][side],
            closed: true,
        }),
        evidence: Evidence { pin: root, earliest: Full(&lo), latest: Full(&hi) },
    });
    let reg = Registry { closed: true, slots: &slots };
    let got = verify(reg, &items).unwrap();
    for entry in got.iter() {
        assert_eq!(entry.embedding.result.steps, 8);
        assert_eq!(entry.embedding.result.outcome, Ambiguous {
            at: site(0), earliest: site(1), latest: site(5),
        });
    }
    assert_eq!(got[0].transfer, Outcome::Universal);
    assert_eq!(got[1].transfer, Outcome::Counterexample {
        direction: Direction::Latest, rank: 1, image: hi[2], actual: 4, required: 3,
    });
    // Latest fails at rank zero, but the lower bound fails at rank one.
    assert_eq!(got[2].transfer, Outcome::Counterexample {
        direction: Direction::Earliest, rank: 1, image: lo[2], actual: 3, required: 4,
    });
    // A valid intermediate path agrees on the only selected coordinate
    // of slot zero. It still cannot replace the required latest path.
    let interior = [lo[0], hi[1], hi[2]];
    items[0].evidence.latest = Full(&interior);
    assert_eq!(verify(reg, &items), Err(slots::Failure::Replay(
        0, Failure::Mismatch(Direction::Latest),
    )));
}

#[test]
fn same_bytes_in_two_axes_have_local_ordinals_and_never_commit_a_partial_roster() {
    // All three words are eligible. [8,11) is the last in one raw axis
    // and the first in another, so the same image has opposite diagnoses.
    let texts = ["red red red?", "        red red red?"];
    let paths = [0, 8, 16].map(|start| [Image { left: site(0), right: site(start) }]);
    let masks: [&[usize]; 2] = [&[0], &[2]];
    let files: [&[u8]; 2] = [b"0/0", b"0/2"];
    let left = Scope {
        mask: &[0],
        counts: &[Count { word: "red", total: 1, selected: 1 }],
        closed: true,
    };
    let right = [Count { word: "red", total: 3, selected: 1 }];
    let make = |id, i: usize| {
        let plan = Plan {
            left: Sequence { owner: "L", text: "red?" },
            right: Sequence { owner: "R", text: texts[i] },
            relation: &[Cell::Allowed; 3],
            closed: true,
        };
        let root = plan.pin().unwrap();
        let plan_bytes = texts[i].as_bytes();
        let slot = Slot {
            id,
            ppin: blake3::hash(plan_bytes).into(),
            spin: blake3::hash(files[i]).into(),
            root,
            masks: [left.mask, masks[i]],
            budget: 2,
        };
        let item = Submission {
            id, plan_bytes, scope_bytes: files[i], plan,
            scopes: [left, Scope { mask: masks[i], counts: &right, closed: true }],
            evidence: Evidence {
                pin: root, earliest: Full(&paths[i]), latest: Full(&paths[i + 1]),
            },
        };
        (slot, item)
    };
    let [(a, x), (b, y), (c, z)] = [make(11, 0), make(22, 1), make(33, 0)];
    let registry = Registry { slots: &[a, b, c], closed: true };
    let mut items = [x, y, z];
    let checked = verify(registry, &items).unwrap();
    let image = paths[1][0];
    assert_eq!(checked[0].transfer, Outcome::Counterexample {
        direction: Direction::Latest, rank: 0, image, actual: 2, required: 0,
    });
    assert_eq!(checked[1].transfer, Outcome::Counterexample {
        direction: Direction::Earliest, rank: 0, image, actual: 0, required: 2,
    });
    assert_eq!(checked[2].transfer, checked[0].transfer);
    assert_eq!(checked[2].embedding.slot.id, 33);

    items[2].evidence.latest = Full(&[]);
    assert_eq!(verify(registry, &items), Err(slots::Failure::Replay(2, Failure::Incomplete)));
    items[1].evidence.earliest = x.evidence.earliest;
    assert_eq!(verify(registry, &items), Err(slots::Failure::Replay(
        1, Failure::Mismatch(Direction::Earliest),
    )));
    items[2].scopes[1].mask = masks[1];
    assert_eq!(verify(registry, &items), Err(slots::Failure::Mask { slot: 2, side: 1 }));
}

#[test]
fn no_partial_transfer_if_later_slot_fails() {
    let plan = Plan {
        left: Sequence {
            owner: "a",
            text: "red?",
        },
        right: Sequence {
            owner: "b",
            text: " red?",
        },
        relation: &[Cell::Allowed],
        closed: true,
    };
    let pin = plan.pin().unwrap();
    let scopes = [Scope {
        mask: &[0],
        counts: &[Count {
            word: "red",
            total: 1,
            selected: 1,
        }],
        closed: true,
    }; 2];
    let path = [image(0, 0)];
    let proof = Evidence {
        pin,
        earliest: Full(&path),
        latest: Full(&path),
    };
    let first = Submission {
        id: 1,
        plan_bytes: b"x",
        scope_bytes: b"y",
        plan,
        scopes,
        evidence: proof,
    };
    let second = Submission { id: 2, ..first };
    let s = Slot {
        id: 1,
        ppin: blake3::hash(b"x").into(),
        spin: blake3::hash(b"y").into(),
        root: pin,
        masks: [&[0], &[0]],
        budget: 2,
    };
    let slots = [s, Slot { id: 2, ..s }];
    let reg = Registry {
        slots: &slots,
        closed: true,
    };
    let got = verify(reg, &[first, second]).unwrap();
    assert_eq!(got[1].embedding.result.steps, 2);
    assert_eq!(got[1].transfer, Outcome::Universal);
    let bad = Submission {
        evidence: Evidence {
            latest: Full(&[]),
            ..proof
        },
        ..second
    };
    assert_eq!(
        verify(reg, &[first, bad]),
        Err(slots::Failure::Replay(1, Failure::Incomplete))
    );
    let wrong = Submission {
        scopes: [
            Scope {
                mask: &[],
                ..scopes[0]
            },
            scopes[1],
        ],
        ..second
    };
    assert_eq!(
        verify(reg, &[first, wrong]),
        Err(slots::Failure::Mask { slot: 1, side: 0 })
    );
    let insufficient = [Slot { budget: 1, ..s }];
    assert_eq!(
        verify(
            Registry {
                slots: &insufficient,
                closed: true
            },
            &[first]
        ),
        Err(slots::Failure::Replay(0, Failure::Budget))
    );
}

mod boundary {
    use verum_proof::{
        paid_embedding::{
            Cell, Direction, Evidence, Failure, Image, Plan, Sequence, Witness::Full,
        },
        paid_embedding_scope::{Count, Error, Scope},
        paid_embedding_slots::{self as slots, Registry, Slot, Submission},
        paid_embedding_transfer::{Outcome, verify},
        paid_suffix::Span,
    };
    #[test]
    fn final_duplicate_after_a_gap_has_its_own_address() {
        let text = format!("\t{}red{}red?\r\n", "red ".repeat(126), " ".repeat(3582));
        assert_eq!(text.len(), 4096);
        let mut relation = [Cell::Forbidden; 256];
        for i in [0, 128 + 126, 128 + 127] {
            relation[i] = Cell::Allowed;
        }
        let plan = Plan {
            left: Sequence {
                owner: "a",
                text: "red red?",
            },
            right: Sequence {
                owner: "b",
                text: &text,
            },
            closed: true,
            relation: &relation,
        };
        let pin = plan.pin().unwrap();
        let word = |start| Span {
            start,
            end: start + 3,
        };
        let shared = Image {
            left: word(0),
            right: word(1),
        };
        let lo = [
            shared,
            Image {
                left: word(4),
                right: word(505),
            },
        ];
        let hi = [
            shared,
            Image {
                left: word(4),
                right: word(4090),
            },
        ];
        let proof = Evidence {
            pin,
            earliest: Full(&lo),
            latest: Full(&hi),
        };
        let l = Scope {
            mask: &[0, 1],
            counts: &[Count {
                word: "red",
                total: 2,
                selected: 2,
            }],
            closed: true,
        };
        let r = Scope {
            mask: &[0, 126],
            counts: &[Count {
                word: "red",
                total: 128,
                selected: 2,
            }],
            closed: true,
        };
        let x = Submission {
            id: 42,
            plan_bytes: b"P",
            scope_bytes: b"S",
            plan,
            scopes: [l, r],
            evidence: proof,
        };
        let slot = Slot {
            id: 42,
            ppin: blake3::hash(b"P").into(),
            spin: blake3::hash(b"S").into(),
            root: pin,
            masks: [l.mask, r.mask],
            budget: 255,
        };
        let reg = Registry {
            closed: true,
            slots: &[slot],
        };
        let result = verify(reg, &[x]).unwrap();
        assert_eq!(result[0].embedding.result.steps, 255);
        assert_eq!(
            result[0].transfer,
            Outcome::Counterexample {
                direction: Direction::Latest,
                rank: 1,
                image: hi[1],
                actual: 127,
                required: 126
            }
        );
        let wrong = Submission {
            evidence: Evidence {
                latest: Full(&lo),
                ..proof
            },
            ..x
        };
        assert_eq!(
            verify(reg, &[wrong]),
            Err(slots::Failure::Replay(
                0,
                Failure::Mismatch(Direction::Latest)
            ))
        );
        let short = Submission {
            evidence: Evidence {
                latest: Full(&hi[..1]),
                ..proof
            },
            ..x
        };
        assert_eq!(
            verify(reg, &[short]),
            Err(slots::Failure::Replay(0, Failure::Incomplete))
        );
        let count = Scope {
            counts: &[Count {
                word: "red",
                total: 127,
                selected: 2,
            }],
            ..r
        };
        assert_eq!(
            verify(
                reg,
                &[Submission {
                    scopes: [l, count],
                    ..x
                }]
            ),
            Err(slots::Failure::Scope(
                0,
                Error::Multiplicity { side: 1, group: 0 }
            ))
        );
    }
}
