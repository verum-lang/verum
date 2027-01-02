//! A selected position may be invariant even when the complete embedding
//! is not. The two sets of coordinates are supplied independently.
use verum_proof::{
    paid_embedding::{
        self as path,
        Cell::{Allowed as A, Forbidden as F},
        Direction, Evidence, Failure, Image, Plan, Sequence,
        Witness::{Blocked, Full, Missing},
    },
    paid_embedding_anchor::Binding,
    paid_embedding_scope::{Count, Scope},
    paid_embedding_slots::{self as slots, Registration, Registry, Slot},
    paid_embedding_transfer::{Outcome, Policy, Position, PositionError, PositionOutcome, freeze},
    paid_suffix::Span,
};

fn image(i: usize, j: usize) -> Image {
    let word = |start| Span {
        start,
        end: start + 3,
    };
    Image {
        left: word(i),
        right: word(j),
    }
}

fn slot(item: Registration<'_>, budget: usize) -> Slot<'_> {
    Slot {
        id: item.id,
        ppin: blake3::hash(item.plan_bytes).into(),
        spin: blake3::hash(item.scope_bytes).into(),
        root: item.plan.pin().unwrap(),
        masks: item.scopes.map(|s| s.mask),
        budget,
    }
}

#[test]
fn agreement_at_one_position_does_not_certify_the_whole_ambiguous_path() {
    // "red" can only be retained. "box" may map to either fresh singleton.
    let once = |word: &'static str| Count {
        word,
        total: 1,
        selected: 1,
    };
    let l = [once("red"), once("box")];
    let r = [once("red"), once("lid"), once("cup")];
    let first = Registration {
        id: 52,
        plan_bytes: b"red box? / red lid cup? / 100011",
        scope_bytes: b"01 / 012",
        plan: Plan {
            left: Sequence {
                owner: "L",
                text: "red box?",
            },
            right: Sequence {
                owner: "R",
                text: "red lid cup?",
            },
            relation: &[A, F, F, F, A, A],
            closed: true,
        },
        scopes: [
            Scope {
                mask: &[0, 1],
                counts: &l,
                closed: true,
            },
            Scope {
                mask: &[0, 1, 2],
                counts: &r,
                closed: true,
            },
        ],
    };
    let second = Registration { id: 7, ..first };
    let slots = [slot(first, 5), slot(second, 5)];
    let registry = Registry {
        slots: &slots,
        closed: true,
    };
    let admit = || freeze(registry, &[first, second], Policy::Relation).unwrap();
    let pairs = [0, 1].map(|i| Position {
        slot: slots[i],
        policy: Policy::Relation,
        binding: Binding {
            positions: [i, i],
            mask_ranks: [i, i],
            image: image(4 * i, 4 * i),
        },
    });
    let frozen = admit().bind(&pairs).unwrap();
    let lo = [image(0, 0), image(4, 4)];
    let hi = [image(0, 0), image(4, 8)];
    let proof = Evidence {
        pin: slots[0].root,
        earliest: Full(&lo),
        latest: Full(&hi),
    };
    let packets = [(52, proof), (7, proof)];
    let checked = frozen.replay(&packets).unwrap();
    for row in &checked {
        assert_eq!(row.checked.transfer, Outcome::DifferentSizes);
        assert_eq!(row.checked.embedding.result.steps, 5);
        assert!(matches!(
            row.checked.embedding.result.outcome,
            path::Outcome::Ambiguous { .. }
        ));
    }
    assert_eq!(checked[0].outcome, PositionOutcome::Universal);
    assert_eq!(
        checked[1].outcome,
        PositionOutcome::Counterexample {
            direction: Direction::Latest,
            image: hi[1]
        }
    );
    assert!(matches!(
        admit().bind(&pairs[..1]),
        Err(PositionError::Incomplete)
    ));
    assert!(matches!(
        admit().bind(&[pairs[1], pairs[0]]),
        Err(PositionError::Approval(0))
    ));
    // Independent application-side identity check. It applies to the rows
    // returned by this replay, never as a replacement for replay.
    use verum_proof::paid_embedding_transfer::CheckedPosition;
    let same_request = |prior: Registry<'_>, rows: &[CheckedPosition<'_>]| {
        prior.closed
            && !prior.slots.is_empty()
            && prior.slots.len() == pairs.len()
            && rows.len() == pairs.len()
            && rows
                .iter()
                .zip(prior.slots)
                .zip(pairs)
                .all(|((row, slot), fixed)| {
                    *slot == fixed.slot
                        && row.checked.embedding.slot == fixed.slot
                        && row.policy == fixed.policy
                        && row.binding == fixed.binding
                })
    };
    let open = Registry {
        closed: false,
        ..registry
    };
    assert!(same_request(registry, &checked));
    assert!(!same_request(open, &checked));
    assert!(!same_request(registry, &checked[..1]));
    use verum_proof::paid_embedding_transfer::AdmissionError;
    assert!(matches!(
        freeze(open, &[first, second], Policy::Relation),
        Err(AdmissionError::Binding(slots::Failure::Incomplete))
    ));
    assert!(matches!(
        freeze(registry, &[first, first], Policy::Relation),
        Err(AdmissionError::Binding(slots::Failure::Duplicate(1)))
    ));
    assert!(matches!(
        admit().bind(&[pairs[0], pairs[0]]),
        Err(PositionError::Approval(1))
    ));
    for (order, at) in [([1, 0], 0), ([0, 0], 1)] {
        assert_eq!(
            admit()
                .bind(&pairs)
                .unwrap()
                .replay(&order.map(|i| packets[i])),
            Err(slots::Failure::Order(at))
        );
    }
    // A new, internally consistent request can swap the bindings, retaining
    // every slot ID, file, matrix, mask and proof. It must never be credited
    // to the earlier request. Compare positions as well as slot identity.
    let mut other = pairs;
    other[0].binding = pairs[1].binding;
    other[1].binding = pairs[0].binding;
    let changed = admit().bind(&other).unwrap().replay(&packets).unwrap();
    assert_eq!(changed[0].outcome, checked[1].outcome);
    assert_eq!(changed[1].outcome, PositionOutcome::Universal);
    assert!(!same_request(registry, &changed));
    let mut stale = pairs;
    stale[1].slot.budget += 1;
    assert!(matches!(
        admit().bind(&stale),
        Err(PositionError::Approval(1))
    ));
    assert!(matches!(
        freeze(registry, &[first, second], Policy::External)
            .unwrap()
            .bind(&pairs),
        Err(PositionError::Approval(0))
    ));
    // A later error cannot release the universal first row.
    for (last, why) in [
        (Missing, Failure::Incomplete),
        (Full(&lo), Failure::Mismatch(Direction::Latest)),
    ] {
        let bad = (
            7,
            Evidence {
                latest: last,
                ..proof
            },
        );
        assert_eq!(
            admit().bind(&pairs).unwrap().replay(&[packets[0], bad]),
            Err(slots::Failure::Replay(1, why))
        );
    }
}

#[test]
fn insertion_before_repeated_spelling_preserves_both_addresses() {
    let twice = Count {
        word: "red",
        total: 2,
        selected: 2,
    };
    let left = [twice];
    let right = [
        Count {
            word: "new",
            total: 1,
            selected: 1,
        },
        twice,
    ];
    let item = Registration {
        id: 9,
        plan_bytes: b"red red? / new red red? / 011011",
        scope_bytes: b"01 / 012",
        plan: Plan {
            left: Sequence {
                owner: "L",
                text: "red red?",
            },
            right: Sequence {
                owner: "R",
                text: "new red red?",
            },
            relation: &[F, A, A, F, A, A],
            closed: true,
        },
        scopes: [
            Scope {
                mask: &[0, 1],
                counts: &left,
                closed: true,
            },
            Scope {
                mask: &[0, 1, 2],
                counts: &right,
                closed: true,
            },
        ],
    };
    let slot = slot(item, 5);
    let roster = [slot];
    let admit = || {
        freeze(
            Registry {
                closed: true,
                slots: &roster,
            },
            &[item],
            Policy::Relation,
        )
        .unwrap()
    };
    let mut pairs = [Position {
        policy: Policy::Relation,
        slot,
        binding: Binding {
            positions: [1, 2],
            mask_ranks: [1, 2],
            image: image(4, 8),
        },
    }];
    let path = [image(0, 4), image(4, 8)];
    let proof = Evidence {
        pin: slot.root,
        earliest: Full(&path),
        latest: Full(&path),
    };
    let replay = |pairs: &[Position<'_>]| {
        admit().bind(pairs).unwrap().replay(&[(9, proof)]).unwrap()[0].outcome
    };
    assert_eq!(replay(&pairs), PositionOutcome::Universal);
    pairs[0].binding.image.right = path[0].right;
    assert!(matches!(
        admit().bind(&pairs),
        Err(PositionError::Span { slot: 0, side: 1 })
    ));
    pairs[0].binding.positions[1] = 1;
    assert!(matches!(
        admit().bind(&pairs),
        Err(PositionError::Mask { slot: 0, side: 1 })
    ));
    pairs[0].binding.mask_ranks[1] = 1;
    assert_eq!(
        replay(&pairs),
        PositionOutcome::Counterexample {
            direction: Direction::Earliest,
            image: path[1]
        }
    );
    pairs[0].binding.image.left = path[0].left;
    assert!(matches!(
        admit().bind(&pairs),
        Err(PositionError::Span { slot: 0, side: 0 })
    ));
}

#[test]
fn impossible_is_not_vacuous_agreement_or_exhaustion() {
    let scope = Scope {
        mask: &[0],
        counts: &[Count {
            word: "red",
            total: 1,
            selected: 1,
        }],
        closed: true,
    };
    let item = Registration {
        id: 3,
        plan_bytes: b"red / red / 0",
        scope_bytes: b"0 / 0",
        plan: Plan {
            left: Sequence {
                owner: "L",
                text: "red",
            },
            right: Sequence {
                owner: "R",
                text: "red",
            },
            relation: &[F],
            closed: true,
        },
        scopes: [scope, scope],
    };
    let run = |budget| {
        let s = slot(item, budget);
        let slots = [s];
        let admitted = freeze(
            Registry {
                slots: &slots,
                closed: true,
            },
            &[item],
            Policy::External,
        )
        .unwrap();
        let pairs = [Position {
            slot: s,
            policy: Policy::External,
            binding: Binding {
                positions: [0, 0],
                mask_ranks: [0, 0],
                image: image(0, 0),
            },
        }];
        let stop = Blocked {
            path: &[],
            at: image(0, 0).left,
        };
        let proof = Evidence {
            pin: s.root,
            earliest: stop,
            latest: stop,
        };
        admitted
            .bind(&pairs)
            .unwrap()
            .replay(&[(3, proof)])
            .map(|rows| rows[0].outcome)
    };
    assert_eq!(run(2), Ok(PositionOutcome::NoEmbedding));
    assert_eq!(run(1), Err(slots::Failure::Replay(0, Failure::Budget)));
}
