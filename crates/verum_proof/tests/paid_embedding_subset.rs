//! Prove a conjunction over complete maps, with both axes and masks intact.
use verum_proof::{
    paid_embedding::{
        self as path,
        Cell::{Allowed as A, Forbidden as F},
        Direction, Evidence, Failure, Image, Plan, Sequence,
        Witness::{Blocked, Full},
    },
    paid_embedding_anchor::Binding,
    paid_embedding_scope::{Count, Scope},
    paid_embedding_slots::{self as slots, Registration, Registry, Slot},
    paid_embedding_transfer::{
        Outcome, Policy, PositionError, Subset, SubsetError, SubsetOutcome, freeze,
    },
    paid_suffix::Span,
};

fn word(i: usize) -> Span {
    Span {
        start: 2 * i,
        end: 2 * i + 1,
    }
}
fn image(i: usize, j: usize) -> Image {
    Image {
        left: word(i),
        right: word(j),
    }
}
fn claim(i: usize, j: usize, a: usize, b: usize) -> Binding {
    Binding {
        positions: [i, j],
        mask_ranks: [a, b],
        image: image(i, j),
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
fn single(word: &'static str) -> Count<'static> {
    Count {
        word,
        total: 1,
        selected: usize::from(word != "q"),
    }
}

#[test]
fn a_sparse_subset_is_stable_between_two_independent_ambiguities() {
    // q is unselected. b and d are selected and stable, with another
    // selected word c between them. Both a and e have two choices.
    let l = ["q", "a", "b", "c", "d", "e"].map(single);
    let r = ["q", "x", "y", "b", "c", "d", "z", "w"].map(single);
    let cells: [_; 48] = std::array::from_fn(|k| {
        let (i, j) = (k / 8, k % 8);
        let allowed = match i {
            0 => j == 0,
            1 | 5 => matches!(j, 1 | 2 | 6 | 7),
            _ => j == i + 1,
        };
        if allowed { A } else { F }
    });
    let item = Registration {
        id: 17,
        plan_bytes: b"q a b c d e? / q x y b c d z w?",
        scope_bytes: b"12345/1234567",
        plan: Plan {
            left: Sequence {
                owner: "L",
                text: "q a b c d e?",
            },
            right: Sequence {
                owner: "R",
                text: "q x y b c d z w?",
            },
            relation: &cells,
            closed: true,
        },
        scopes: [
            Scope {
                mask: &[1, 2, 3, 4, 5],
                counts: &l,
                closed: true,
            },
            Scope {
                mask: &[1, 2, 3, 4, 5, 6, 7],
                counts: &r,
                closed: true,
            },
        ],
    };
    let s = slot(item, 15);
    let roster = [s];
    let admit = || {
        freeze(
            Registry {
                slots: &roster,
                closed: true,
            },
            &[item],
            Policy::Relation,
        )
        .unwrap()
    };
    let fixed = [claim(2, 3, 1, 2), claim(4, 5, 3, 4)];
    let prior = Subset {
        slot: s,
        policy: Policy::Relation,
        bindings: &fixed,
        closed: true,
    };
    let approved = [prior];
    let ready = admit().bind_subsets(&approved).unwrap();
    let lo: [_; 6] = std::array::from_fn(|i| image(i, [0, 1, 3, 4, 5, 6][i]));
    let hi: [_; 6] = std::array::from_fn(|i| image(i, [0, 2, 3, 4, 5, 7][i]));
    let proof = Evidence {
        pin: s.root,
        earliest: Full(&lo),
        latest: Full(&hi),
    };
    let rows = ready.replay(&[(17, proof)]).unwrap();
    assert_eq!(rows[0].subset, prior);
    assert_eq!(rows[0].checked.embedding.result.steps, 15);
    assert!(matches!(
        rows[0].checked.embedding.result.outcome,
        path::Outcome::Ambiguous { .. }
    ));
    assert_eq!(rows[0].checked.transfer, Outcome::DifferentSizes);
    assert_eq!(rows[0].outcome, SubsetOutcome::Universal);

    let changed = [fixed[0], claim(4, 6, 3, 5)];
    let other = [Subset {
        bindings: &changed,
        ..prior
    }];
    let rows = admit()
        .bind_subsets(&other)
        .unwrap()
        .replay(&[(17, proof)])
        .unwrap();
    assert_eq!(
        rows[0].outcome,
        SubsetOutcome::Counterexample {
            pair: 1,
            direction: Direction::Earliest,
            image: lo[4]
        }
    );
    let mut interior = hi;
    interior[1] = lo[1]; // A real full map, correct on both claims, yet not latest.
    let wrong = Evidence {
        latest: Full(&interior),
        ..proof
    };
    assert_eq!(
        admit()
            .bind_subsets(&approved)
            .unwrap()
            .replay(&[(17, wrong)]),
        Err(slots::Failure::Replay(
            0,
            Failure::Mismatch(Direction::Latest)
        ))
    );
    assert!(matches!(
        admit().bind_subsets(&[Subset {
            closed: false,
            ..prior
        }]),
        Err(SubsetError::Open(0))
    ));
    assert!(matches!(
        admit().bind_subsets(&[Subset {
            bindings: &[],
            ..prior
        }]),
        Err(SubsetError::Empty(0))
    ));
    assert!(matches!(
        admit().bind_subsets(&[Subset {
            bindings: &[fixed[1], fixed[0]],
            ..prior
        }]),
        Err(SubsetError::Order {
            slot: 0,
            pair: 1,
            side: 0
        })
    ));
    assert!(matches!(
        admit().bind_subsets(&[Subset {
            bindings: &[fixed[0], claim(4, 3, 3, 2)],
            ..prior
        }]),
        Err(SubsetError::Order {
            slot: 0,
            pair: 1,
            side: 1
        })
    ));
    let shifted = Binding {
        image: image(4, 4),
        ..fixed[1]
    };
    assert!(matches!(
        admit().bind_subsets(&[Subset {
            bindings: &[fixed[0], shifted],
            ..prior
        }]),
        Err(SubsetError::Address {
            pair: 1,
            error: PositionError::Span { slot: 0, side: 1 }
        })
    ));
}

#[test]
fn individually_realizable_pairs_cannot_be_spliced_through_a_forbidden_middle_cell() {
    // Both required images are allowed, strictly increasing and leave a
    // physical gap. Realizing both forces row 1 into forbidden column 2.
    let cells = [A, A, F, F, F, F, A, F, A, F, F, F, F, A, A];
    let mut full = 0;
    let mut marginal = [0usize; 2];
    let mut joint = 0;
    for x in 0..5 {
        for y in (x + 1)..5 {
            for z in (y + 1)..5 {
                if [cells[x], cells[5 + y], cells[10 + z]] == [A; 3] {
                    full += 1;
                    marginal[0] += usize::from(x == 1);
                    marginal[1] += usize::from(z == 3);
                    joint += usize::from(x == 1 && z == 3);
                }
            }
        }
    }
    assert_eq!((full, marginal, joint), (4, [1, 1], 0));
    let left = [Count {
        word: "x",
        total: 3,
        selected: 2,
    }];
    let right = [Count {
        word: "x",
        total: 5,
        selected: 4,
    }];
    let item = Registration {
        id: 4,
        plan_bytes: b"11000/01010/00011",
        scope_bytes: b"02/0134",
        plan: Plan {
            left: Sequence {
                owner: "L",
                text: "x x x?",
            },
            right: Sequence {
                owner: "R",
                text: "x x x x x?",
            },
            relation: &cells,
            closed: true,
        },
        scopes: [
            Scope {
                mask: &[0, 2],
                counts: &left,
                closed: true,
            },
            Scope {
                mask: &[0, 1, 3, 4],
                counts: &right,
                closed: true,
            },
        ],
    };
    let pairs = [claim(0, 1, 0, 1), claim(2, 3, 1, 2)];
    let run = |input: Registration<'_>, budget, earliest, latest| {
        let s = slot(input, budget);
        let roster = [s];
        let prior = [Subset {
            slot: s,
            policy: Policy::External,
            closed: true,
            bindings: &pairs,
        }];
        let admitted = freeze(
            Registry {
                closed: true,
                slots: &roster,
            },
            &[input],
            Policy::External,
        )
        .unwrap();
        admitted
            .bind_subsets(&prior)
            .unwrap()
            .replay(&[(
                4,
                Evidence {
                    pin: s.root,
                    earliest,
                    latest,
                },
            )])
            .map(|rows| rows[0].outcome)
    };
    let lo = [image(0, 0), image(1, 1), image(2, 3)];
    let hi = [image(0, 1), image(1, 3), image(2, 4)];
    assert_eq!(
        run(item, 8, Full(&lo), Full(&hi)),
        Ok(SubsetOutcome::Counterexample {
            pair: 0,
            direction: Direction::Earliest,
            image: lo[0]
        })
    );
    assert_eq!(
        run(item, 7, Full(&lo), Full(&hi)),
        Err(slots::Failure::Replay(0, Failure::Budget))
    );
    let blocked = Registration {
        plan_bytes: b"11000/00000/00011",
        plan: Plan {
            relation: &[A, A, F, F, F, F, F, F, F, F, F, F, F, A, A],
            ..item.plan
        },
        ..item
    };
    assert_eq!(
        run(
            blocked,
            10,
            Blocked {
                path: &lo[..1],
                at: word(1)
            },
            Blocked {
                path: &hi[2..],
                at: word(1)
            }
        ),
        Ok(SubsetOutcome::NoEmbedding)
    );
}

use verum_proof::paid_embedding_transfer::JointOutcome;

fn joint(
    cells: &[path::Cell; 15],
    goals: &[Binding],
    earliest: path::Witness<'_>,
    latest: path::Witness<'_>,
    budget: usize,
) -> Result<(JointOutcome, usize), slots::Failure> {
    let l = [Count {
        word: "x",
        total: 3,
        selected: 2,
    }];
    let r = [Count {
        word: "x",
        total: 5,
        selected: 4,
    }];
    let bytes = (*cells).map(|v| u8::from(v == A));
    let item = Registration {
        id: 34,
        plan_bytes: &bytes,
        scope_bytes: b"02/0134",
        plan: Plan {
            left: Sequence {
                owner: "L",
                text: "x x x?",
            },
            right: Sequence {
                owner: "R",
                text: "x x x x x?",
            },
            relation: cells,
            closed: true,
        },
        scopes: [
            Scope {
                mask: &[0, 2],
                counts: &l,
                closed: true,
            },
            Scope {
                mask: &[0, 1, 3, 4],
                counts: &r,
                closed: true,
            },
        ],
    };
    let s = slot(item, budget);
    let roster = [s];
    let entries = [Subset {
        slot: s,
        policy: Policy::External,
        closed: true,
        bindings: goals,
    }];
    let ready = freeze(
        Registry {
            slots: &roster,
            closed: true,
        },
        &[item],
        Policy::External,
    )
    .unwrap()
    .bind_subsets(&entries)
    .unwrap();
    let rows = ready.replay_joint(&[(
        s.id,
        Evidence {
            pin: s.root,
            earliest,
            latest,
        },
    )])?;
    let result = rows.into_iter().next().unwrap();
    assert!(result.steps <= budget);
    assert_eq!(result.selected.subset, entries[0]);
    Ok((result.outcome, result.steps))
}

#[test]
fn a_single_middle_cell_controls_joint_existence_with_identical_extrema() {
    use JointOutcome::*;
    let mut cells = [A, A, F, F, F, F, A, F, A, F, F, F, F, A, A];
    let pairs = [claim(0, 1, 0, 1), claim(2, 3, 1, 2)];
    let lo = [image(0, 0), image(1, 1), image(2, 3)];
    let hi = [image(0, 1), image(1, 3), image(2, 4)];
    let at_cap = |cells: &[path::Cell; 15], cap| joint(cells, &pairs, Full(&lo), Full(&hi), cap);
    let exhausted = Err(slots::Failure::Replay(0, Failure::Budget));
    // Both requests occur on some path. Together they force row 1 to
    // column 2, which the matrix forbids. Neither extremum visits it.
    assert_eq!(at_cap(&cells, 12), exhausted);
    let (Incompatible { prefix, at }, 13) = at_cap(&cells, 13).unwrap() else {
        panic!("missing obstruction")
    };
    assert_eq!(&*prefix, &[image(0, 1), image(1, 3)]);
    assert_eq!(at, word(2));
    cells[7] = A;
    assert_eq!(at_cap(&cells, 11), exhausted);
    let (SomeOnly { witness }, 12) = at_cap(&cells, 12).unwrap() else {
        panic!("missing interior path")
    };
    assert_eq!(&*witness, &[image(0, 1), image(1, 2), image(2, 3)]);
    // The third scan is unnecessary if one bound already satisfies both.
    let exact = [claim(0, 0, 0, 0), pairs[1]];
    let (SomeOnly { witness }, 8) = joint(&cells, &exact, Full(&lo), Full(&hi), 8).unwrap() else {
        panic!()
    };
    assert_eq!(&*witness, &lo);
    // Failure to replay even one bound cannot be bypassed by a solution.
    assert_eq!(
        joint(&cells, &pairs, Full(&lo), Full(&witness), 13),
        Err(slots::Failure::Replay(
            0,
            Failure::Mismatch(Direction::Latest)
        ))
    );
    cells[5..10].fill(F);
    assert_eq!(
        joint(
            &cells,
            &pairs,
            Blocked {
                path: &lo[..1],
                at: word(1)
            },
            Blocked {
                path: &hi[2..],
                at: word(1)
            },
            10
        ),
        Ok((NoEmbedding, 10))
    );
}

#[test]
fn joint_matches_an_independent_census_of_increasing_maps() {
    use JointOutcome::*;
    let mut counts = [0usize; 3];
    // Every subset of the seven potentially reachable cells on three
    // rows and five columns with the first and last row so restricted.
    for bits in 0u8..128 {
        let mut cells = [F; 15];
        for (bit, cell) in [0, 1, 6, 7, 8, 13, 14].into_iter().enumerate() {
            if bits & (1 << bit) != 0 {
                cells[cell] = A
            }
        }
        let mut maps = [[0usize; 3]; 10];
        let mut n = 0;
        for x in 0..5 {
            for y in (x + 1)..5 {
                for z in (y + 1)..5 {
                    if [cells[x], cells[5 + y], cells[10 + z]] == [A; 3] {
                        maps[n] = [x, y, z];
                        n += 1;
                    }
                }
            }
        }
        if n == 0 {
            continue;
        }
        let maps = &maps[..n];
        let lo: [_; 3] =
            std::array::from_fn(|i| image(i, maps.iter().map(|m| m[i]).min().unwrap()));
        let hi: [_; 3] =
            std::array::from_fn(|i| image(i, maps.iter().map(|m| m[i]).max().unwrap()));
        for i in 0..=1 {
            for j in 3..=4 {
                let pairs = [claim(0, i, 0, i), claim(2, j, 1, j - 1)];
                let good = maps.iter().filter(|m| m[0] == i && m[2] == j).count();
                let (decision, _) = joint(&cells, &pairs, Full(&lo), Full(&hi), 15).unwrap();
                match decision {
                    All => {
                        assert_eq!(good, n);
                        counts[0] += 1;
                    }
                    SomeOnly { witness } => {
                        assert!(0 < good && good < n);
                        assert!(maps.iter().any(|m| m[0] == i
                            && m[2] == j
                            && &*witness == [image(0, i), image(1, m[1]), image(2, j)].as_slice()));
                        counts[1] += 1;
                    }
                    Incompatible { .. } => {
                        assert_eq!(good, 0);
                        counts[2] += 1;
                    }
                    NoEmbedding => panic!("the unrestricted problem has a full path"),
                }
            }
        }
    }
    assert_eq!(counts, [29, 63, 132]);
}
