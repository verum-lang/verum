//! Independent enumeration of all subwords of four destination occurrences.
//! No call to an embedding or subset checker is used to construct the oracle.
use std::cmp::Reverse;
use verum_proof::{
    paid_embedding::{Cell, Evidence, Failure, Image, Plan, Sequence, Witness},
    paid_embedding_anchor::Binding,
    paid_embedding_scope::{Count, Scope},
    paid_embedding_slots::{self as slots, Registration, Registry, Slot},
    paid_embedding_transfer::{JointOutcome, Policy, Subset, freeze},
    paid_suffix::Span,
};

fn word(k: usize) -> Span {
    Span {
        start: 2 * k,
        end: 2 * k + 1,
    }
}
fn image(i: usize, j: usize) -> Image {
    Image {
        left: word(i),
        right: word(j),
    }
}
fn pair(h: usize, x: usize, z: usize) -> [Binding; 2] {
    [0, 1].map(|rank| {
        let i = rank * (h - 1);
        let j = [x, z][rank];
        Binding {
            positions: [i, j],
            mask_ranks: [rank, j],
            image: image(i, j),
        }
    })
}

// A full map or an image of an initial or terminal interval. Unused
// columns are zero. Compare by interval length, then lexicographically.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Candidate {
    len: usize,
    cols: [usize; 3],
}

impl Candidate {
    fn images(self, start: usize) -> Box<[Image]> {
        self.cols[..self.len]
            .iter()
            .enumerate()
            .map(|(k, &j)| image(start + k, j))
            .collect()
    }
}

fn enumerate(item: Registration<'_>, h: usize, suffix: bool) -> Box<[Candidate]> {
    (0u8..16)
        .filter_map(|bits| {
            let len = bits.count_ones() as usize;
            if len > h {
                return None;
            }
            let first = if suffix { h - len } else { 0 };
            let mut cols = [0; 3];
            for (k, j) in (0usize..4).filter(|&j| bits & (1u8 << j) != 0).enumerate() {
                if item.plan.relation[4 * (first + k) + j] != Cell::Allowed {
                    return None;
                }
                cols[k] = j;
            }
            Some(Candidate { len, cols })
        })
        .collect()
}

struct Paths {
    h: usize,
    prefixes: Box<[Candidate]>,
    lo: Candidate,
    hi: Candidate,
    first: Box<[Image]>,
    last: Box<[Image]>,
}

impl Paths {
    fn new(item: Registration<'_>, h: usize) -> Self {
        let prefixes = enumerate(item, h, false);
        let suffixes = enumerate(item, h, true);
        let lo = *prefixes
            .iter()
            .min_by_key(|p| (Reverse(p.len), p.cols))
            .unwrap();
        let hi = *suffixes.iter().max_by_key(|p| (p.len, p.cols)).unwrap();
        assert_eq!(lo.len == h, hi.len == h);
        Self {
            h,
            prefixes,
            lo,
            hi,
            first: lo.images(0),
            last: hi.images(h - hi.len),
        }
    }

    fn evidence(&self, pin: [u8; 32]) -> Evidence<'_> {
        if self.lo.len == self.h {
            Evidence {
                pin,
                earliest: Witness::Full(&self.first),
                latest: Witness::Full(&self.last),
            }
        } else {
            Evidence {
                pin,
                earliest: Witness::Blocked {
                    path: &self.first,
                    at: word(self.lo.len),
                },
                latest: Witness::Blocked {
                    path: &self.last,
                    at: word(self.h - 1 - self.hi.len),
                },
            }
        }
    }

    // Each monotone scan consumes exactly the visited interval of columns.
    // A blocked scan visits all four. Infer the lengths from enumerated
    // maps alone, without using any reported step count or greedy scan.
    fn oracle(&self, x: usize, z: usize) -> (JointOutcome, usize, usize) {
        let h = self.h;
        if self.lo.len < h {
            return (JointOutcome::NoEmbedding, 8, 8);
        }
        let cost = self.lo.cols[h - 1] + 1 + 4 - self.hi.cols[0];
        let compatible =
            |p: &Candidate| (p.len == 0 || p.cols[0] == x) && (p.len < h || p.cols[h - 1] == z);
        if self.prefixes.iter().filter(|p| p.len == h).all(compatible) {
            return (JointOutcome::All, cost, cost);
        }
        // A whole endpoint is reusable, never two individually good pieces.
        for endpoint in [self.lo, self.hi] {
            if compatible(&endpoint) {
                return (
                    JointOutcome::SomeOnly {
                        witness: endpoint.images(0),
                    },
                    cost,
                    cost,
                );
            }
        }
        let best = self
            .prefixes
            .iter()
            .copied()
            .filter(compatible)
            .min_by_key(|p| (Reverse(p.len), p.cols))
            .unwrap();
        if best.len == h {
            (
                JointOutcome::SomeOnly {
                    witness: best.images(0),
                },
                cost + z + 1,
                cost,
            )
        } else {
            (
                JointOutcome::Incompatible {
                    prefix: best.images(0),
                    at: word(best.len),
                },
                cost + 4,
                cost,
            )
        }
    }
}

const X2: Scope<'static> = Scope {
    mask: &[0, 1],
    counts: &[Count {
        word: "x",
        total: 2,
        selected: 2,
    }],
    closed: true,
};
const X3: Scope<'static> = Scope {
    mask: &[0, 2],
    counts: &[Count {
        word: "x",
        total: 3,
        selected: 2,
    }],
    closed: true,
};
const X4: Scope<'static> = Scope {
    mask: &[0, 1, 2, 3],
    counts: &[Count {
        word: "x",
        total: 4,
        selected: 4,
    }],
    closed: true,
};

fn matrix(bits: u16) -> [Cell; 12] {
    std::array::from_fn(|i| {
        if bits & (1u16 << i) != 0 {
            Cell::Allowed
        } else {
            Cell::Forbidden
        }
    })
}

fn register<'a>(h: usize, cells: &'a [Cell; 12], bytes: &'a [u8]) -> Registration<'a> {
    let (text, left, scope_bytes) = match h {
        2 => ("x x?", X2, b"01/0123"),
        3 => ("x x x?", X3, b"02/0123"),
        _ => panic!(),
    };
    Registration {
        id: 71,
        plan_bytes: bytes,
        scope_bytes,
        plan: Plan {
            left: Sequence { owner: "L", text },
            right: Sequence {
                owner: "R",
                text: "x x x x?",
            },
            relation: &cells[..h * 4],
            closed: true,
        },
        scopes: [left, X4],
    }
}

fn slot(item: Registration<'_>) -> Slot<'_> {
    Slot {
        id: item.id,
        root: item.plan.pin().unwrap(),
        ppin: blake3::hash(item.plan_bytes).into(),
        spin: blake3::hash(item.scope_bytes).into(),
        masks: item.scopes.map(|s| s.mask),
        budget: 0,
    }
}

fn one(
    item: Registration<'_>,
    s: Slot<'_>,
    bindings: &[Binding],
    proof: Evidence<'_>,
    cap: usize,
) -> Result<(JointOutcome, usize, usize), slots::Failure> {
    let roster = [Slot { budget: cap, ..s }];
    let goals = [Subset {
        slot: roster[0],
        policy: Policy::External,
        closed: true,
        bindings,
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
    .bind_subsets(&goals)
    .unwrap();
    let rows = ready.replay_joint(&[(s.id, proof)])?;
    assert_eq!(rows.len(), 1);
    let result = rows.into_iter().next().unwrap();
    assert_eq!(result.selected.subset, goals[0]);
    Ok((
        result.outcome,
        result.steps,
        result.selected.checked.embedding.result.steps,
    ))
}

#[test]
fn all_small_tables_all_targets_and_every_insufficient_cap() {
    for (h, census, failing_caps) in [
        (2, [68, 316, 672, 480], 13032),
        (3, [832, 960, 5888, 16896], 214272),
    ] {
        let mut count = [0usize; 4];
        let mut failures = 0usize;
        for bits in 0u16..(1u16 << (4 * h)) {
            let cells = matrix(bits);
            let [lo, hi] = bits.to_le_bytes();
            let bytes = [h as u8, lo, hi];
            let item = register(h, &cells, &bytes);
            let s = slot(item);
            let paths = Paths::new(item, h);
            let proof = paths.evidence(s.root);
            for x in 0..4 {
                for z in x + 1..4 {
                    let bindings = pair(h, x, z);
                    let expected = paths.oracle(x, z);
                    let needed = expected.1;
                    count[match &expected.0 {
                        JointOutcome::All => 0,
                        JointOutcome::SomeOnly { .. } => 1,
                        JointOutcome::Incompatible { .. } => 2,
                        JointOutcome::NoEmbedding => 3,
                    }] += 1;
                    assert_eq!(
                        one(item, s, &bindings, proof, needed),
                        Ok(expected),
                        "h={h} bits={bits} pair=({x},{z}) cap={needed}"
                    );
                    for cap in 0..needed {
                        assert_eq!(
                            one(item, s, &bindings, proof, cap),
                            Err(slots::Failure::Replay(0, Failure::Budget)),
                            "h={h} bits={bits} pair=({x},{z}) cap={cap}"
                        );
                        failures += 1;
                    }
                }
            }
        }
        assert_eq!(count, census);
        assert_eq!(failures, failing_caps);
    }
}

#[test]
fn same_extrema_do_not_authorize_a_different_matrix() {
    // The sole changed cell is row 0, column 1. Neither endpoint probes it.
    let a = matrix(0b1110_0101);
    let b = matrix(0b1110_0111);
    let old = register(2, &a, b"1010/0111");
    let new = register(2, &b, b"1110/0111");
    let (s, t) = (slot(old), slot(new));
    let (p, q) = (Paths::new(old, 2), Paths::new(new, 2));
    assert_ne!(s.root, t.root);
    assert_eq!(p.first, q.first);
    assert_eq!(p.last, q.last);
    let goal = pair(2, 1, 2);
    assert_eq!(
        one(new, t, &goal, p.evidence(s.root), 12),
        Err(slots::Failure::Replay(0, Failure::Approval))
    );
    assert_eq!(
        one(old, s, &goal, q.evidence(t.root), 12),
        Err(slots::Failure::Replay(0, Failure::Approval))
    );
    assert_eq!(
        one(old, s, &goal, p.evidence(s.root), 8),
        Ok((
            JointOutcome::Incompatible {
                prefix: Box::new([]),
                at: word(0)
            },
            8,
            4
        ))
    );
    assert_eq!(
        one(new, t, &goal, q.evidence(t.root), 7),
        Ok((
            JointOutcome::SomeOnly {
                witness: Box::new([image(0, 1), image(1, 2)])
            },
            7,
            4
        ))
    );
}

#[test]
fn the_last_slot_cannot_reset_its_budget_between_pairs_or_borrow_unused_credit() {
    // Each individual requirement is already realized at one bound.
    // Requiring them together forces the interior path 03 after bounds 01 and 23.
    let cells = matrix(0b1110_0111);
    let item = register(2, &cells, b"1110/0111");
    let s = slot(item);
    let paths = Paths::new(item, 2);
    let proof = paths.evidence(s.root);
    let both = pair(2, 0, 3);
    for b in &both {
        let (JointOutcome::SomeOnly { .. }, 4, 4) =
            one(item, s, std::slice::from_ref(b), proof, 4).unwrap()
        else {
            panic!("one bound suffices")
        };
    }
    let prior = pair(2, 0, 1);
    let run = |budget| {
        let items = [item, Registration { id: 9, ..item }];
        let roster = [Slot { budget, ..s }, Slot { id: 9, budget, ..s }];
        let goals = [0usize, 1].map(|k| Subset {
            slot: roster[k],
            policy: Policy::External,
            closed: true,
            bindings: [&prior[..], &both[..]][k],
        });
        let frozen = freeze(
            Registry {
                slots: &roster,
                closed: true,
            },
            &items,
            Policy::External,
        )
        .unwrap()
        .bind_subsets(&goals)
        .unwrap();
        frozen.replay_joint(&[(71, proof), (9, proof)]).map(|rows| {
            assert_eq!(rows.len(), 2);
            assert_eq!(rows[0].selected.subset, goals[0]);
            assert_eq!(rows[1].selected.subset, goals[1]);
            (rows[0].steps, rows[1].steps)
        })
    };
    for cap in 4..8 {
        assert_eq!(run(cap), Err(slots::Failure::Replay(1, Failure::Budget)));
    }
    assert_eq!(run(8), Ok((4, 8)));
}

#[test]
fn interleaved_equal_bounds_keep_their_own_claims_caps_and_first_errors() {
    use verum_proof::paid_embedding::Direction::{Earliest, Latest};
    use verum_proof::paid_embedding_transfer::SubsetOutcome;

    // The common bounds are 01 and 23. Only one matrix allows 12. The
    // last request asks for 03, requiring all four additional probes.
    let tables = [matrix(0b1110_0101), matrix(0b1110_0111)];
    let files: [[u8; 2]; 128] = std::array::from_fn(|i| [i as u8, 0]);
    let items: [Registration<'_>; 128] = std::array::from_fn(|i| Registration {
        id: i as u64 + 51,
        scope_bytes: &files[i][..1],
        ..register(2, &tables[i % 2], &files[i])
    });
    let paths = [Paths::new(items[0], 2), Paths::new(items[1], 2)];
    let targets = [(0, 1), (2, 3), (1, 2), (0, 3)];
    let pairs = targets.map(|(x, z)| pair(2, x, z));
    let run = |cap, replacement| {
        let roster: Box<[_]> = items
            .iter()
            .enumerate()
            .map(|(i, &item)| Slot {
                budget: if i == 127 { cap } else { 8 },
                ..slot(item)
            })
            .collect();
        let goals: Box<[_]> = roster
            .iter()
            .enumerate()
            .map(|(i, &slot)| Subset {
                slot,
                policy: Policy::External,
                closed: true,
                bindings: &pairs[(i / 2) % 4],
            })
            .collect();
        let admitted = freeze(
            Registry {
                slots: &roster,
                closed: true,
            },
            &items,
            Policy::External,
        )
        .unwrap()
        .bind_subsets(&goals)
        .unwrap();
        let mut packet: Box<[_]> = roster
            .iter()
            .enumerate()
            .map(|(i, s)| (s.id, paths[i % 2].evidence(s.root)))
            .collect();
        packet[127].1 = replacement;
        admitted.replay_joint(&packet).map(|rows| {
            assert_eq!(rows.len(), items.len());
            for (i, row) in rows.iter().enumerate() {
                let (x, z) = targets[(i / 2) % 4];
                let (outcome, steps, bounds) = paths[i % 2].oracle(x, z);
                assert_eq!(row.selected.subset, goals[i]);
                assert_eq!(row.outcome, outcome);
                assert_eq!(row.steps, steps);
                assert_eq!(row.selected.checked.embedding.result.steps, bounds);
                let (direction, j) = if x == 0 { (Latest, 2) } else { (Earliest, 0) };
                assert_eq!(
                    row.selected.outcome,
                    SubsetOutcome::Counterexample {
                        pair: 0,
                        direction,
                        image: image(0, j),
                    }
                );
            }
        })
    };
    let root = slot(items[127]).root;
    // Separate backing arrays, equal addresses in the approved raw texts.
    let first = [image(0, 0), image(1, 1)];
    let last = [image(0, 2), image(1, 3)];
    let proof = Evidence {
        pin: root,
        earliest: Witness::Full(&first),
        latest: Witness::Full(&last),
    };
    assert_eq!(run(8, proof), Ok(()));
    let reject = |e| Err(slots::Failure::Replay(127, e));
    for cap in 0..8 {
        assert_eq!(run(cap, proof), reject(Failure::Budget));
    }
    let wrong = Evidence {
        latest: Witness::Full(&first),
        ..proof
    };
    assert_eq!(run(8, wrong), reject(Failure::Mismatch(Latest)));
    let missing = Evidence {
        latest: Witness::Missing,
        ..proof
    };
    assert_eq!(run(1, missing), reject(Failure::Budget));
    assert_eq!(run(2, missing), reject(Failure::Incomplete));
    let foreign = Evidence {
        pin: slot(items[0]).root,
        ..proof
    };
    assert_eq!(run(0, foreign), reject(Failure::Approval));
}

#[test]
fn blocked_paths_cannot_reuse_a_stop_from_another_occurrence() {
    use verum_proof::paid_embedding::Direction::Latest;
    let cells = matrix(0);
    let item = register(2, &cells, b"empty");
    let other = Registration { id: 42, ..item };
    let roster = [item, other].map(|x| Slot {
        budget: 8,
        ..slot(x)
    });
    let paths = Paths::new(item, 2);
    let proof = paths.evidence(roster[0].root);
    let wrong = Evidence {
        latest: Witness::Blocked {
            path: &[],
            at: word(0),
        },
        ..proof
    };
    let result = freeze(
        Registry {
            closed: true,
            slots: &roster,
        },
        &[item, other],
        Policy::External,
    )
    .unwrap()
    .replay(&[(item.id, proof), (other.id, wrong)]);
    assert_eq!(
        result,
        Err(slots::Failure::Replay(1, Failure::Mismatch(Latest)))
    );
}

#[test]
fn index_boundaries_keep_the_byte_plan_and_charge_every_skipped_column() {
    use verum_proof::paid_embedding::PROFILE;
    use verum_proof::paid_embedding_transfer::MAX_JOINT_STEPS;
    let right = "x ".repeat(128);
    let mask: [usize; 128] = std::array::from_fn(|i| i);
    let pairs = [(0, 0), (1, 2), (3, 125), (4, 127)];
    let bindings = [0, 1, 2, 3].map(|rank| {
        let (i, j) = pairs[rank];
        Binding {
            positions: [i, j],
            mask_ranks: [rank, j],
            image: image(i, j),
        }
    });
    let low = [0, 1, 2, 3, 4].map(|i| image(i, [0, 1, 2, 125, 127][i]));
    let high = [0, 1, 2, 3, 4].map(|i| image(i, [0, 2, 125, 126, 127][i]));
    let mut cells = [Cell::Forbidden; 5 * 128];
    for path in [[0, 1, 2, 125, 127], [0, 2, 125, 126, 127]] {
        for (i, j) in path.into_iter().enumerate() {
            cells[i * 128 + j] = Cell::Allowed;
        }
    }
    for extra in [false, true] {
        if extra {
            cells[2 * 128 + 124] = Cell::Allowed;
        }
        let plan = Plan {
            closed: true,
            left: Sequence {
                owner: "L",
                text: "x x x x x?",
            },
            right: Sequence {
                owner: "R",
                text: &right,
            },
            relation: &cells,
        };
        // Independent byte-level identity using the original one-cell stream.
        let mut hash = blake3::Hasher::new_derive_key(PROFILE);
        for value in ["L", "x x x x x?", "R", right.as_str()] {
            hash.update(&(value.len() as u64).to_le_bytes());
            hash.update(value.as_bytes());
        }
        for cell in &cells {
            hash.update(&[u8::from(*cell == Cell::Allowed)]);
        }
        let root: [u8; 32] = hash.finalize().into();
        assert_eq!(plan.pin(), Ok(root));
        let item = Registration {
            id: 73,
            plan_bytes: &root,
            scope_bytes: b"0134/all",
            plan,
            scopes: [
                Scope {
                    closed: true,
                    mask: &[0, 1, 3, 4],
                    counts: &[Count {
                        word: "x",
                        total: 5,
                        selected: 4,
                    }],
                },
                Scope {
                    closed: true,
                    mask: &mask,
                    counts: &[Count {
                        word: "x",
                        total: 128,
                        selected: 128,
                    }],
                },
            ],
        };
        let proof = Evidence {
            pin: root,
            earliest: Witness::Full(&low),
            latest: Witness::Full(&high),
        };
        let s = slot(item);
        let expected = if extra {
            JointOutcome::SomeOnly {
                witness: Box::new([0, 1, 2, 3, 4].map(|i| image(i, [0, 2, 124, 125, 127][i]))),
            }
        } else {
            JointOutcome::Incompatible {
                prefix: Box::new([image(0, 0), image(1, 2), image(2, 125)]),
                at: word(3),
            }
        };
        assert_eq!(MAX_JOINT_STEPS, 384);
        assert_eq!(
            one(item, s, &bindings, proof, 384),
            Ok((expected, 384, 256))
        );
        for cap in [0, 1, 64, 126, 127, 128, 255, 256, 257, 380, 381, 382, 383] {
            assert_eq!(
                one(item, s, &bindings, proof, cap),
                Err(slots::Failure::Replay(0, Failure::Budget))
            );
        }
    }
}
