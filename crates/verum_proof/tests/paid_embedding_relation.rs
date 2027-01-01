use verum_proof::{
    paid_embedding::{
        self as path,
        Cell::{Allowed as A, Forbidden as F, Unknown},
        Image, Plan, Sequence,
    },
    paid_embedding_relation::{Error, check, derive},
    paid_embedding_scope::{self as scope, Count, Scope},
    paid_embedding_slots::Slot,
    paid_suffix::Span,
};

const fn count(word: &'static str, total: usize, selected: usize) -> Count<'static> {
    Count {
        word,
        total,
        selected,
    }
}
const WHO: Count<'static> = count("Who", 1, 0);
const TAG: Count<'static> = count("tags", 1, 1);
const SHORT: Scope<'static> = Scope {
    mask: &[1, 2],
    counts: &[WHO, TAG, count("box", 1, 1)],
    closed: true,
};
const TWO: Scope<'static> = Scope {
    mask: &[1, 2, 3, 4],
    counts: &[WHO, TAG, count("red", 2, 2), count("lid", 1, 1)],
    closed: true,
};
const ONE: Scope<'static> = Scope {
    mask: &[1, 2, 3],
    counts: &[WHO, TAG, count("red", 1, 1), count("lid", 1, 1)],
    closed: true,
};
const DOUBLE: [path::Cell; 15] = [A, F, F, F, F, F, A, F, F, F, F, F, F, F, A];
const SINGLE: [path::Cell; 12] = [A, F, F, F, F, A, F, F, F, F, A, A];

fn axes<'a>(left: &'a str, right: &'a str) -> [Sequence<'a>; 2] {
    [
        Sequence {
            owner: "short",
            text: left,
        },
        Sequence {
            owner: "long",
            text: right,
        },
    ]
}
fn words(right: &str) -> [Sequence<'_>; 2] {
    axes("Who tags box?", right)
}
fn plan<'a>(axes: [Sequence<'a>; 2], cells: &'a [path::Cell]) -> Plan<'a> {
    Plan {
        left: axes[0],
        right: axes[1],
        relation: cells,
        closed: true,
    }
}
// Only the external root and physical masks are used in this layer.
fn slot<'a>(root: [u8; 32], scopes: [Scope<'a>; 2]) -> Slot<'a> {
    Slot {
        id: 1,
        ppin: [0; 32],
        spin: [0; 32],
        root,
        budget: 10,
        masks: scopes.map(|s| s.mask),
    }
}
fn image(i: usize, j: usize) -> Image {
    let span = |(start, end)| Span { start, end };
    Image {
        left: span([(0, 3), (4, 8), (9, 12)][i]),
        right: span([(0, 3), (4, 8), (9, 12), (13, 16), (17, 20)][j]),
    }
}

#[test]
fn repeated_insertions_exclude_a_singleton_but_one_copy_competes() {
    for (text, scope, expected, first, last) in [
        ("Who tags red red lid?", TWO, DOUBLE.as_slice(), 4, 4),
        ("Who tags red lid?", ONE, SINGLE.as_slice(), 2, 3),
    ] {
        let axes = words(text);
        let masks = [SHORT, scope];
        let relation = derive(axes, masks).unwrap();
        assert_eq!(&*relation.cells, expected);
        let p = plan(axes, expected);
        let approved = slot(relation.root, masks);
        check(approved, p, masks).unwrap();
        let lo = [image(0, 0), image(1, 1), image(2, first)];
        let hi = [image(0, 0), image(1, 1), image(2, last)];
        let evidence = path::Evidence {
            pin: relation.root,
            earliest: path::Witness::Full(&lo),
            latest: path::Witness::Full(&hi),
        };
        let got = path::verify(p, approved.root, evidence, approved.budget).unwrap();
        assert_eq!(
            got.outcome,
            if first == last {
                path::Outcome::Unique
            } else {
                path::Outcome::Ambiguous {
                    at: lo[2].left,
                    earliest: lo[2].right,
                    latest: hi[2].right,
                }
            }
        );
        // Neither red can replace lid in the longer question. In the shorter
        // variant either real path alone would hide the other possible image.
        for j in [2, 3] {
            let forced = [lo[0], lo[1], image(2, j)];
            let claim = path::Evidence {
                earliest: path::Witness::Full(&forced),
                latest: path::Witness::Full(&forced),
                ..evidence
            };
            let side = if j == first {
                path::Direction::Latest
            } else {
                path::Direction::Earliest
            };
            assert_eq!(
                path::verify(p, approved.root, claim, approved.budget),
                Err(path::Failure::Mismatch(side))
            );
        }
    }
}

#[test]
fn omitting_either_red_cannot_turn_a_double_into_a_single() {
    let axes = words("Who tags red red lid?");
    let p = plan(axes, &DOUBLE);
    let approved = slot(p.pin().unwrap(), [SHORT, TWO]);
    for mask in [&[1, 2, 4][..], &[1, 3, 4]] {
        let mut partial = Scope { mask, ..TWO };
        assert_eq!(
            check(approved, p, [SHORT, partial]),
            Err(Error::Scope(scope::Error::Multiplicity {
                side: 1,
                group: 2
            }))
        );
        // Recounting the remaining selected words still leaves two unselected
        // positions on the right against only one on the left.
        let counts = [WHO, TAG, count("red", 2, 1), count("lid", 1, 1)];
        partial.counts = &counts;
        assert_eq!(check(approved, p, [SHORT, partial]), Err(Error::Shape));
    }
}

#[test]
fn even_a_newly_approved_matrix_must_match_every_cell() {
    let axes = words("Who tags red red lid?");
    let scopes = [SHORT, TWO];
    for (i, j) in [(2, 4), (2, 2), (0, 4), (1, 4), (2, 1)] {
        let mut changed = DOUBLE;
        let k = 5 * i + j;
        changed[k] = if DOUBLE[k] == A { F } else { A };
        let p = plan(axes, &changed);
        assert_eq!(
            check(slot(p.pin().unwrap(), scopes), p, scopes),
            Err(Error::Pair {
                left: i,
                right: j,
                expected: DOUBLE[k]
            })
        );
    }
    let p = plan(axes, &DOUBLE);
    let approved = slot(p.pin().unwrap(), scopes);
    let mut open = DOUBLE;
    open[4] = Unknown; // not needed by either greedy witness
    for cells in [&DOUBLE[..14], open.as_slice()] {
        assert_eq!(
            check(approved, plan(axes, cells), scopes),
            Err(Error::Plan(path::Failure::Incomplete))
        );
    }
    let mut counts = [WHO, TAG, count("red", 2, 2), count("lid", 1, 1)];
    counts[2].total = 1;
    let forged = Scope {
        counts: &counts,
        mask: TWO.mask,
        closed: true,
    };
    assert_eq!(
        check(approved, p, [SHORT, forged]),
        Err(Error::Scope(scope::Error::Multiplicity {
            side: 1,
            group: 2
        }))
    );
    assert_eq!(
        check(
            approved,
            p,
            [
                SHORT,
                Scope {
                    closed: false,
                    ..TWO
                }
            ]
        ),
        Err(Error::Plan(path::Failure::Incomplete))
    );
    assert_eq!(
        check(
            approved,
            p,
            [
                SHORT,
                Scope {
                    counts: &TWO.counts[..3],
                    ..TWO
                }
            ]
        ),
        Err(Error::Scope(scope::Error::Inventory(1)))
    );
    let mut moved = p;
    moved.right.owner = "other";
    assert_eq!(
        check(approved, moved, scopes),
        Err(Error::Plan(path::Failure::Approval))
    );
    assert_eq!(derive([p.left, p.left], [SHORT, SHORT]), Err(Error::Shape));
    let omitted = Scope {
        mask: &[1, 2, 3],
        counts: &[WHO, TAG, count("red", 2, 2), count("lid", 1, 0)],
        closed: true,
    };
    assert_eq!(derive(axes, [SHORT, omitted]), Err(Error::Shape));
}

#[test]
fn unchanged_matrix_and_spans_do_not_reauthorize_a_renamed_insertion() {
    let old = [SHORT, TWO];
    let fresh = [
        SHORT,
        Scope {
            counts: &[WHO, TAG, count("tan", 2, 2), count("lid", 1, 1)],
            ..TWO
        },
    ];
    let a = plan(words("Who tags red red lid?"), &DOUBLE);
    let b = plan(words("Who tags tan tan lid?"), &DOUBLE);
    let before = slot(a.pin().unwrap(), old);
    let after = slot(b.pin().unwrap(), fresh);
    assert_ne!(before.root, after.root);
    check(before, a, old).unwrap();
    check(after, b, fresh).unwrap();
    // All masks, counts and physical paths are unchanged. Isolate the
    // stale spelling from a stale root and from stale witness approval.
    assert_eq!(
        check(after, b, old),
        Err(Error::Scope(scope::Error::Inventory(1)))
    );
    assert_eq!(
        check(before, b, fresh),
        Err(Error::Plan(path::Failure::Approval))
    );
    let sites = [image(0, 0), image(1, 1), image(2, 4)];
    let replay = |p, root, pin| {
        let full = path::Witness::Full(&sites);
        path::verify(
            p,
            root,
            path::Evidence {
                pin,
                earliest: full,
                latest: full,
            },
            10,
        )
    };
    assert_eq!(
        replay(a, before.root, before.root).unwrap().outcome,
        path::Outcome::Unique
    );
    assert_eq!(
        replay(b, after.root, before.root),
        Err(path::Failure::Approval)
    );
    assert_eq!(
        replay(b, after.root, after.root).unwrap().outcome,
        path::Outcome::Unique
    );
}

#[test]
fn same_root_and_totals_cannot_reassign_a_repeated_word() {
    let axes = axes("red red?", "red red lid?");
    let left = Scope {
        mask: &[0],
        counts: &[count("red", 2, 1)],
        closed: true,
    };
    let right = Scope {
        mask: &[0, 2],
        counts: &[count("red", 2, 1), count("lid", 1, 1)],
        closed: true,
    };
    let scopes = [left, right];
    let moved = [
        Scope { mask: &[1], ..left },
        Scope {
            mask: &[1, 2],
            ..right
        },
    ];
    let a = derive(axes, scopes).unwrap();
    assert_eq!(a, derive(axes, moved).unwrap());
    assert_eq!(&*a.cells, &[A, F, F, F, A, F]);
    let p = plan(axes, &a.cells);
    assert_eq!(check(slot(a.root, scopes), p, moved), Err(Error::Mask(0)));
    assert_eq!(
        check(slot(a.root, [moved[0], right]), p, moved),
        Err(Error::Mask(1))
    );
}

#[test]
fn repeated_positions_keep_their_own_mask_bits_and_freshness_is_global() {
    let axes = axes("A x x L c", "c R x B x y");
    let scopes = [
        Scope {
            mask: &[1, 3, 4],
            counts: &[
                count("A", 1, 0),
                count("x", 2, 1),
                count("L", 1, 1),
                count("c", 1, 1),
            ],
            closed: true,
        },
        Scope {
            mask: &[0, 2, 3, 5],
            counts: &[
                count("c", 1, 1),
                count("R", 1, 0),
                count("x", 2, 1),
                count("B", 1, 1),
                count("y", 1, 1),
            ],
            closed: true,
        },
    ];
    // Unselected fresh A/R cannot pair. Only L may rename to B or y.
    // Shared c maps across different dictionary ranks. Both x sites remain.
    let expected: [_; 30] = std::array::from_fn(|k| match (k / 6, k % 6) {
        (1, 2) | (2, 4) | (3, 3 | 5) | (4, 0) => A,
        _ => F,
    });
    let r = derive(axes, scopes).unwrap();
    assert_eq!(&*r.cells, &expected);
    let p = plan(axes, &expected);
    assert_eq!(p.pin().unwrap(), r.root);
    check(slot(r.root, scopes), p, scopes).unwrap();
}

#[test]
fn partial_dictionary_indices_cannot_bypass_inventory_or_reorder_failures() {
    let axis = words("Who tags red red lid?");
    let p = plan(axis, &DOUBLE);
    let good = [SHORT, TWO];
    let mut wrong_slot = slot([0; 32], good);
    wrong_slot.masks[1] = &[1, 2, 4];
    // The last total is false only after indexing all words of both axes.
    let bad = [
        SHORT,
        Scope {
            counts: &[WHO, TAG, count("red", 2, 2), count("lid", 2, 1)],
            ..TWO
        },
    ];
    let why = Error::Scope(scope::Error::Multiplicity { side: 1, group: 3 });
    assert_eq!(derive(axis, bad).unwrap_err(), why);
    assert_eq!(check(wrong_slot, p, bad).unwrap_err(), why);
    assert_eq!(
        check(wrong_slot, plan(axis, &DOUBLE[..14]), bad),
        Err(Error::Plan(path::Failure::Incomplete))
    );
    assert_eq!(check(wrong_slot, p, good), Err(Error::Mask(1)));
    check(slot(p.pin().unwrap(), good), p, good).unwrap();
}

#[test]
fn largest_relation_checks_the_unvisited_tail_and_keeps_budget_and_error_order() {
    const N: usize = 128;
    // All 127 left classes are present on the right. The new final class
    // cannot pair with any of them. The only image is the physical diagonal.
    let names = std::array::from_fn::<_, N, _>(|i| {
        format!(
            "{}{}",
            char::from(b'a' + (i / 26) as u8),
            char::from(b'a' + (i % 26) as u8)
        )
    });
    let counts = names.each_ref().map(|w| Count {
        word: w.as_str(),
        total: 1,
        selected: 1,
    });
    let positions = std::array::from_fn::<_, N, _>(|i| i);
    let scopes = [N - 1, N].map(|n| Scope {
        mask: &positions[..n],
        counts: &counts[..n],
        closed: true,
    });
    let left = names[..N - 1].join(" ");
    let right = names.join(" ");
    let axis = axes(&left, &right);
    let r = derive(axis, scopes).unwrap();
    assert_eq!(r.cells.len(), (N - 1) * N);
    for (k, &cell) in r.cells.iter().enumerate() {
        assert_eq!(cell, if k / N == k % N { A } else { F });
    }
    let p = plan(axis, &r.cells);
    let registration = slot(r.root, scopes);
    check(registration, p, scopes).unwrap();
    let diagonal = std::array::from_fn::<_, { N - 1 }, _>(|i| {
        let s = Span {
            start: 3 * i,
            end: 3 * i + 2,
        };
        Image { left: s, right: s }
    });
    let e = path::Evidence {
        pin: r.root,
        earliest: path::Witness::Full(&diagonal),
        latest: path::Witness::Full(&diagonal),
    };
    assert_eq!(path::verify(p, r.root, e, 254), Err(path::Failure::Budget));
    let checked = path::verify(p, r.root, e, 255).unwrap();
    assert_eq!(
        (checked.outcome, checked.steps),
        (path::Outcome::Unique, 255)
    );

    // Last row, immediately before its match: skipped by both extrema.
    let mut cells = r.cells.clone();
    let bad = (N - 2) * N + N - 3;
    cells[bad] = A;
    let q = plan(axis, &cells);
    assert_eq!(
        check(registration, q, scopes),
        Err(Error::Plan(path::Failure::Approval))
    );
    assert_eq!(
        check(slot(q.pin().unwrap(), scopes), q, scopes),
        Err(Error::Pair {
            left: N - 2,
            right: N - 3,
            expected: F
        })
    );
    cells[1] = A;
    let q = plan(axis, &cells);
    assert_eq!(
        check(slot(q.pin().unwrap(), scopes), q, scopes),
        Err(Error::Pair {
            left: 0,
            right: 1,
            expected: F
        })
    );
    *cells.last_mut().unwrap() = Unknown;
    assert_eq!(
        check(registration, plan(axis, &cells), scopes),
        Err(Error::Plan(path::Failure::Incomplete))
    );
    assert_eq!(
        derive(axes(&left, &format!("{right} zz")), scopes),
        Err(Error::Plan(path::Failure::Limit))
    );
}
