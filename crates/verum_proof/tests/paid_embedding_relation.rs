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
