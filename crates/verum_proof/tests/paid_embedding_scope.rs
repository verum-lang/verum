use verum_proof::{
    paid_embedding::{
        Cell::{Allowed as A, Forbidden as F},
        Evidence, Failure, Image, Outcome, Plan, Sequence,
        Witness::Full,
        verify,
    },
    paid_embedding_scope::{Count, Error, Scope, check},
    paid_suffix::Span,
};

const P: Plan<'static> = Plan {
    left: Sequence {
        owner: "a",
        text: "Who red?",
    },
    right: Sequence {
        owner: "b",
        text: " Who red  red?\n",
    },
    relation: &[A, F, F, F, A, A],
    closed: true,
};
const WHO: Count<'static> = Count {
    word: "Who",
    total: 1,
    selected: 0,
};
const RED: Count<'static> = Count {
    word: "red",
    total: 1,
    selected: 1,
};
const TWO: Count<'static> = Count {
    word: "red",
    total: 2,
    selected: 2,
};
const L: Scope<'static> = Scope {
    mask: &[1],
    counts: &[WHO, RED],
    closed: true,
};
const R: Scope<'static> = Scope {
    mask: &[1, 2],
    counts: &[WHO, TWO],
    closed: true,
};

#[test]
fn complete_inventory_alone_cannot_establish_uniqueness() {
    let pin = P.pin().unwrap();
    check(P, pin, [L, R]).unwrap();
    let s = |start, end| Span { start, end };
    let first = Image {
        left: s(0, 3),
        right: s(1, 4),
    };
    let lo = [
        first,
        Image {
            left: s(4, 7),
            right: s(5, 8),
        },
    ];
    let hi = [
        first,
        Image {
            left: s(4, 7),
            right: s(10, 13),
        },
    ];
    let e = Evidence {
        pin,
        earliest: Full(&lo),
        latest: Full(&hi),
    };
    assert_eq!(
        verify(P, pin, e, 6).unwrap().outcome,
        Outcome::Ambiguous {
            at: s(4, 7),
            earliest: s(5, 8),
            latest: s(10, 13)
        }
    );
    let q = Plan {
        relation: &[A, F, F, F, A, F],
        ..P
    };
    assert_eq!(check(q, pin, [L, R]), Err(Error::Plan(Failure::Approval)));
    let other = q.pin().unwrap();
    check(q, other, [L, R]).unwrap();
    let only = Evidence {
        pin: other,
        earliest: Full(&lo),
        latest: Full(&lo),
    };
    assert_eq!(verify(q, other, only, 6).unwrap().outcome, Outcome::Unique);
}

#[test]
fn check_both_sides_before_admitting_a_path() {
    let pin = P.pin().unwrap();
    for mask in [[1, 1], [2, 1], [1, 3], [0, usize::MAX]] {
        assert_eq!(
            check(P, pin, [L, Scope { mask: &mask, ..R }]),
            Err(Error::Mask(1))
        );
    }
    for counts in [&[WHO][..], &[TWO, WHO], &[WHO, TWO, TWO]] {
        assert_eq!(
            check(P, pin, [L, Scope { counts, ..R }]),
            Err(Error::Inventory(1))
        );
    }
    for right in [
        Scope { mask: &[1], ..R },
        Scope {
            counts: &[WHO, RED],
            ..R
        },
    ] {
        assert_eq!(
            check(P, pin, [L, right]),
            Err(Error::Multiplicity { side: 1, group: 1 })
        );
    }
    assert_eq!(
        check(
            P,
            pin,
            [
                Scope {
                    counts: &[WHO, TWO],
                    ..L
                },
                R
            ]
        ),
        Err(Error::Multiplicity { side: 0, group: 1 })
    );
    assert_eq!(
        check(P, pin, [Scope { closed: false, ..L }, R]),
        Err(Error::Plan(Failure::Incomplete))
    );
    let missing_cell = Plan {
        relation: &P.relation[..5],
        ..P
    };
    assert_eq!(
        check(missing_cell, pin, [L, R]),
        Err(Error::Plan(Failure::Incomplete))
    );
}
