//! Independently pinned raw files and typed statements. Both target red
//! occurrences have identical spelling and selected multiplicity one.
use verum_proof::{
    paid_embedding::{
        Cell::{Allowed as A, Forbidden as F},
        Evidence, Failure as PathError, Image, Outcome, Plan, Sequence,
        Witness::{Full, Missing},
    },
    paid_embedding_scope::{Count, Error as ScopeError, Scope},
    paid_embedding_slots::{Failure, Registry, Slot, Submission, verify},
    paid_suffix::Span,
};

const fn at(start: usize) -> Span {
    Span {
        start,
        end: start + 3,
    }
}
const FIRST: Image = Image {
    left: at(0),
    right: at(1),
};
const EARLY: &[Image] = &[
    FIRST,
    Image {
        left: at(4),
        right: at(5),
    },
];
const LATE: &[Image] = &[
    FIRST,
    Image {
        left: at(4),
        right: at(10),
    },
];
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
const LEFT: Scope<'static> = Scope {
    mask: &[1],
    counts: &[WHO, RED],
    closed: true,
};
const RIGHT: Scope<'static> = Scope {
    mask: &[1],
    counts: &[WHO, Count { total: 2, ..RED }],
    closed: true,
};

fn pin(s: &str) -> [u8; 32] {
    *blake3::Hash::from_hex(s).unwrap().as_bytes()
}
fn registered() -> [Slot<'static>; 2] {
    let first = Slot {
        id: 10,
        ppin: pin("43174bfc8234dc8405e715083cf186fa66bf01784c3563276d7801362e6b5444"),
        spin: pin("c80dff8c5c81dc47638ded20acf694934ac66915707bf4db8dfb786b7f5aeb1d"),
        root: pin("7198b4d2f1193856c46aba3fa47fbf32ac5753e384dd19aa9be583de1bf8b6ee"),
        masks: [&[1], &[1]],
        budget: 6,
    };
    [
        first,
        Slot {
            id: 20,
            spin: pin("1f9438bab72e4f0f50597993098a42a3c7f6de7f8c6d47ebecf14d104a0766b6"),
            masks: [&[1], &[2]],
            ..first
        },
    ]
}
fn submissions() -> [Submission<'static>; 2] {
    let first = Submission {
        id: 10,
        plan_bytes: include_bytes!("paid_embedding_slots/plan.json"),
        scope_bytes: include_bytes!("paid_embedding_slots/first.json"),
        plan: Plan {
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
        },
        scopes: [LEFT, RIGHT],
        evidence: Evidence {
            pin: registered()[0].root,
            earliest: Full(EARLY),
            latest: Full(LATE),
        },
    };
    [
        first,
        Submission {
            id: 20,
            scope_bytes: include_bytes!("paid_embedding_slots/second.json"),
            scopes: [
                LEFT,
                Scope {
                    mask: &[2],
                    ..RIGHT
                },
            ],
            ..first
        },
    ]
}

#[test]
fn identical_plan_and_paths_do_not_allow_a_mask_swap() {
    let slots = registered();
    let r = Registry {
        closed: true,
        slots: &slots,
    };
    let [a, b] = submissions();
    let got = verify(r, &[a, b]).unwrap();
    assert_eq!(got.len(), 2);
    assert_eq!([got[0].slot, got[1].slot], slots);
    assert_eq!(got[0].result, got[1].result);
    assert_eq!(
        got[0].result.outcome,
        Outcome::Ambiguous {
            at: at(4),
            earliest: at(5),
            latest: at(10)
        }
    );
    assert_eq!(verify(r, &[b, a]), Err(Failure::Order(0)));
    assert_eq!(
        verify(r, &[Submission { id: 10, ..b }, a]),
        Err(Failure::ScopePin(0))
    );
    // The original bytes and both pins still match. Only the second typed
    // mask is replaced. Its word counts are also valid for the other site.
    assert_eq!(
        verify(
            r,
            &[
                a,
                Submission {
                    scopes: a.scopes,
                    ..b
                }
            ]
        ),
        Err(Failure::Mask { slot: 1, side: 1 })
    );
    let left = Scope { mask: &[0], ..LEFT };
    assert_eq!(
        verify(
            r,
            &[
                Submission {
                    scopes: [left, RIGHT],
                    ..a
                },
                b
            ]
        ),
        Err(Failure::Mask { slot: 0, side: 0 })
    );
    let truncated = Submission {
        plan_bytes: &a.plan_bytes[..a.plan_bytes.len() - 1],
        ..a
    };
    assert_eq!(verify(r, &[truncated, b]), Err(Failure::PlanPin(0)));
}

#[test]
fn require_the_full_registry_and_both_existing_checks() {
    let slots = registered();
    let r = Registry {
        closed: true,
        slots: &slots,
    };
    let [a, b] = submissions();
    assert_eq!(verify(r, &[a]), Err(Failure::Incomplete));
    assert_eq!(verify(r, &[a, a]), Err(Failure::Duplicate(1)));
    assert_eq!(verify(r, &[a, b, b]), Err(Failure::Extra));
    assert_eq!(
        verify(Registry { closed: false, ..r }, &[a, b]),
        Err(Failure::Incomplete)
    );
    let swapped = [
        slots[0],
        Slot {
            spin: slots[0].spin,
            ..slots[1]
        },
    ];
    assert_eq!(
        verify(
            Registry {
                slots: &swapped,
                ..r
            },
            &[a, b]
        ),
        Err(Failure::Conflict(1))
    );
    let other_plan = Plan {
        relation: &[A, F, F, F, A, F],
        ..a.plan
    };
    assert_eq!(
        verify(
            r,
            &[
                Submission {
                    plan: other_plan,
                    ..a
                },
                b
            ]
        ),
        Err(Failure::Scope(0, ScopeError::Plan(PathError::Approval)))
    );
    let bad = Submission {
        evidence: Evidence {
            latest: Missing,
            ..a.evidence
        },
        ..a
    };
    assert_eq!(
        verify(r, &[bad, b]),
        Err(Failure::Replay(0, PathError::Incomplete))
    );
    assert_eq!(verify(r, &[bad, a]), Err(Failure::Duplicate(1)));
}

#[test]
fn admission_is_per_slot_even_when_file_pins_and_extrema_match() {
    let slots = registered();
    let r = Registry {
        closed: true,
        slots: &slots,
    };
    let [mut a, mut b] = submissions();
    // Neither greedy scan visits (0, 2). Enabling it changes the approved
    // matrix without changing a single image or either mask.
    let changed = Plan {
        relation: &[A, F, A, F, A, A],
        ..b.plan
    };
    let other = changed.pin().unwrap();
    assert_ne!(other, slots[1].root);
    let checked = verum_proof::paid_embedding::verify(
        changed,
        other,
        Evidence { pin: other, ..b.evidence },
        slots[1].budget,
    )
    .unwrap();
    assert_eq!(checked.outcome, verify(r, &[a, b]).unwrap()[1].result.outcome);

    // The same PPIN cannot stand in for the second typed plan. Its
    // admission must fail before examining a missing path in slot zero.
    a.evidence.latest = Missing;
    b.plan = changed;
    assert_eq!(
        verify(r, &[a, b]),
        Err(Failure::Scope(1, ScopeError::Plan(PathError::Approval)))
    );
    // Conversely the original input cannot authenticate a fresh witness pin.
    let [a, mut b] = submissions();
    b.evidence.pin = other;
    assert_eq!(
        verify(r, &[a, b]),
        Err(Failure::Replay(1, PathError::Approval))
    );
}
