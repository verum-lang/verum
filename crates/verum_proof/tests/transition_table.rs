//! Finite inventory controls only. No assertion of safety or completeness of a source import.
use verum_proof::transition_table::{
    Answer::{Null, Symbol},
    Cell,
    Cell::{Absent, Step},
    Difference, Failure, Input, Side, Table, Transition, compare,
};

type Row = Transition<'static>;
const LEFT: [&str; 5] = ["s0", "s1", "s2", "s3", "s4"];
const RIGHT: [&str; 5] = ["t0", "t1", "t2", "t3", "t4"];
const fn read(history: &'static str) -> Input<'static> {
    Input {
        history,
        question: "read",
        action: "advance",
    }
}
const X: [Input<'static>; 4] = [
    read("prefix0"),
    read("prefix1"),
    read("prefix2"),
    read("prefix3"),
];
const SECOND: usize = 5;

fn rows(states: [&'static str; 5], costs: [u64; 4]) -> [Row; 20] {
    std::array::from_fn(|n| {
        let (i, j) = (n / 4, n % 4);
        let cell = if i == j {
            Step {
                answer: if i == 1 { Null } else { Symbol("valid") },
                cost: costs[i],
                after: states[i + 1],
            }
        } else {
            Absent
        };
        Transition {
            before: states[i],
            input: X[j],
            cell,
            session: "session",
        }
    })
}

fn fixture() -> ([Row; 20], [Row; 20]) {
    (rows(LEFT, [1, 1, 1, 20]), rows(RIGHT, [2, 2, 3, 0]))
}

fn model<'a>(left: &'a [Row], right: &'a [Row]) -> [Table<'a>; 2] {
    [("reference", &LEFT, left), ("candidate", &RIGHT, right)].map(|(owner, states, rows)| Table {
        owner,
        initial: states[0],
        rows,
        states,
        inputs: &X,
        session: "session",
        unit: "work",
    })
}

fn differences(a: [Table<'_>; 2], b: [Table<'_>; 2]) -> Box<[Difference; 2]> {
    let Err(Failure::Rows(d)) = compare(a, b) else {
        panic!("expected row witnesses")
    };
    d
}

#[test]
fn permuted_tables_keep_explicit_absence_distinct_from_silence() {
    let (left, right) = fixture();
    let (mut old, mut next) = (left, right);
    old.reverse();
    next.rotate_left(1);
    let checked = compare(model(&left, &right), model(&old, &next)).unwrap();
    for (side, table) in [(Side::Left, left), (Side::Right, right)] {
        for row in table {
            assert_eq!(checked.lookup(side, row.before, row.input), Some(row.cell));
        }
    }
    fn query<'a>(table: [Table<'a>; 2]) -> Option<Cell<'a>> {
        compare(table, table)
            .unwrap()
            .lookup(Side::Right, "t1", X[1])
    }
    assert_eq!(
        query(model(&left, &right)),
        Some(Step {
            answer: Null,
            cost: 2,
            after: "t2"
        })
    );
    assert_eq!(checked.lookup(Side::Right, "unknown", X[1]), None);
    let mut revised = right;
    revised[SECOND].cell = Absent;
    assert_eq!(query(model(&left, &revised)), Some(Absent));
    let changed = Step {
        answer: Symbol("valid"),
        cost: 2,
        after: "t2",
    };
    revised[SECOND].cell = changed;
    assert_eq!(query(model(&left, &revised)), Some(changed));
}

#[test]
fn an_extra_result_cannot_hide_behind_the_matching_answer() {
    let (left, right) = fixture();
    let approved = model(&left, &right);
    for cell in [
        Step {
            answer: Symbol("valid"),
            cost: 2,
            after: "t2",
        },
        Step {
            answer: Null,
            cost: 2,
            after: "t4",
        },
        Step {
            answer: Null,
            cost: 3,
            after: "t2",
        },
        Absent,
    ] {
        for extra in [0, 20] {
            let mut proposed = [right[SECOND]; 21];
            proposed[extra].cell = cell;
            let start = if extra == 0 { 1 } else { 0 };
            proposed[start..start + 20].copy_from_slice(&right);
            let candidate = model(&left, &proposed);
            let diff = differences(approved, candidate);
            assert_eq!(diff[0], Difference::default());
            assert_eq!(diff[1].extra_in_submission, Some(extra));
            assert_eq!(diff[1].missing_from_submission, None);
            let [i, j] = diff[1].submitted.ambiguous.unwrap();
            assert_eq!(proposed[i].before, proposed[j].before);
            assert_eq!(proposed[i].input, proposed[j].input);
            assert_ne!(proposed[i].cell, proposed[j].cell);
            let both = differences(candidate, candidate);
            assert_eq!(both[1].missing_from_submission, None);
            assert_eq!(both[1].extra_in_submission, None);
            assert_eq!(both[1].approved.ambiguous, Some([i, j]));
            assert_eq!(both[1].submitted.ambiguous, Some([i, j]));
        }
    }
    let mut duplicate = [right[SECOND]; 21];
    duplicate[..20].copy_from_slice(&right);
    let copied = model(&left, &duplicate);
    let diff = differences(approved, copied);
    assert_eq!(diff[1].extra_in_submission, Some(20));
    assert_eq!(diff[1].submitted.duplicate, Some([SECOND, 20]));
    assert_eq!(diff[1].submitted.ambiguous, None);
    assert!(differences(copied, copied)[1].approved.duplicate.is_some());
}

#[test]
fn omissions_and_ordered_fields_are_checked_on_both_sides() {
    let (mut left, mut right) = fixture();
    left.swap(SECOND, 19);
    right.swap(SECOND, 19);
    let approved = model(&left, &right);
    let incomplete = model(&left[..19], &right[..19]);
    let gaps = differences(approved, incomplete);
    for side in gaps.iter() {
        assert_eq!(side.missing_from_submission, Some(19));
        assert_eq!(side.extra_in_submission, None);
    }
    for (side, pair) in [(0, incomplete), (1, model(&left, &right[..19]))] {
        assert_eq!(
            compare(pair, pair).unwrap_err(),
            Failure::MissingDefinition {
                side,
                state: 1,
                input: 1
            },
        );
    }
    let row = right[19];
    for changed in [
        Transition {
            before: "t0",
            ..row
        },
        Transition {
            input: Input {
                question: "advance",
                action: "read",
                ..row.input
            },
            ..row
        },
        Transition {
            input: read("other"),
            ..row
        },
        Transition {
            cell: Step {
                answer: Symbol("null"),
                cost: 2,
                after: "t2",
            },
            ..row
        },
        Transition {
            cell: Step {
                answer: Symbol("valid"),
                cost: 2,
                after: "t2",
            },
            ..row
        },
        Transition {
            cell: Step {
                answer: Null,
                cost: u64::MAX,
                after: "t2",
            },
            ..row
        },
        Transition {
            cell: Absent,
            ..row
        },
    ] {
        let mut submitted = right;
        submitted[19] = changed;
        let diff = differences(approved, model(&left, &submitted));
        assert_eq!(diff[1].missing_from_submission, Some(19));
        assert_eq!(diff[1].extra_in_submission, Some(19));
    }
    // Alter just the last cost delta from -20 to -19.
    let mut new_cost = right;
    new_cost[15].cell = Step {
        answer: Symbol("valid"),
        cost: 1,
        after: "t4",
    };
    let diff = differences(approved, model(&left, &new_cost));
    assert_eq!(diff[1].missing_from_submission, Some(15));
    assert_eq!(diff[1].extra_in_submission, Some(15));
}

#[test]
fn reject_scope_changes_bad_domains_split_sessions_and_excess_work() {
    let (left, mut right) = fixture();
    let start = right;
    let approved = model(&left, &start);
    let mut swapped = approved;
    swapped.reverse();
    assert_eq!(
        compare(approved, swapped).unwrap_err(),
        Failure::ScopeMismatch
    );
    for changed in [
        Table {
            initial: "t1",
            ..approved[1]
        },
        Table {
            owner: "other",
            ..approved[1]
        },
        Table {
            unit: "ticks",
            ..approved[1]
        },
        Table {
            session: "next",
            ..approved[1]
        },
        Table {
            states: &LEFT,
            ..approved[1]
        },
        Table {
            inputs: &X[..3],
            ..approved[1]
        },
    ] {
        assert_eq!(
            compare(approved, [approved[0], changed]).unwrap_err(),
            Failure::ScopeMismatch
        );
    }
    let repeated = [X[0], X[1], X[1], X[3]];
    let bad = approved.map(|t| Table {
        inputs: &repeated,
        ..t
    });
    assert_eq!(
        compare(bad, bad).unwrap_err(),
        Failure::InvalidDomain { side: 0 }
    );
    right[10].session = "other";
    assert_eq!(
        compare(approved, model(&left, &right)).unwrap_err(),
        Failure::MixedSession {
            side: 1,
            submitted: true,
            row: 10
        }
    );
    right = start;
    right[10].cell = Step {
        answer: Symbol("valid"),
        cost: 3,
        after: "other",
    };
    let outside = model(&left, &right);
    assert_eq!(
        compare(outside, outside).unwrap_err(),
        Failure::OutsideDomain { side: 1, row: 10 }
    );
    let many: Box<[_]> = std::iter::repeat_n("", verum_proof::admission::MAX_NODES + 1).collect();
    let oversized = [
        Table {
            states: &many,
            ..approved[0]
        },
        approved[1],
    ];
    assert_eq!(
        compare(approved, oversized).unwrap_err(),
        Failure::ResourceExhausted
    );
}

#[path = "transition_table/credit_invariant.rs"]
mod credit_invariant;

#[path = "transition_table/intent.rs"]
mod intent;
