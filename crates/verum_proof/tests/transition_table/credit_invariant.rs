//! Finite table evidence, with an external statement and independent submitted
//! rows. The test manifest is a fixture, not an assertion about source import.
use super::{Absent, LEFT, Null, RIGHT, Row, SECOND, Step, Symbol, fixture, model};
use verum_proof::credit_invariant::{
    Bound, Coverage, Failure::*, FirstStep, Statement, replay, replay_with_limit,
};
use verum_proof::transition_table::Failure as TableFailure;

fn goal<'a>(left: &'a [Row], right: &'a [Row]) -> Statement<'a> {
    Statement {
        source_manifest_sha256: [17; 32],
        revision: "observations/v1",
        coverage: [Coverage::Closed; 2],
        tables: model(left, right),
        credit: 4,
    }
}
fn bounds(minimum: [u64; 5]) -> [Bound<'static>; 5] {
    std::array::from_fn(|i| Bound {
        pair: [LEFT[i], RIGHT[i]],
        minimum: minimum[i],
    })
}
const REQUIREMENTS: [u64; 5] = [4, 3, 2, 0, 0];

#[test]
fn every_successor_preserves_the_lower_bound_including_zero_credit() {
    let (left, right) = fixture();
    let approved = goal(&left, &right);
    let mut rows = right;
    rows.rotate_left(3);
    let sent = goal(&left, &rows);
    let proof = bounds(REQUIREMENTS);
    let checked = replay_with_limit(approved, sent, &proof, 20).unwrap();
    assert_eq!(checked.statement().credit, 4);
    assert_eq!(checked.transitions(), 4);
    assert_eq!(
        checked.first(),
        &FirstStep {
            input: 0,
            answer: Symbol("valid"),
            after: ["s1", "t1"],
            residual: 3
        }
    );
    assert_eq!(
        replay_with_limit(approved, sent, &proof, 19).unwrap_err(),
        ResourceExhausted
    );
    // These are rejected proposals. The first is too strong, the second
    // leaves too little for the third step despite the large later refund.
    assert_eq!(
        replay(approved, sent, &bounds([4; 5])).unwrap_err(),
        Insufficient { pair: 0, input: 0 }
    );
    assert_eq!(
        replay(approved, sent, &bounds([4, 3, 1, 0, 0])).unwrap_err(),
        Insufficient { pair: 2, input: 2 }
    );
    assert_eq!(
        replay(approved, sent, &proof[1..]).unwrap_err(),
        NoInitialPair
    );
    assert_eq!(
        replay(approved, sent, &proof[..4]).unwrap_err(),
        NotClosed { pair: 3, input: 3 }
    );
    let mut repeated = proof;
    repeated[1] = proof[0];
    assert_eq!(
        replay(approved, sent, &repeated).unwrap_err(),
        UnorderedOrDuplicate
    );
    for credit in [1, 3] {
        let smaller = Statement { credit, ..approved };
        assert_eq!(replay(smaller, smaller, &proof).unwrap_err(), InitialCredit);
        assert_eq!(replay(smaller, sent, &proof).unwrap_err(), ScopeMismatch);
    }
}

#[test]
fn an_omission_an_undefined_step_and_a_silent_reply_are_distinct() {
    let (left, mut right) = fixture();
    let proof = bounds(REQUIREMENTS);
    let partial = goal(&left, &right[..19]);
    assert!(matches!(
        replay(partial, partial, &proof),
        Err(Tables(TableFailure::MissingDefinition { side: 1, .. }))
    ));
    right[SECOND].cell = Absent;
    let missing = goal(&left, &right);
    assert_eq!(
        replay(missing, missing, &proof).unwrap_err(),
        Missing { pair: 1, input: 1 }
    );
    right[SECOND].cell = Step {
        answer: Symbol("valid"),
        cost: 2,
        after: "t2",
    };
    let changed = goal(&left, &right);
    assert_eq!(
        replay(changed, changed, &proof).unwrap_err(),
        Changed { pair: 1, input: 1 }
    );
    let mut reversed = changed;
    reversed.tables.reverse();
    // In either direction the left and right replies must actually agree.
    let reversed_proof = proof.map(|r| Bound {
        pair: [r.pair[1], r.pair[0]],
        ..r
    });
    assert_eq!(
        replay(reversed, reversed, &reversed_proof).unwrap_err(),
        Changed { pair: 1, input: 1 }
    );
}

#[test]
fn another_input_outside_the_fixed_word_can_break_the_invariant() {
    let (mut left, mut right) = fixture();
    let proof = bounds(REQUIREMENTS);
    // The original word still succeeds. A second enabled input from pair
    // one must now match, and its loop cannot consume credit each time.
    left[4].cell = Step {
        answer: Null,
        cost: 0,
        after: "s1",
    };
    let missing = goal(&left, &right);
    assert_eq!(
        replay(missing, missing, &proof).unwrap_err(),
        Missing { pair: 1, input: 0 }
    );
    right[4].cell = Step {
        answer: Null,
        cost: 1,
        after: "t1",
    };
    let looped = goal(&left, &right);
    assert_eq!(
        replay(looped, looped, &proof).unwrap_err(),
        Insufficient { pair: 1, input: 0 }
    );
    right[4].cell = Step {
        answer: Null,
        cost: 0,
        after: "t2",
    };
    let unpaired = goal(&left, &right);
    assert_eq!(
        replay(unpaired, unpaired, &proof).unwrap_err(),
        NotClosed { pair: 1, input: 0 }
    );
    right[4].cell = Step {
        answer: Null,
        cost: 0,
        after: "t1",
    };
    let closed = goal(&left, &right);
    assert_eq!(replay(closed, closed, &proof).unwrap().transitions(), 5);
}

#[test]
fn unreachable_rows_are_still_bound_and_the_initial_step_cannot_be_vacuous() {
    let (mut left, mut right) = fixture();
    let proof = [Bound {
        pair: ["s0", "t0"],
        minimum: 0,
    }];
    left[0].cell = Step {
        answer: Null,
        cost: 1,
        after: "s0",
    };
    right[0].cell = Step {
        answer: Null,
        cost: 1,
        after: "t0",
    };
    right[1].cell = right[0].cell; // A right-only input adds no obligation.
    // An unreachable positive-debt loop is outside the relation.
    left[SECOND].cell = Step {
        answer: Null,
        cost: 1,
        after: "s1",
    };
    right[SECOND].cell = Step {
        answer: Null,
        cost: 2,
        after: "t1",
    };
    let g = Statement {
        credit: 0,
        ..goal(&left, &right)
    };
    assert_eq!(replay(g, g, &proof).unwrap().transitions(), 1);
    let mut extra = bounds([0; 5]);
    assert_eq!(
        replay(g, g, &extra[..2]).unwrap_err(),
        Insufficient { pair: 1, input: 1 }
    );
    extra[1].pair = ["s1", "tx"];
    assert_eq!(replay(g, g, &extra[..2]).unwrap_err(), UnknownPair(1));
    let mut other = right;
    other[SECOND].cell = Step {
        answer: Null,
        cost: 1,
        after: "t1",
    };
    let sent = Statement {
        tables: model(&left, &other),
        ..g
    };
    assert!(matches!(
        replay(g, sent, &proof),
        Err(Tables(TableFailure::Rows(_)))
    ));
    for i in 0..2 {
        let mut open = g;
        open.coverage[i] = Coverage::Open;
        assert_eq!(replay(open, open, &proof).unwrap_err(), OpenInventory);
        assert_eq!(replay(g, open, &proof).unwrap_err(), OpenInventory);
    }
    for sent in [
        Statement {
            revision: "observations/v2",
            ..g
        },
        Statement {
            source_manifest_sha256: [18; 32],
            ..g
        },
    ] {
        assert_eq!(replay(g, sent, &proof).unwrap_err(), ScopeMismatch);
    }
    left[0].cell = Absent;
    let vacuous = goal(&left, &right);
    assert_eq!(replay(vacuous, vacuous, &proof).unwrap_err(), NoInitialStep);
}

#[test]
fn exact_boundary_inequalities_do_not_wrap_or_saturate() {
    let (mut left, mut right) = fixture();
    let proof = [Bound {
        pair: ["s0", "t0"],
        minimum: u64::MAX,
    }];
    left[0].cell = Step {
        answer: Null,
        cost: u64::MAX,
        after: "s0",
    };
    right[0].cell = Step {
        answer: Null,
        cost: 0,
        after: "t0",
    };
    let g = Statement {
        credit: u64::MAX,
        ..goal(&left, &right)
    };
    assert_eq!(
        replay(g, g, &proof).unwrap().first().residual,
        2 * u128::from(u64::MAX)
    );
    left[0].cell = Step {
        answer: Null,
        cost: 0,
        after: "s0",
    };
    right[0].cell = Step {
        answer: Null,
        cost: 1,
        after: "t0",
    };
    let g = Statement {
        credit: u64::MAX,
        ..goal(&left, &right)
    };
    assert_eq!(
        replay(g, g, &proof).unwrap_err(),
        Insufficient { pair: 0, input: 0 }
    );
}
