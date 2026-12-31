//! Directed plan checks over the same four-input forty-cell fixture. The
//! positional predicates below are explicit reviewer conditions on this finite
//! plan; no extraction of the original quantified Horn rules is assumed.
use super::{fixture, model, request};
use verum_proof::{
    admission::MAX_NODES,
    clause_intent::{Token::Flag, admit},
    ground::{
        Fact, Path, Reason, Site, Step,
        Value::{self, Input, Int, Nat, Reply, State},
    },
    horn_credit::{
        Claim::{self, *},
        Failure, Operation, Plan, prepare,
    },
    transition_table::{Answer, Cell},
};

const OPS: [Operation<'static>; 4] = [
    Operation {
        input: 0,
        condition: Some(&[Flag(0)]),
    },
    Operation {
        input: 1,
        condition: Some(&[Flag(1)]),
    },
    Operation {
        input: 2,
        condition: None,
    },
    Operation {
        input: 3,
        condition: None,
    },
];
fn policy(credit: i64, claim: Claim, end: u16, debt: i64) -> Plan<'static> {
    Plan {
        operations: &OPS,
        flags: &[("a", true), ("b", true)],
        initial: [0, 0],
        credit,
        claim,
        end: [end, end],
        debt,
    }
}

// Independent trace values. The adapter must never infer the expected goal
// from the last entry. The second answer is an observed null.
const ROWS: [[Value; 9]; 4] = [
    [
        State(0),
        State(0),
        State(1),
        State(1),
        Int(0),
        Input(0),
        Reply(0),
        Nat(1),
        Nat(2),
    ],
    [
        State(1),
        State(1),
        State(2),
        State(2),
        Int(1),
        Input(1),
        Reply(1),
        Nat(1),
        Nat(2),
    ],
    [
        State(2),
        State(2),
        State(3),
        State(3),
        Int(2),
        Input(2),
        Reply(0),
        Nat(1),
        Nat(3),
    ],
    [
        State(3),
        State(3),
        State(4),
        State(4),
        Int(4),
        Input(3),
        Reply(0),
        Nat(20),
        Nat(0),
    ],
];
const DEBTS: [i64; 5] = [0, 1, 2, 4, -16];

fn run(
    plan: Plan<'_>,
    n: usize,
    rows: &[[Value; 9]; 4],
    debts: [i64; 5],
) -> Result<Claim, Failure> {
    let (left, right) = fixture();
    let (offered_left, offered_right) = fixture();
    let approved = prepare(plan)?;
    let offered = prepare(plan)?;
    let matched = admit(
        request(approved.program(), model(&left, &right)),
        request(offered.program(), model(&offered_left, &offered_right)),
    )
    .unwrap();
    let results: [[_; 4]; 5] = std::array::from_fn(|i| {
        [
            State(i as u16),
            State(i as u16),
            Int(debts[i]),
            Int(plan.credit),
        ]
    });
    let steps: [Step<'_>; 5] = std::array::from_fn(|i| Step {
        clause: i,
        substitution: if i == 0 { &[] } else { &rows[i - 1] },
        from: i.checked_sub(1),
        result: Fact {
            relation: i as u16,
            args: &results[i],
        },
    });
    approved.replay(
        &matched,
        Path {
            input_digest: *matched.input_digest().unwrap().as_bytes(),
            steps: &steps[..=n],
        },
    )
}

fn why(plan: Plan<'_>, n: usize) -> (Site, Reason) {
    let Err(Failure::Replay(err)) = run(plan, n, &ROWS, DEBTS) else {
        panic!("expected rejected proof");
    };
    (err.site, err.reason)
}

#[test]
fn first_excess_is_not_ordinary_reach_and_late_refund_does_not_repair_the_prefix() {
    for (plan, n) in [
        (policy(1, FirstOver(2), 2, 2), 2),
        (policy(1, Reach(3), 3, 4), 3),
        (policy(1, Reach(4), 4, -16), 4),
        (policy(3, FirstOver(3), 3, 4), 3),
        (policy(4, WithinPlan, 4, -16), 4),
    ] {
        assert_eq!(run(plan, n, &ROWS, DEBTS), Ok(plan.claim));
    }
    let early = (Site::Premise(2, 5), Reason::FalsePremise);
    assert_eq!(why(policy(1, FirstOver(3), 3, 4), 3), early);
    assert_eq!(why(policy(1, WithinPlan, 4, -16), 4), early);
    assert_eq!(why(policy(2, FirstOver(2), 2, 2), 2), early);
    assert_eq!(
        why(policy(1, FirstOver(2), 2, 2), 1),
        (Site::Goal, Reason::WrongAlarm)
    );
    assert_eq!(
        why(policy(1, FirstOver(2), 2, 2), 3),
        (Site::Goal, Reason::WrongAlarm)
    );
    assert_eq!(
        why(policy(1, Reach(3), 3, 2), 3),
        (Site::Goal, Reason::WrongAlarm)
    );
}

#[test]
fn substitutions_and_independent_conditions_are_binding() {
    let plan = policy(1, FirstOver(2), 2, 2);
    for (flags, step) in [
        ([("a", false), ("b", true)], 1),
        ([("a", true), ("b", false)], 2),
    ] {
        assert_eq!(
            why(
                Plan {
                    flags: &flags,
                    ..plan
                },
                2
            ),
            (Site::Premise(step, 4), Reason::FalsePremise)
        );
    }
    assert_eq!(
        run(
            Plan {
                initial: [1, 1],
                ..plan
            },
            2,
            &ROWS,
            DEBTS
        ),
        Err(Failure::WrongInitialState)
    );
    for (slot, value, reason) in [
        (4, Int(0), Reason::BrokenLink),
        (5, Input(2), Reason::FalsePremise),
        (6, Reply(0), Reason::FalsePremise),
        (8, Nat(3), Reason::FalsePremise),
    ] {
        let mut bad = ROWS;
        bad[1][slot] = value;
        let Err(Failure::Replay(error)) = run(plan, 2, &bad, DEBTS) else {
            panic!("accepted altered trace")
        };
        assert_eq!(error.reason, reason);
    }
    let mut forged = DEBTS;
    forged[2] = 1;
    assert!(
        matches!(run(plan,2,&ROWS,forged),Err(Failure::Replay(e)) if e.reason==Reason::WrongHead)
    );
}

#[test]
fn even_the_unexecuted_suffix_and_both_full_tables_are_pinned() {
    let plan = policy(1, FirstOver(2), 2, 2);
    let receiver = prepare(plan).unwrap();
    let sender = prepare(plan).unwrap();
    let (left, right) = fixture();
    let expected = request(receiver.program(), model(&left, &right));
    let mut suffix = OPS;
    suffix.swap(2, 3);
    let changed = prepare(Plan {
        operations: &suffix,
        ..plan
    })
    .unwrap();
    assert!(admit(expected, request(changed.program(), model(&left, &right))).is_err());
    let mut higher = right;
    higher[15].cell = Cell::Step {
        answer: Answer::Symbol("valid"),
        cost: 1,
        after: "t4",
    };
    assert!(admit(expected, request(sender.program(), model(&left, &higher))).is_err());
    assert!(
        admit(
            expected,
            request(sender.program(), model(&left, &right[..19]))
        )
        .is_err()
    );
    assert!(
        admit(
            expected,
            request(sender.program(), model(&left[..19], &right))
        )
        .is_err()
    );

    let matched = admit(expected, request(sender.program(), model(&left, &right))).unwrap();
    let empty = Path {
        input_digest: *matched.input_digest().unwrap().as_bytes(),
        steps: &[],
    };
    assert_eq!(
        changed.replay(&matched, empty),
        Err(Failure::DifferentProgram)
    );
    let ordinary = prepare(policy(1, Reach(2), 2, 2)).unwrap();
    assert_eq!(
        ordinary.replay(&matched, empty),
        Err(Failure::DifferentProgram)
    );
    let many = vec![
        Step {
            clause: 0,
            substitution: &[],
            from: None,
            result: Fact {
                relation: 0,
                args: &[]
            }
        };
        MAX_NODES + 1
    ];
    let err = receiver
        .replay(
            &matched,
            Path {
                steps: &many,
                ..empty
            },
        )
        .unwrap_err();
    assert!(matches!(err,Failure::Replay(e) if e.reason==Reason::ResourceExhausted));
    let too_many = vec![OPS[0]; MAX_NODES];
    assert_eq!(
        prepare(Plan {
            operations: &too_many,
            ..plan
        })
        .unwrap_err(),
        Failure::ResourceExhausted
    );
}
