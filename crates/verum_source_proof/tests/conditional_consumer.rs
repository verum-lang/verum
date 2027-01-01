//! Independent receiver. Equal declarations except for their names, duplicate
//! premises and two distinct occurrences of the same violated comparison.
use verum_common::List;
use verum_source_proof::{
    guard_intent::plan::{
        coverage::{
            Approved,
            Client::ConditionalAll,
            violation::{Failure as TerminalError, State},
        },
        difference::{
            affine::{
                Failure,
                conditional::{
                    Rejection,
                    Scope::All,
                    Split, Submission,
                    violation::wire::{self, line},
                },
            },
            symbolic::Arm::{Else, Then},
        },
        file::{
            FilePlan,
            Scope::{Only, WholeFile},
        },
    },
    sha256,
};

#[test]
fn same_formula_same_inputs_distinct_occurrence_and_terminal() {
    let first = r#"@verify(formal)
fn first_copy(enabled: Bool, x: Int) -> Int
    requires x >= 0
    requires x >= 0
    ensures x >= 0 && result > 0
    ensures result > 0
{ if enabled { x + x } else { x + x } }
"#;
    let src = format!("{first}{}", first.replace("first_copy", "second_copy"));
    let file = FilePlan::prepare(&src, WholeFile).unwrap();
    let owner = Approved::whole(&src, &sha256(&line(&file).unwrap())).unwrap();
    let review = owner
        .prepare(&[
            ("first_copy", ConditionalAll),
            ("second_copy", ConditionalAll),
        ])
        .unwrap();

    let single = FilePlan::prepare(&src, Only(&["second_copy"])).unwrap();
    let selection = single.selections().next().unwrap();
    let plan = selection.plan();
    let ids = &plan.input_domain.premise_ids;
    assert_ne!(ids[0], ids[1]);
    assert_ne!(ids[0], file.plans()[0].input_domain.premise_ids[0]);
    assert_eq!(
        plan.context.requires[0].postfix,
        plan.ensures[0].conjuncts[0].formula.postfix
    );
    let split = Split::from_selection(selection, All).unwrap();
    let rows: Box<[_]> = split
        .obligations()
        .map(|(selector, _)| Submission {
            selector,
            domain: b"",
            arms: &[],
        })
        .collect();
    // Locate the gap before opening any domain, including a malformed one.
    assert_eq!(
        split.replay(&rows[1..]),
        Err(Rejection {
            ordinal: 0,
            query: None,
            error: Failure::Missing
        })
    );
    let mut foreign = rows[1];
    foreign.selector = review.targets().next().unwrap().selectors[1];
    assert_eq!(
        split.replay(&[rows[0], foreign]),
        Err(Rejection {
            ordinal: 1,
            query: None,
            error: Failure::TraceMismatch
        })
    );

    // The separate terminal witness addresses exactly one violated postcondition.
    // It cannot attest to replay of the other five components.
    let goal = split
        .violation(2, Then)
        .unwrap()
        .statement(&sha256(&line(plan).unwrap()))
        .unwrap()
        .into_bytes();
    let pin = sha256(&goal);
    for (stream, local, arm) in [(0, 2, Then), (1, 1, Then), (1, 2, Else)] {
        assert!(matches!(
            review
                .violation(stream, local, arm)
                .unwrap()
                .bind(&goal, &pin),
            Err(TerminalError::Wire(wire::Failure::GoalMismatch))
        ));
    }
    let bound = review
        .violation(1, 2, Then)
        .unwrap()
        .bind(&goal, &pin)
        .unwrap();
    let packet = line(&wire::Packet {
        goal_sha256: pin.as_str().into(),
        inputs: List::from(&[1_i64, 0][..]),
        result: "0".into(),
    })
    .unwrap();
    let terminal = bound.replay(&packet).unwrap();
    assert_eq!(
        terminal.counterexample().witness().goal.selector,
        rows[2].selector
    );
    assert_eq!(terminal.components().len(), 6);
    for (i, c) in terminal.components().iter().enumerate() {
        assert_eq!(
            (c.file_ordinal, c.stream, c.local_ordinal),
            (i, i / 3, i % 3)
        );
        assert_eq!(
            c.state,
            if i == 5 {
                State::Counterexample
            } else {
                State::Unchecked
            }
        );
    }
}
