//! The original occurrence labels remain unique. Distinct rows can form a
//! single removable group only if the reviewer explicitly approves that map.
use super::{CONFLICT, request, rows};
use verum_proof::clause_intent::Token::{Add, Eq, Int, Le, Var};
use verum_proof::difference::{
    Failure, Request, Role, Row,
    minimum::{Bound, Error, Scope, replay},
};

const GROUPS: [Option<usize>; 9] = [
    None,
    None,
    None,
    None,
    None,
    Some(5),
    Some(6),
    Some(7),
    Some(8),
];
const A: &[i64] = &[0, -2, -1, 1, -19];
const B: &[i64] = &[0, 1, -1, 1, -19];

// Called from the independently pinned fixture. The sender maps its own rows.
pub(super) fn reviewed(expected: Request<'_>, candidate: Request<'_>, models: &[&[i64]]) {
    let submitted: Box<[_]> = candidate
        .rows
        .iter()
        .enumerate()
        .map(|(i, row)| (row.role != Role::Fixed).then_some(i))
        .collect();
    let left = Scope {
        statement: expected,
        groups: &GROUPS,
    };
    let right = Scope {
        statement: candidate,
        groups: &submitted,
    };
    assert_eq!(
        replay(left, right, &CONFLICT, models),
        Ok(Bound::Minimum { size: 2 })
    );
}

#[test]
fn merged_groups_change_the_minimum_only_with_independent_approval() {
    let input = rows(3);
    let statement = request(&input);
    let exact = Scope {
        statement,
        groups: &GROUPS,
    };
    let mut groups = GROUPS;
    groups[6] = Some(5);
    let merged = Scope {
        statement,
        groups: &groups,
    };
    assert_eq!(
        replay(exact, merged, &CONFLICT, &[A, B]),
        Err(Error::WrongGroups)
    );
    assert_eq!(
        replay(merged, merged, &CONFLICT, &[A, B]),
        Err(Error::Overlap {
            first: 0,
            second: 1,
            group: 5
        })
    );
    // Both group members fail in this assignment. That still counts once.
    assert_eq!(
        replay(merged, merged, &CONFLICT, &[&[0, 0, -1, 1, -19]]),
        Ok(Bound::Minimum { size: 1 })
    );
    groups[7] = Some(5); // cannot mix enabled and disabled rows
    let mixed = Scope {
        statement,
        groups: &groups,
    };
    assert_eq!(
        replay(mixed, mixed, &CONFLICT, &[A]),
        Err(Error::InvalidGroup(7))
    );
}

#[test]
fn incomplete_evidence_is_unknown_and_foreign_or_reused_models_are_not_counted() {
    let input = rows(3);
    let scope = Scope {
        statement: request(&input),
        groups: &GROUPS,
    };
    assert_eq!(
        replay(scope, scope, &CONFLICT, &[A]),
        Ok(Bound::Unknown { lower: 1, upper: 2 })
    );
    assert_eq!(
        replay(scope, scope, &CONFLICT, &[A, A]),
        Err(Error::Overlap {
            first: 0,
            second: 1,
            group: 5
        })
    );
    assert_eq!(
        replay(scope, scope, &CONFLICT, &[A, &[0, 2, -1, 1, -19]]),
        Err(Error::FalseBackground { model: 1, row: 1 })
    );
    assert_eq!(
        replay(scope, scope, &CONFLICT, &[&A[..4]]),
        Err(Error::Replay(Failure::IncompleteModel))
    );
    assert_eq!(
        replay(scope, scope, &CONFLICT[..3], &[A, B]),
        Err(Error::Replay(Failure::BrokenCycle))
    );
    let mut shifted = input;
    shifted[8].formula = &[Var(4), Var(3), Int(-19), Add, Eq];
    let changed = Scope {
        statement: request(&shifted),
        groups: &GROUPS,
    };
    assert_eq!(
        replay(scope, changed, &CONFLICT, &[A, B]),
        Err(Error::Replay(Failure::WrongInput))
    );
}

#[test]
fn disabled_groups_remain_competitors_and_model_work_is_bounded() {
    // Both assignments violate this disabled alternative. Ignoring it would
    // spuriously make their failure sets disjoint.
    let mut input = [Row {
        label: "floor",
        role: Role::Disabled,
        formula: &[Int(0), Var(2), Le],
    }; 10];
    input[..9].copy_from_slice(&rows(3));
    let mut groups = [Some(9); 10];
    groups[..9].copy_from_slice(&GROUPS);
    let scope = Scope {
        statement: request(&input),
        groups: &groups,
    };
    assert_eq!(
        replay(scope, scope, &CONFLICT, &[A, B]),
        Err(Error::Overlap {
            first: 0,
            second: 1,
            group: 9
        })
    );
    let limit = verum_proof::admission::MAX_NODES / (1 + input.len() + A.len()) + 1;
    let repeated: Box<[_]> = std::iter::repeat_n(A, limit).collect();
    assert_eq!(
        replay(scope, scope, &CONFLICT, &repeated),
        Err(Error::Replay(Failure::ResourceExhausted))
    );
}

#[test]
fn minimum_and_unknown_are_independent_of_full_premise_consistency() {
    use super::{Cycle, F, Model, R, Sat, Unsat, replay as check};
    let mut groups = [Some(9); 10];
    groups[..9].copy_from_slice(&GROUPS);
    for end in [-16, -15] {
        // The same two enabled labels and the same conflict in both cases.
        let extra = [Var(4), Int(end), Eq];
        let mut all = [Row {
            label: "E5",
            role: Role::Disabled,
            formula: &extra,
        }; 10];
        all[..9].copy_from_slice(&rows(3));
        let scope = Scope {
            statement: request(&all),
            groups: &groups,
        };
        assert_eq!(
            replay(scope, scope, &CONFLICT, &[A]),
            Ok(Bound::Unknown { lower: 1, upper: 2 })
        );
        // A violates E1 and E5. This model violates E2 and E4.
        let second = [0, 1, -1, 1, end];
        assert_eq!(
            replay(scope, scope, &CONFLICT, &[A, &second]),
            Ok(Bound::Minimum { size: 2 })
        );

        // Remove just the denial B1..B4. Restore ALL original equations,
        // even those outside the candidate core. E5 alone flips this check.
        let mut full = [all[0], all[5], all[6], all[7], all[8], all[9]];
        for row in &mut full[1..] {
            row.role = Role::Enabled;
        }
        let premises = request(&full);
        let witness = Model(&[0, 1, 2, 4, -16]);
        let cycle = Cycle(&[F(0), F(1), F(2), F(3), F(4), R(5)]);
        if end == -16 {
            assert_eq!(check(premises, premises, witness), Ok(Sat));
            assert_eq!(
                check(premises, premises, cycle),
                Err(Failure::NonnegativeCycle)
            );
        } else {
            assert_eq!(
                check(premises, premises, witness),
                Err(Failure::FalseRow(5))
            );
            // Refuting a single assignment is insufficient. The closed
            // cycle weighs 0 + 1 + 1 + 2 - 20 + 15 = -1.
            assert_eq!(check(premises, premises, cycle), Ok(Unsat));
            let missing = request(&full[..5]);
            assert_eq!(check(premises, missing, witness), Err(Failure::WrongInput));
        }
    }
}
