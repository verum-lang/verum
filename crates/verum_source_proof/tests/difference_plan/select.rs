//! Fixed mathematical Int inputs. Only the result <= remaining component.
use super::{
    BoundPlan, BranchError, Case, Cycle, F, MISMATCH, Model, PacketError, Query, R, ReplayError,
    Role, SOURCE, Sat, Unsat, build_integer, issue,
};
use verum_proof::{
    difference::Failure,
    difference_branch::{
        Atom::{Eq, Le, Lt},
        Term::{Int, Var},
    },
};

#[test]
fn selected_branch_and_its_guard_are_part_of_each_violation_request() {
    const LIMIT: Query<'static> = Query::Violation {
        slot: 2,
        component: 0,
    };
    let zero = SOURCE.replace("{ 1 }", "{ if remaining > 0 { 1 } else { 0 } }");
    let ttl = SOURCE.replace("{ 1 }", "{ if remaining > 0 { 1 } else { ttl } }");
    for (source, alternative, otherwise) in [(&zero, &ttl, Int(0)), (&ttl, &zero, Var(0))] {
        let approved = build_integer(source, "cap").unwrap();
        let offered = build_integer(source, "cap").unwrap();
        for remaining in [0, 2] {
            let args = [2, remaining];
            let bound = BoundPlan::bind(source, &approved, &offered, &args).unwrap();
            let (value, fact) = if remaining == 0 {
                (otherwise, Le(Var(1), Int(0)))
            } else {
                (Int(1), Lt(Int(0), Var(1)))
            };
            bound
                .with_request(LIMIT, |q| {
                    assert_eq!(q.rows.len(), 7);
                    assert!(q.rows.iter().all(|r| r.role == Role::Fixed));
                    assert_eq!(q.rows[4].label, "body");
                    assert_eq!(q.rows[4].any, &[Eq(Var(2), value)]);
                    assert_eq!(q.rows[5].label, "body:condition");
                    assert_eq!(q.rows[5].any, &[fact]);
                    assert_eq!(q.rows[6].any, &[Lt(Var(1), Var(2))]);
                })
                .unwrap();

            // At zero, returning ttl violates the cap. All other cases
            // yield the negative cycle 0 -> result -> remaining -> 0.
            let (proof, expected) = if value == Var(0) {
                (Model(&[2, 0, 2]), Sat)
            } else {
                (Cycle(&[F(4), F(6), R(1)]), Unsat)
            };
            let cases = [Case {
                index: 0,
                evidence: proof,
            }];
            let packet = issue(source, &args, LIMIT, &cases);
            assert_eq!(bound.replay(LIMIT, &packet), Ok(expected));
            if remaining == 2 {
                // Identical active branch and proof, different unselected branch.
                let other = issue(alternative, &args, LIMIT, &cases);
                assert_eq!(bound.replay(LIMIT, &other), Err(MISMATCH));
            } else {
                // Choose the other arm's result at the same actual arguments.
                let bad = [2, 0, if value == Var(0) { 0 } else { 2 }];
                let wrong = issue(
                    source,
                    &args,
                    LIMIT,
                    &[Case {
                        index: 0,
                        evidence: Model(&bad),
                    }],
                );
                assert_eq!(
                    bound.replay(LIMIT, &wrong),
                    Err(ReplayError::Packet(PacketError::Replay(
                        BranchError::Branch(0, Failure::FalseRow(4))
                    )))
                );
            }
        }
    }
}
