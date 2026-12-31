//! Independent certificates for the Bool body under mathematical Int.
//! The caller supplies all branches, including those after a counterexample.
use super::{BODY, NAME, SOURCE};
use verum_proof::{
    difference::{
        Evidence::{self, Cycle, Model},
        Failure,
        Step::{Forward as F, Reverse as R},
    },
    difference_branch::{
        Atom::{Eq, Le, Lt, Ne},
        Case, Error as Branch,
        Term::{Int, Var},
    },
    difference_branch_load::{self as wire, Error as Wire},
};
use verum_source_proof::guard_intent::{
    Error,
    plan::{
        difference::{
            ReplayError,
            symbolic::{
                Arm::{Else, Then},
                Complete, CompleteError, CompleteOutcome,
                Query::{self, Domain, Violation},
                Selector, Submission,
            },
        },
        file::{FilePlan, Scope},
    },
};

type Packet = Box<[u8]>;
fn issue(all: &Complete<'_>, key: Selector<'_>, query: Query, proofs: &[Evidence<'_>]) -> Packet {
    let cases: Box<[_]> = proofs
        .iter()
        .enumerate()
        .map(|(index, &evidence)| Case { index, evidence })
        .collect();
    all.with_request(key, query, |req| {
        serde_json::to_vec(&wire::packet(req, &cases))
            .unwrap()
            .into_boxed_slice()
    })
    .unwrap()
}

#[test]
fn full_guard_and_two_fence_counterexamples() {
    let strengthened = require_grant(SOURCE);
    let removed = SOURCE.replacen(
        " && cur_fence == req_fence && now < expires_at",
        " && now < expires_at",
        1,
    );
    for (source, weak, grant) in [
        (SOURCE, false, false),
        (removed.as_str(), true, false),
        (strengthened.as_str(), false, true),
    ] {
        let file = FilePlan::prepare(source, Scope::Only(&[NAME])).unwrap();
        let selection = file.selections().next().unwrap();
        assert!(matches!(
            Complete::from_selection(selection),
            Err(Error::Unsupported)
        ));
        let all = Complete::guard_from_selection(selection).unwrap();
        let keys: Box<[_]> = all.selectors().collect();
        assert_eq!(keys.len(), if grant { 4 } else { 3 });
        assert_eq!(all.arms(), &[Then, Else]);

        all.with_request(keys[0], Domain, |q| {
            assert_eq!(q.rows.len(), 8);
            assert_eq!(q.rows[2].any, &[Le(Int(0), Var(7))]);
            assert_eq!(q.rows[3].any, &[Le(Var(7), Int(1))]);
            for (row, index) in q.rows[4..].iter().zip([2, 5, 6, 3]) {
                assert_eq!(row.any, &[Le(Int(0), Var(index))]);
            }
        })
        .unwrap();
        let time = if weak { 11 } else { 12 };
        let premise = time + 1;
        all.with_request(keys[0], Violation(Then), |q| {
            assert_eq!(q.rows[8].any, &[Eq(Var(7), Int(1))]);
            assert_eq!(q.rows[time].any, &[Lt(Var(6), Var(3))]);
            assert_eq!(q.rows[premise].any, &[Ne(Var(5), Var(2))]);
            assert_eq!(q.rows[premise + 1].any, &[Lt(Int(0), Var(7))]);
        })
        .unwrap();
        // The result bit in Domain is independent of the body.
        let domains: [Packet; 3] = std::array::from_fn(|i| {
            issue(&all, keys[i], Domain, &[Model(&[1, 7, 1, 10, 7, 1, 9, 0])])
        });
        let yes = [
            if weak {
                issue(
                    &all,
                    keys[0],
                    Violation(Then),
                    &[
                        Model(&[1, 7, 1, 10, 7, 0, 9, 1]),
                        Model(&[1, 7, 1, 10, 7, 2, 9, 1]),
                    ],
                )
            } else {
                issue(
                    &all,
                    keys[0],
                    Violation(Then),
                    &[Cycle(&[F(11), F(13)]), Cycle(&[R(11), F(13)])],
                )
            },
            issue(
                &all,
                keys[1],
                Violation(Then),
                &[Cycle(&[F(time), F(premise)])],
            ),
            issue(
                &all,
                keys[2],
                Violation(Then),
                &[
                    Cycle(&[F(9), F(premise)]),
                    Cycle(&[F(10), F(premise)]),
                    Cycle(&[R(10), F(premise)]),
                ],
            ),
        ];
        // Else sets the result to 0. Every denial requires a true result.
        // The guard complement has two alternatives for each disequality.
        let cycles = [Cycle(&[F(8), F(11)]); 18];
        let width = if weak { 4 } else { 6 };
        let no: [Packet; 3] = std::array::from_fn(|i| {
            issue(
                &all,
                keys[i],
                Violation(Else),
                &cycles[..width * [2, 1, 3][i]],
            )
        });
        let arms: [[&[u8]; 2]; 3] = std::array::from_fn(|i| [yes[i].as_ref(), no[i].as_ref()]);
        let sent: [Submission<'_>; 3] = std::array::from_fn(|i| Submission {
            selector: keys[i],
            domain: &domains[i],
            violations: &arms[i],
        });
        if grant {
            check_grant(&all, keys[3], sent);
            continue;
        }
        let expected = if weak {
            CompleteOutcome::Counterexample {
                slot: 0,
                component: 0,
                arm: Then,
            }
        } else {
            CompleteOutcome::NoViolationInDomain
        };
        assert_eq!(all.replay(&sent), Ok(expected));

        let mut missing = sent;
        missing[2].violations = &arms[2][..1];
        assert_eq!(
            all.replay(&missing),
            Err(CompleteError::Component {
                ordinal: 2,
                error: ReplayError::Projection(Error::Missing),
            })
        );
        let bad = issue(&all, keys[0], Domain, &[Model(&[1, 7, 1, 10, 7, 1, 9, 2])]);
        let mut forged = sent;
        forged[0].domain = &bad;
        assert_eq!(
            all.replay(&forged),
            Err(CompleteError::Component {
                ordinal: 0,
                error: ReplayError::Packet(Wire::Replay(Branch::Branch(0, Failure::FalseRow(3)))),
            })
        );
    }
}

#[test]
fn self_order_is_empty_and_mixed_connectives_are_unsupported() {
    let empty = SOURCE.replacen(
        "cur_fence >= 0 && req_fence >= 0",
        "now < now && req_fence >= 0",
        1,
    );
    let file = FilePlan::prepare(&empty, Scope::Only(&[NAME])).unwrap();
    let all = Complete::guard_from_selection(file.selections().next().unwrap()).unwrap();
    let packets: Box<[_]> = all
        .selectors()
        .map(|key| issue(&all, key, Domain, &[Cycle(&[F(4)])]))
        .collect();
    let sent: Box<[_]> = all
        .selectors()
        .zip(packets.iter())
        .map(|(selector, domain)| Submission {
            selector,
            domain,
            violations: &[],
        })
        .collect();
    assert_eq!(all.replay(&sent), Ok(CompleteOutcome::EmptyDomain));

    let mixed = SOURCE.replacen(
        BODY,
        "has_holder && (holder_id == req_owner || now < expires_at)",
        1,
    );
    let file = FilePlan::prepare(&mixed, Scope::Only(&[NAME])).unwrap();
    assert!(matches!(
        Complete::guard_from_selection(file.selections().next().unwrap()),
        Err(Error::Unsupported)
    ));
}

#[test]
fn constant_refusal_meets_only_the_three_negative_conditions() {
    let refusal = SOURCE.replacen(BODY, "false", 1);
    let strengthened = require_grant(&refusal);
    let allowed = Model(&[1, 7, 1, 10, 7, 1, 9, 0]);
    for (source, count) in [(refusal.as_str(), 3), (strengthened.as_str(), 4)] {
        let file = FilePlan::prepare(source, Scope::Only(&[NAME])).unwrap();
        let all = Complete::guard_from_selection(file.selections().next().unwrap()).unwrap();
        assert_eq!(all.selectors().len(), count);
        let packets: Box<[_]> = all
            .selectors()
            .enumerate()
            .map(|(i, key)| {
                // Then requires 0 < 0. Else can violate only the new direction.
                let width = [2, 1, 3, 1][i];
                let no = if i == 3 {
                    issue(&all, key, Violation(Else), &[allowed])
                } else {
                    issue(
                        &all,
                        key,
                        Violation(Else),
                        &[Cycle(&[F(8), F(11)]); 3][..width],
                    )
                };
                [
                    issue(&all, key, Domain, &[allowed]),
                    issue(&all, key, Violation(Then), &[Cycle(&[F(9)]); 3][..width]),
                    no,
                ]
            })
            .collect();
        let arms: Box<[_]> = packets
            .iter()
            .map(|p| [p[1].as_ref(), p[2].as_ref()])
            .collect();
        let sent: Box<[_]> = all
            .selectors()
            .enumerate()
            .map(|(i, selector)| Submission {
                selector,
                domain: &packets[i][0],
                violations: &arms[i],
            })
            .collect();
        let expected = if count == 3 {
            CompleteOutcome::NoViolationInDomain
        } else {
            CompleteOutcome::Counterexample {
                slot: 2,
                component: 1,
                arm: Else,
            }
        };
        assert_eq!(all.replay(&sent), Ok(expected));
    }
}

// State the policy separately from the submitted body. The request comes
// first in each equality, as in the external direction control.
fn require_grant(source: &str) -> verum_common::Text {
    let grant = "has_holder && req_owner == holder_id && req_fence == cur_fence && now < expires_at";
    source
        .replacen(
            super::DENIAL,
            &format!("({}) && (({grant}) -> result)", super::DENIAL),
            1,
        )
        .into()
}

fn check_grant(all: &Complete<'_>, key: Selector<'_>, denials: [Submission<'_>; 3]) {
    assert_eq!((key.slot, key.component), (2, 1));
    assert_eq!(
        all.replay(&denials),
        Err(CompleteError::Count {
            expected: 4,
            received: 3,
        })
    );
    let domain = issue(all, key, Domain, &[Model(&[1, 7, 1, 10, 7, 1, 9, 0])]);
    // Then gives result = 1, but violating this direction needs result <= 0.
    let yes = issue(all, key, Violation(Then), &[Cycle(&[R(8), F(17)])]);
    // Each way of falsifying the guard contradicts its corresponding
    // premise. Equalities consume two ordered alternatives each.
    let cycles = [
        Cycle(&[F(10), F(9)]),
        Cycle(&[F(11), F(9)]),
        Cycle(&[R(11), F(9)]),
        Cycle(&[F(12), F(9)]),
        Cycle(&[R(12), F(9)]),
        Cycle(&[F(13), F(9)]),
    ];
    let no = issue(all, key, Violation(Else), &cycles);
    let arms = [yes.as_ref(), no.as_ref()];
    let grant = Submission {
        selector: key,
        domain: &domain,
        violations: &arms,
    };
    let [a, b, c] = denials;
    let mut sent = [a, b, c, grant];
    assert_eq!(all.replay(&sent), Ok(CompleteOutcome::NoViolationInDomain));
    sent[3].domain = c.domain;
    assert_eq!(
        all.replay(&sent),
        Err(CompleteError::Component {
            ordinal: 3,
            error: ReplayError::Packet(Wire::WrongInputOrEncoding),
        })
    );
    let truncated = issue(all, key, Violation(Else), &cycles[..5]);
    let incomplete = [yes.as_ref(), truncated.as_ref()];
    sent[3] = Submission {
        violations: &incomplete,
        ..grant
    };
    assert_eq!(
        all.replay(&sent),
        Err(CompleteError::Component {
            ordinal: 3,
            error: ReplayError::Packet(Wire::Replay(Branch::Coverage)),
        })
    );
}
