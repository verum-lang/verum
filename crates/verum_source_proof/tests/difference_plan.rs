//! Deliberately small independent fixture. These are signed assignments,
//! not claims about the executable implementation of an Int operation.
use verum_proof::{
    difference::{
        Conclusion::{Sat, Unsat},
        Evidence::{Cycle, Model},
        Role,
        Step::{Forward as F, Reverse as R},
    },
    difference_branch::{Case, Error as BranchError},
    difference_branch_load::{self as wire, Error as PacketError},
};
use verum_source_proof::guard_intent::{
    Error,
    plan::{
        IntOp, Op, build_integer,
        difference::{BoundPlan, Query, ReplayError},
    },
};

#[path = "difference_plan/complete.rs"]
mod complete;
#[path = "difference_plan/coverage.rs"]
mod coverage;
#[path = "difference_plan/domain.rs"]
mod domain;
#[path = "difference_plan/early.rs"]
mod early;
#[path = "difference_plan/physical.rs"]
mod physical;
#[path = "difference_plan/select.rs"]
mod select;
#[path = "difference_plan/symbolic.rs"]
mod symbolic;

const SOURCE: &str = r#"@verify(formal)
fn cap(ttl: Int, remaining: Int) -> Int
requires ttl > 0 && remaining >= 0
ensures result <= ttl
ensures result == ttl || result == remaining
ensures result <= remaining
{ 1 }"#;
const TARGET: Query<'static> = Query::Violation {
    slot: 1,
    component: 0,
};

const MISMATCH: ReplayError = ReplayError::Packet(PacketError::WrongInputOrEncoding);

// Sender-side construction uses neither the receiver's BoundPlan nor
// its request. Only the compact serialized packet is transferred.
fn issue(source: &str, args: &[i64], query: Query<'_>, cases: &[Case<'_>]) -> Box<[u8]> {
    let plan = build_integer(source, "cap").unwrap();
    let sender = BoundPlan::bind(source, &plan, &plan, args).unwrap();
    sender
        .with_request(query, |candidate| {
            serde_json::to_vec(&wire::packet(candidate, cases))
                .unwrap()
                .into_boxed_slice()
        })
        .unwrap()
}

#[test]
fn check_a_specific_disjunction_without_assuming_neighboring_postconditions() {
    let plan = build_integer(SOURCE, "cap").unwrap();
    let reply = build_integer(SOURCE, "cap").unwrap();
    let bound = BoundPlan::bind(SOURCE, &plan, &reply, &[2, 2]).unwrap();
    bound
        .with_request(TARGET, |goal| {
            assert_ne!(goal.source_manifest_sha256, [0; 32]);
            assert_eq!(goal.rows.len(), 7);
            assert_eq!(goal.rows[4].label, "body");
            assert!(
                goal.rows[5]
                    .label
                    .contains(plan.ensures[1].conjuncts[0].id.as_str())
            );
            let cases = [
                Case {
                    index: 0,
                    evidence: Model(&[2, 2, 1]),
                },
                Case {
                    index: 1,
                    evidence: Cycle(&[F(4), F(5), R(0)]),
                },
                Case {
                    index: 2,
                    evidence: Cycle(&[F(4), F(6), R(1)]),
                },
                Case {
                    index: 3,
                    evidence: Cycle(&[F(4), F(5), R(0)]),
                },
            ];
            let saved = issue(SOURCE, &[2, 2], TARGET, &cases);
            assert_eq!(bound.replay(TARGET, &saved), Ok(Sat));
            let short = issue(SOURCE, &[2, 2], TARGET, &cases[..3]);
            assert_eq!(
                bound.replay(TARGET, &short),
                Err(ReplayError::Packet(PacketError::Replay(
                    BranchError::Coverage
                )))
            );
            // A second valid row of the same declaration cannot replace the first.
            let shifted = BoundPlan::bind(SOURCE, &plan, &reply, &[30, 2]).unwrap();
            let mut shifted_cases = cases;
            shifted_cases[0].evidence = Model(&[30, 2, 1]);
            let shifted_packet = issue(SOURCE, &[30, 2], TARGET, &shifted_cases);
            assert_eq!(shifted.replay(TARGET, &shifted_packet), Ok(Sat));
            assert_eq!(bound.replay(TARGET, &shifted_packet), Err(MISMATCH));
            assert_eq!(shifted.replay(TARGET, &saved), Err(MISMATCH));
            let mut wrong = cases;
            wrong[0].evidence = Model(&[2, 2, 2]);
            let invalid = issue(SOURCE, &[2, 2], TARGET, &wrong);
            assert_eq!(
                bound.replay(TARGET, &invalid),
                Err(ReplayError::Packet(PacketError::Replay(
                    BranchError::Branch(0, verum_proof::difference::Failure::FalseRow(4))
                )))
            );
            let other_source = SOURCE.replace("== ttl", "== 1");
            let other = build_integer(&other_source, "cap").unwrap();
            assert_eq!(plan.input_domain, other.input_domain);
            let revised = BoundPlan::bind(&other_source, &other, &other, &[2, 2]).unwrap();
            revised
                .with_request(TARGET, |changed| {
                    assert_ne!(goal.source_manifest_sha256, changed.source_manifest_sha256);
                    assert_eq!(revised.replay(TARGET, &saved), Err(MISMATCH));
                    let cycles = std::array::from_fn::<_, 4, _>(|index| Case {
                        index,
                        evidence: if index % 2 == 0 {
                            Cycle(&[F(5), R(4)])
                        } else {
                            Cycle(&[F(4), F(5)])
                        },
                    });
                    let alternative = issue(&other_source, &[2, 2], TARGET, &cycles);
                    assert_eq!(revised.replay(TARGET, &alternative), Ok(Unsat));
                    assert_eq!(bound.replay(TARGET, &alternative), Err(MISMATCH));
                })
                .unwrap();
        })
        .unwrap();
    // Preserve both occurrence IDs, the span and the complete domain.
    // A different operator at exactly the same slot must fail before replay.
    let mut forged = reply.clone();
    forged.ensures[1].conjuncts[0].formula.postfix[2] = Op::Integer(IntOp::Le);
    assert!(matches!(
        BoundPlan::bind(SOURCE, &plan, &forged, &[2, 2]),
        Err(Error::ChangedRoot)
    ));
    // Supplying the same altered plan on both sides still fails the source check.
    assert!(matches!(
        BoundPlan::bind(SOURCE, &forged, &forged, &[2, 2]),
        Err(Error::ChangedContext)
    ));
    let mut forged = reply;
    forged.input_domain.premise_ids.clear();
    assert!(matches!(
        BoundPlan::bind(SOURCE, &plan, &forged, &[2, 2]),
        Err(Error::ChangedContext)
    ));
}

#[test]
fn contract_selection_keeps_domain_premises_and_excludes_the_body() {
    let plan = build_integer(SOURCE, "cap").unwrap();
    let query = Query::Contract {
        enabled: &[false, false, true],
        differs_from: Some(0),
    };
    let bound = BoundPlan::bind(SOURCE, &plan, &plan, &[30, 0]).unwrap();
    bound
        .with_request(query, |goal| {
            assert_eq!(goal.rows.len(), 8);
            assert!(
                goal.rows[2]
                    .label
                    .contains(plan.input_domain.premise_ids[0].as_str())
            );
            assert!(
                goal.rows[3]
                    .label
                    .contains(plan.input_domain.premise_ids[0].as_str())
            );
            assert_ne!(goal.rows[2].label, goal.rows[3].label);
            assert_eq!(goal.rows[5].role, Role::Disabled);
            assert_eq!(goal.rows[6].label, plan.ensures[2].conjuncts[0].id.as_str());
            assert_eq!(goal.rows[6].role, Role::Enabled);
            let cases = [
                Case {
                    index: 0,
                    evidence: Model(&[30, 0, -1]),
                },
                Case {
                    index: 1,
                    evidence: Cycle(&[F(1), F(6), F(7)]),
                },
            ];
            let saved = issue(SOURCE, &[30, 0], query, &cases);
            assert_eq!(bound.replay(query, &saved), Ok(Sat));
            // The projected inequalities are unchanged after a body-only edit.
            // Even replacing just the manifest must invalidate the request.
            let changed = SOURCE.replace("{ 1 }", "{ 2 }");
            let other = build_integer(&changed, "cap").unwrap();
            assert_eq!(plan.input_domain, other.input_domain);
            let changed_bound = BoundPlan::bind(&changed, &other, &other, &[30, 0]).unwrap();
            changed_bound
                .with_request(query, |substitute| {
                    let forged = verum_proof::difference_branch::Request {
                        source_manifest_sha256: substitute.source_manifest_sha256,
                        ..goal
                    };
                    let corrupt = serde_json::to_vec(&wire::packet(forged, &cases)).unwrap();
                    assert_eq!(bound.replay(query, &corrupt), Err(MISMATCH));
                    assert_eq!(changed_bound.replay(query, &saved), Err(MISMATCH));
                })
                .unwrap();
        })
        .unwrap();
    let partial = Query::Contract {
        enabled: &[false, true],
        differs_from: None,
    };
    assert_eq!(
        bound.replay(partial, &[]),
        Err(ReplayError::Projection(Error::Missing))
    );
    let complex = SOURCE.replace("{ 1 }", "{ ttl + remaining }");
    let other = build_integer(&complex, "cap").unwrap();
    let altered = BoundPlan::bind(&complex, &other, &other, &[2, 2]).unwrap();
    assert_eq!(
        altered.replay(TARGET, &[]),
        Err(ReplayError::Projection(Error::Unsupported))
    );
}

#[test]
fn one_binding_separates_all_masks_arguments_and_modes() {
    use sha2::{Digest, Sha256};
    use verum_proof::difference_branch::{PROFILE, checker_identity};
    let plan = build_integer(SOURCE, "cap").unwrap();
    let reply = build_integer(SOURCE, "cap").unwrap();
    let mut args = [30, 0];
    let fixed = args;
    let bound = BoundPlan::bind(SOURCE, &plan, &reply, &args).unwrap();
    args[1] = 1;
    let other = BoundPlan::bind(SOURCE, &plan, &reply, &args).unwrap();
    let chosen = Query::Contract {
        enabled: &[false, false, true],
        differs_from: Some(0),
    };
    bound
        .with_request(chosen, |goal| {
            let cases = [
                Case {
                    index: 0,
                    evidence: Model(&[30, 0, -1]),
                },
                Case {
                    index: 1,
                    evidence: Cycle(&[F(1), F(6), F(7)]),
                },
            ];
            let saved = issue(SOURCE, &fixed, chosen, &cases);
            assert_eq!(other.replay(chosen, &saved), Err(MISMATCH));
            assert_eq!(bound.replay(TARGET, &saved), Err(MISMATCH));
            for mask in 0..8 {
                let enabled = [1, 2, 4].map(|bit| mask & bit != 0);
                let query = Query::Contract {
                    enabled: &enabled,
                    differs_from: Some(0),
                };
                bound
                    .with_request(query, |projected| {
                        // Reconstruct the complete tuple without the cached prefix.
                        let bytes = serde_json::to_vec(&(
                            "verum-int-plan-signed-projection/1",
                            PROFILE,
                            verum_source_proof::guard_intent::plan::difference::ARITHMETIC,
                            checker_identity().as_bytes(),
                            &plan,
                            fixed,
                            query,
                        ))
                        .unwrap();
                        assert_eq!(
                            &projected.source_manifest_sha256[..],
                            &Sha256::digest(bytes)[..]
                        );
                        for (i, on) in enabled.into_iter().enumerate() {
                            let row = projected.rows[4 + i];
                            assert_eq!(row.role, if on { Role::Enabled } else { Role::Disabled });
                            assert!(std::ptr::eq(row.any, goal.rows[4 + i].any));
                        }
                        if mask == 4 {
                            assert_eq!(bound.replay(query, &saved), Ok(Sat));
                        } else {
                            assert_ne!(
                                goal.source_manifest_sha256,
                                projected.source_manifest_sha256
                            );
                            assert_eq!(bound.replay(query, &saved), Err(MISMATCH));
                        }
                    })
                    .unwrap();
            }
            bound
                .with_request(chosen, |again| assert_eq!(goal, again))
                .unwrap();
        })
        .unwrap();
}

#[test]
fn disabling_an_untranslatable_atom_cannot_bypass_admission() {
    let source = SOURCE.replace("result <= ttl", "result <= ttl + 1");
    let plan = build_integer(&source, "cap").unwrap();
    let bound = BoundPlan::bind(&source, &plan, &plan, &[30, 0]).unwrap();
    // A violation targets only its own formula. Contract must also
    // translate the disabled alternatives, even after a successful query.
    bound.with_request(TARGET, |_| ()).unwrap();
    let query = Query::Contract {
        enabled: &[false, false, true],
        differs_from: Some(0),
    };
    assert_eq!(
        bound.replay(query, &[]),
        Err(ReplayError::Projection(Error::Unsupported))
    );
}

#[test]
fn reordering_or_losing_a_repeated_premise_preserves_sat_but_not_identity() {
    let source = |premises: &str| SOURCE.replace("requires ttl > 0 && remaining >= 0", premises);
    let original = source("requires ttl > 0\nrequires remaining >= 0\nrequires ttl > 0");
    let plan = build_integer(&original, "cap").unwrap();
    let bound = BoundPlan::bind(&original, &plan, &plan, &[2, 2]).unwrap();
    let query = Query::Contract {
        enabled: &[true, false, true],
        differs_from: None,
    };
    let cases = [Case {
        index: 0,
        evidence: Model(&[2, 2, 1]),
    }];
    let saved = issue(&original, &[2, 2], query, &cases);
    assert_eq!(bound.replay(query, &saved), Ok(Sat));
    for other in [
        source("requires ttl > 0\nrequires ttl > 0\nrequires remaining >= 0"),
        source("requires ttl > 0\nrequires remaining >= 0"),
    ] {
        let shifted = build_integer(&other, "cap").unwrap();
        assert_eq!(
            plan.input_domain.signature_id,
            shifted.input_domain.signature_id
        );
        assert_ne!(plan.input_domain.id, shifted.input_domain.id);
        let alternate = BoundPlan::bind(&other, &shifted, &shifted, &[2, 2]).unwrap();
        let changed = issue(&other, &[2, 2], query, &cases);
        assert_eq!(alternate.replay(query, &changed), Ok(Sat));
        assert_eq!(bound.replay(query, &changed), Err(MISMATCH));
        assert_eq!(alternate.replay(query, &saved), Err(MISMATCH));
    }
}

#[test]
fn a_violation_can_be_unsat_solely_because_the_input_is_excluded() {
    let plan = build_integer(SOURCE, "cap").unwrap();
    let reply = build_integer(SOURCE, "cap").unwrap();
    let excluded = BoundPlan::bind(SOURCE, &plan, &reply, &[0, 2]).unwrap();
    let admitted = BoundPlan::bind(SOURCE, &plan, &reply, &[2, 2]).unwrap();

    // Row 0 fixes ttl = 0. Row 2 requires 0 < ttl. Their cycle weighs -1
    // without any reference to the body or the targeted postcondition.
    let branches: [Case<'static>; 4] = std::array::from_fn(|index| Case {
        index,
        evidence: Cycle(&[F(0), F(2)]),
    });
    let violation = issue(SOURCE, &[0, 2], TARGET, &branches);
    let domain = issue(SOURCE, &[0, 2], Query::Domain, &branches[..1]);
    assert_eq!(excluded.replay(TARGET, &violation), Ok(Unsat));
    assert_eq!(excluded.replay(Query::Domain, &domain), Ok(Unsat));
    assert_eq!(excluded.replay(TARGET, &domain), Err(MISMATCH));
    assert_eq!(excluded.replay(Query::Domain, &violation), Err(MISMATCH));
    assert_eq!(admitted.replay(Query::Domain, &domain), Err(MISMATCH));

    // The result is a required but unconstrained model coordinate.
    let point = [Case {
        index: 0,
        evidence: Model(&[2, 2, i64::MIN]),
    }];
    let positive = issue(SOURCE, &[2, 2], Query::Domain, &point);
    assert_eq!(admitted.replay(Query::Domain, &positive), Ok(Sat));
    assert_eq!(excluded.replay(Query::Domain, &positive), Err(MISMATCH));
    admitted
        .with_request(Query::Domain, |goal| {
            use verum_proof::clause_intent::Sort;
            assert_eq!(
                goal.variables,
                &[
                    ("ttl", Sort::Int),
                    ("remaining", Sort::Int),
                    ("result", Sort::Int)
                ]
            );
            assert_eq!(goal.rows.len(), 4);
            assert!(goal.rows.iter().all(|row| row.role == Role::Fixed));
            assert_eq!(goal.rows[0].label, "param:0");
            assert_eq!(goal.rows[1].label, "param:1");
            let id = &plan.input_domain.premise_ids[0];
            assert_eq!(goal.rows[2].label, format!("requires:{id}:0"));
            assert_eq!(goal.rows[3].label, format!("requires:{id}:1"));
        })
        .unwrap();

    // Same semantic constraints and witness, different retained inventory.
    let off = Query::Contract {
        enabled: &[false; 3],
        differs_from: None,
    };
    let inactive = issue(SOURCE, &[2, 2], off, &point);
    assert_eq!(admitted.replay(off, &inactive), Ok(Sat));
    assert_eq!(admitted.replay(off, &positive), Err(MISMATCH));
    assert_eq!(admitted.replay(Query::Domain, &inactive), Err(MISMATCH));
}

#[test]
fn domain_does_not_need_the_body_or_a_disabled_postcondition() {
    let source = SOURCE
        .replace("result <= ttl", "result <= ttl + 1")
        .replace("{ 1 }", "{ ttl + remaining }");
    let plan = build_integer(&source, "cap").unwrap();
    let bound = BoundPlan::bind(&source, &plan, &plan, &[2, 2]).unwrap();
    let point = [Case {
        index: 0,
        evidence: Model(&[2, 2, -1]),
    }];
    let saved = issue(&source, &[2, 2], Query::Domain, &point);
    assert_eq!(bound.replay(Query::Domain, &saved), Ok(Sat));
    let off = Query::Contract {
        enabled: &[false; 3],
        differs_from: None,
    };
    for query in [off, TARGET] {
        assert_eq!(
            bound.replay(query, &saved),
            Err(ReplayError::Projection(Error::Unsupported))
        );
    }
}

#[test]
fn mask_lengths_and_extreme_target_indices_fail_before_packet_decode() {
    let plan = build_integer(SOURCE, "cap").unwrap();
    for args in [&[2][..], &[2, 2, 2][..]] {
        assert!(matches!(
            BoundPlan::bind(SOURCE, &plan, &plan, args),
            Err(Error::WrongType)
        ));
    }
    let bound = BoundPlan::bind(SOURCE, &plan, &plan, &[2, 2]).unwrap();
    for (enabled, error) in [
        (&[][..], Error::Missing),
        (&[false; 2][..], Error::Missing),
        (&[false; 4][..], Error::ChangedRoot),
    ] {
        let query = Query::Contract {
            enabled,
            differs_from: None,
        };
        assert_eq!(
            bound.replay(query, &[]),
            Err(ReplayError::Projection(error))
        );
    }
    for (slot, component) in [(3, 0), (1, 1), (usize::MAX, 0), (0, usize::MAX)] {
        let query = Query::Violation { slot, component };
        assert_eq!(
            bound.replay(query, &[]),
            Err(ReplayError::Projection(Error::Missing))
        );
    }
}
