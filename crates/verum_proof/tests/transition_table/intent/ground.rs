//! Reuse the receiver/sender pair and the complete forty-cell inventory.
//! No solver, Lean executable, generated proof or imported acceptance flag.
use super::{SECOND, fixture, model, proposal, request, reviewed};
use verum_proof::clause_intent::{Matched, Query, Token, admit};
use verum_proof::ground::{
    Conclusion, Fact, Failure, Goal, Path, Reason, Site, Step,
    Value::{Input, Int, Nat, Reply, State},
    replay,
};
use verum_proof::transition_table::{Answer, Cell};

const STEPS: [Step<'static>; 3] = [
    Step {
        clause: 0,
        substitution: &[],
        from: None,
        result: Fact {
            relation: 0,
            args: &[State(0), State(0), Int(0)],
        },
    },
    Step {
        clause: 3,
        substitution: &[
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
        from: Some(0),
        result: Fact {
            relation: 0,
            args: &[State(1), State(1), Int(1)],
        },
    },
    Step {
        clause: 4,
        substitution: &[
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
        from: Some(1),
        result: Fact {
            relation: 3,
            args: &[State(1), State(1), Int(1), Input(1)],
        },
    },
];

const EXPECTED: Goal<'static> = Goal {
    alarm: 2,
    substitution: &[State(1), State(1), Int(1), Input(1)],
};

fn path<'a>(matched: &Matched<'_>, steps: &'a [Step<'a>]) -> Path<'a> {
    Path {
        input_digest: *matched.input_digest().unwrap().as_bytes(),
        steps,
    }
}

#[test]
fn paired_steps_use_the_selected_flags_and_exact_query() {
    let (left, right) = fixture();
    let tables = model(&left, &right);
    for (a, b) in [(true, true), (true, false), (false, true), (false, false)] {
        let approved = reviewed(a, b);
        let submitted = proposal(a, b);
        let input = admit(request(&approved, tables), request(&submitted, tables)).unwrap();
        let result = replay(&input, EXPECTED, path(&input, &STEPS));
        if a && b {
            assert_eq!(result, Ok(Conclusion::CleanModelRefuted));
        } else {
            assert_eq!(
                result,
                Err(Failure {
                    site: Site::Premise(if a { 2 } else { 1 }, 4),
                    reason: Reason::FalsePremise,
                })
            );
        }
    }

    let mut approved = reviewed(true, true);
    let mut submitted = proposal(true, true);
    let input = admit(request(&approved, tables), request(&submitted, tables)).unwrap();
    let old = path(&input, &STEPS);
    for p in [&mut approved, &mut submitted] {
        p.query = Query::ReachAlarm;
        for (index, relation) in p.relations.iter_mut().enumerate() {
            relation.0 = format!("relation_{index}").into_boxed_str();
        }
    }
    let input = admit(request(&approved, tables), request(&submitted, tables)).unwrap();
    assert_eq!(
        replay(&input, EXPECTED, old).unwrap_err().reason,
        Reason::WrongInput
    );
    assert_eq!(
        replay(&input, EXPECTED, path(&input, &STEPS)),
        Ok(Conclusion::AlarmReached)
    );
}

#[test]
fn untrusted_predecessors_wrong_heads_and_wrong_slots_are_rejected() {
    let (left, right) = fixture();
    let tables = model(&left, &right);
    let approved = reviewed(true, true);
    let submitted = proposal(true, true);
    let input = admit(request(&approved, tables), request(&submitted, tables)).unwrap();
    let reject = |steps: &[Step<'_>], site, reason| {
        assert_eq!(
            replay(&input, EXPECTED, path(&input, steps)),
            Err(Failure { site, reason })
        );
    };

    reject(&[], Site::Goal, Reason::BrokenLink);
    reject(
        &[Step {
            from: None,
            ..STEPS[2]
        }],
        Site::Step(0),
        Reason::BrokenLink,
    );
    reject(
        &[
            STEPS[0],
            Step {
                from: Some(0),
                ..STEPS[2]
            },
        ],
        Site::Premise(1, 0),
        Reason::BrokenLink,
    );
    let mut bad = STEPS;
    bad[2].from = Some(2);
    reject(&bad, Site::Step(2), Reason::BrokenLink);
    bad = STEPS;
    bad[2].result.args = &[State(1), State(1), Int(2), Input(1)];
    reject(&bad, Site::Head(2), Reason::WrongHead);
    bad = STEPS;
    bad[1].clause = 4; // advance == credit, the strict overrun guard fails
    reject(&bad, Site::Premise(1, 3), Reason::FalsePremise);

    for (slot, value, site, reason) in [
        (0, State(5), Site::Step(2), Reason::InvalidBinding),
        (4, Nat(1), Site::Step(2), Reason::InvalidBinding),
        (4, Int(2), Site::Premise(2, 0), Reason::BrokenLink),
        (6, Reply(0), Site::Premise(2, 1), Reason::FalsePremise),
        (7, Nat(2), Site::Premise(2, 1), Reason::FalsePremise),
        (8, Nat(3), Site::Premise(2, 2), Reason::FalsePremise),
        (3, State(3), Site::Premise(2, 2), Reason::FalsePremise),
    ] {
        let mut values = [Int(0); 9];
        values.copy_from_slice(STEPS[2].substitution);
        values[slot] = value;
        reject(
            &[
                STEPS[0],
                STEPS[1],
                Step {
                    substitution: &values,
                    ..STEPS[2]
                },
            ],
            site,
            reason,
        );
    }
    let wrong_goal = Goal {
        alarm: 1,
        ..EXPECTED
    };
    assert_eq!(
        replay(&input, wrong_goal, path(&input, &STEPS))
            .unwrap_err()
            .reason,
        Reason::WrongAlarm
    );
    let huge: Box<[_]> = std::iter::repeat_n(Int(0), verum_proof::admission::MAX_NODES).collect();
    reject(
        &[Step {
            substitution: &huge,
            ..STEPS[0]
        }],
        Site::Step(0),
        Reason::ResourceExhausted,
    );
}

#[test]
fn absent_and_changed_are_distinct_from_an_observed_null() {
    let (left, mut right) = fixture();
    let approved = reviewed(true, true);
    let submitted = proposal(true, true);
    let missing = Step {
        clause: 1,
        substitution: &[
            State(1),
            State(1),
            State(2),
            Int(1),
            Input(1),
            Reply(1),
            Nat(1),
        ],
        from: Some(1),
        result: Fact {
            relation: 1,
            args: EXPECTED.substitution,
        },
    };
    let changed = Step {
        clause: 2,
        substitution: &[
            State(1),
            State(1),
            State(2),
            State(2),
            Int(1),
            Input(1),
            Reply(1),
            Reply(0),
            Nat(1),
            Nat(2),
        ],
        from: Some(1),
        result: Fact {
            relation: 2,
            args: EXPECTED.substitution,
        },
    };
    let silent = right[SECOND].cell;
    for (cell, alarm) in [
        (silent, 2),
        (Cell::Absent, 0),
        (
            Cell::Step {
                answer: Answer::Symbol("valid"),
                cost: 2,
                after: "t2",
            },
            1,
        ),
    ] {
        // Synthetic re-reviews of the table, with no source attribution.
        right[SECOND].cell = cell;
        let tables = model(&left, &right);
        let mut target = request(&approved, tables);
        let mut candidate = request(&submitted, tables);
        if alarm != 2 {
            target.source_manifest_sha256 = [alarm as u8; 32];
            candidate.source_manifest_sha256 = target.source_manifest_sha256;
        }
        let input = admit(target, candidate).unwrap();
        for (i, last) in [missing, changed, STEPS[2]].into_iter().enumerate() {
            let steps = [STEPS[0], STEPS[1], last];
            let result = replay(
                &input,
                Goal {
                    alarm: i,
                    ..EXPECTED
                },
                path(&input, &steps),
            );
            if i == alarm {
                assert_eq!(result, Ok(Conclusion::CleanModelRefuted));
            } else {
                assert_eq!(result.unwrap_err().reason, Reason::FalsePremise);
            }
        }
    }
}

#[test]
fn unsupported_steps_and_integer_range_do_not_decide_safety() {
    let (left, right) = fixture();
    let tables = model(&left, &right);
    for expr in [
        &[Token::Int(i64::MAX), Token::Int(1), Token::Add][..],
        &[Token::Int(i64::MIN), Token::Int(1), Token::Sub][..],
        &[Token::Nat(u64::MAX), Token::OfNat][..],
    ] {
        let mut approved = reviewed(true, true);
        let mut submitted = proposal(true, true);
        for p in [&mut approved, &mut submitted] {
            p.clauses[0].head.args[2] = expr.into();
        }
        let input = admit(request(&approved, tables), request(&submitted, tables)).unwrap();
        assert_eq!(
            replay(&input, EXPECTED, path(&input, &STEPS)),
            Err(Failure {
                site: Site::Head(0),
                reason: Reason::OutOfRange
            })
        );
    }
    let mut approved = reviewed(true, true);
    let mut submitted = proposal(true, true);
    for p in [&mut approved, &mut submitted] {
        let rule = &mut p.clauses[3];
        rule.body = rule.body.iter().chain(rule.body.first()).cloned().collect();
    }
    let input = admit(request(&approved, tables), request(&submitted, tables)).unwrap();
    assert_eq!(
        replay(&input, EXPECTED, path(&input, &STEPS)),
        Err(Failure {
            site: Site::Step(1),
            reason: Reason::UnsupportedNonlinear
        })
    );
}

#[test]
fn replay_is_bound_to_the_reviewed_source_manifest() {
    use verum_proof::{clause_intent, ground};

    let (left, right) = fixture();
    let tables = model(&left, &right);
    let reviewed_rules = reviewed(true, true);
    let submitted_rules = proposal(true, true);
    let approved = request(&reviewed_rules, tables);
    let mut submitted = request(&submitted_rules, tables);
    let matched = admit(approved, submitted).unwrap();
    let witness = path(&matched, &STEPS);
    let conclusion = replay(&matched, EXPECTED, witness).unwrap();
    assert_eq!(conclusion, Conclusion::CleanModelRefuted);

    submitted.source_manifest_sha256[0] ^= 1;
    assert!(matches!(
        admit(approved, submitted),
        Err(clause_intent::Failure::Mismatch {
            site: clause_intent::Site::Manifest,
            argument: None
        })
    ));
    // Even after an independent review of the new source, a proof path
    // from the previous input cannot serve as a receipt for this one.
    let revised = clause_intent::Request {
        source_manifest_sha256: submitted.source_manifest_sha256,
        ..approved
    };
    let fresh = admit(revised, submitted).unwrap();
    let refused = replay(&fresh, EXPECTED, witness).unwrap_err();
    assert_eq!(
        refused,
        Failure {
            site: Site::Input,
            reason: Reason::WrongInput
        }
    );
    assert_eq!(
        replay(&fresh, EXPECTED, path(&fresh, &STEPS)).unwrap(),
        conclusion
    );

    // With --show-output the standalone test provides an auditable example
    // of the checked goal, inputs and proof steps for other implementations.
    let sample = serde_json::json!({
        "profile": ground::PROFILE,
        "checker": ground::checker_identity().to_hex().as_str(),
        "input_profile": clause_intent::PROFILE,
        "input_checker": clause_intent::checker_identity().to_hex().as_str(),
        "approved": matched.approved(),
        "goal": EXPECTED,
        "path": witness,
        "result": conclusion,
        "changed_manifest_replay": refused,
    });
    println!("{sample}");
}
