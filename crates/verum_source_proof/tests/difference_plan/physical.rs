//! Physical postcondition occurrences in the mathematical-Int projection.
//! This exercises native requests and replay, without an SMT or CLI claim.
use super::{
    BoundPlan, Case, Cycle, Error, F, IntOp, MISMATCH, Model, Op, Query, Role, Sat, Unsat,
    build_integer, issue,
};
use verum_proof::difference_branch::{Atom, Term::Var};
use verum_source_proof::{
    guard_intent::plan::{
        Plan,
        difference::{ComponentState, Outcome},
    },
    sha256,
};

// UTF-8 and CRLF distinguish byte ranges from scalar positions or normalized
// text. Offsets below select the AST expressions, excluding the keywords.
const SOURCE: &str = concat!(
    "// Ω\r\n",
    "@verify(formal)\r\n",
    "fn cap(ttl: Int, remaining: Int) -> Int\r\n",
    "requires ttl > 0 && remaining >= 0\r\n",
    "ensures result <= ttl\r\n",
    "ensures result <= remaining\r\n",
    "ensures result <= remaining\r\n",
    "{ ttl }",
);
const ARGS: &[i64] = &[1, 0];

fn goal(slot: usize) -> Query<'static> {
    Query::Violation { slot, component: 0 }
}

#[test]
fn physical_occurrences_bind_the_actual_denial_and_the_unsubmitted_suffix() {
    let approved = build_integer(SOURCE, "cap").unwrap();
    let offered = build_integer(SOURCE, "cap").unwrap();
    let receiver = BoundPlan::bind(SOURCE, &approved, &offered, ARGS).unwrap();
    let ranges = [
        (109, 122, "result <= ttl", 0),
        (132, 151, "result <= remaining", 1),
        (161, 180, "result <= remaining", 1),
    ];
    assert_eq!(approved.ensures.len(), ranges.len());
    for (i, (start, end, text, parameter)) in ranges.into_iter().enumerate() {
        let slot = &approved.ensures[i];
        assert_eq!(slot.index, i);
        assert_eq!((slot.span.start, slot.span.end), (start, end));
        assert_eq!(&SOURCE[start as usize..end as usize], text);
        assert_eq!(slot.span.sha256, sha256(text.as_bytes()));
        assert_eq!(slot.conjuncts.len(), 1);
        let part = &slot.conjuncts[0];
        assert_eq!(part.index, 0);
        assert_eq!(part.formula.span, slot.span);
        receiver
            .with_request(goal(i), |request| {
                assert_eq!(request.rows.len(), 6);
                assert_eq!(request.rows[4].any, &[Atom::Eq(Var(2), Var(0))]);
                let denial = &request.rows[5];
                assert_eq!(denial.role, Role::Fixed);
                assert_eq!(denial.label, format!("deny:{}:0", part.id.as_str()));
                assert_eq!(denial.any, &[Atom::Lt(Var(parameter), Var(2))]);
            })
            .unwrap();
    }
    let slots = &approved.ensures;
    assert_ne!(slots[1].id, slots[2].id);
    assert_ne!(slots[1].conjuncts[0].id, slots[2].conjuncts[0].id);
    let domain = issue(
        SOURCE,
        ARGS,
        Query::Domain,
        &[Case {
            index: 0,
            evidence: Model(&[1, 0, 0]),
        }],
    );
    let first = issue(
        SOURCE,
        ARGS,
        goal(0),
        &[Case {
            index: 0,
            evidence: Cycle(&[F(4), F(5)]),
        }],
    );
    let witness = [Case {
        index: 0,
        evidence: Model(&[1, 0, 1]),
    }];
    let second = issue(SOURCE, ARGS, goal(1), &witness);
    let third = issue(SOURCE, ARGS, goal(2), &witness);
    assert_eq!(receiver.replay(goal(2), &third), Ok(Sat));
    assert_eq!(
        receiver
            .replay_prefix(&domain, &[&first, &third])
            .unwrap_err(),
        MISMATCH
    );
    let short = receiver.replay_prefix(&domain, &[&first]).unwrap();
    assert_eq!(short.outcome, Outcome::Incomplete);
    assert_eq!(short.components.len(), 3);
    assert!(
        short
            .components
            .iter()
            .skip(1)
            .all(|(_, s)| *s == ComponentState::Unsubmitted)
    );
    let report = receiver.replay_prefix(&domain, &[&first, &second]).unwrap();
    assert_eq!(report.outcome, Outcome::Counterexample);
    assert_eq!(report.counterexample_result, Some(1));
    assert_eq!(report.components.len(), 3);
    for (i, (id, state)) in report.components.iter().enumerate() {
        assert_eq!(*id, slots[i].conjuncts[0].id.as_str());
        match (i, state) {
            (
                0,
                ComponentState::Replayed {
                    violation: Unsat, ..
                },
            )
            | (1, ComponentState::Replayed { violation: Sat, .. })
            | (2, ComponentState::Unsubmitted) => {}
            _ => panic!("unexpected state at {i}"),
        }
    }
    // Even an unsubmitted suffix is part of the approved request. Alter
    // only its comparison while preserving every byte offset.
    let mut changed = SOURCE.to_owned();
    changed.replace_range(161..180, "result >= remaining");
    let revised = build_integer(&changed, "cap").unwrap();
    let other = BoundPlan::bind(&changed, &revised, &revised, ARGS).unwrap();
    assert_eq!(other.replay(goal(1), &second), Err(MISMATCH));
}

#[test]
fn stale_ids_never_authorize_a_changed_tail() {
    let approved = build_integer(SOURCE, "cap").unwrap();
    let reject = |mutate: fn(&mut Plan)| {
        let mut offered = approved.clone();
        mutate(&mut offered);
        assert!(matches!(
            BoundPlan::bind(SOURCE, &approved, &offered, ARGS),
            Err(Error::ChangedRoot)
        ));
    };
    // Identical bytes and SHA-256, different physical occurrences.
    reject(|p| p.ensures[2].span = p.ensures[1].span.clone());
    reject(|p| p.ensures[2].conjuncts[0].formula.span = p.ensures[1].span.clone());
    reject(|p| p.ensures[2].conjuncts[0].formula.postfix[2] = Op::Integer(IntOp::Ge));
    reject(|p| p.ensures[2].index = 1);
    reject(|p| p.ensures.as_mut_slice().swap(1, 2));
    reject(|p| {
        assert!(p.ensures.pop().is_some());
    });
}
