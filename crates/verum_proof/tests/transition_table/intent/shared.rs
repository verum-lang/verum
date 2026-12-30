//! Baseline for shared prefixes using only verum-horn-ground/1.
//! The synthetic program is unrelated to the origin of the table fixture.
use super::{admit, app, e, fixture, model, request, rule, vars};
use verum_proof::admission::MAX_NODES;
use verum_proof::clause_intent::{Predicate::Relation, Program, Query, Sort, Token};
use verum_proof::ground::{
    Conclusion::AlarmReached, Fact, Failure, Goal, Path, Reason, Site, Step, Value, replay,
};

const ROOTS: u16 = 64;

fn program() -> Program {
    use Token::{Add, Int, Nat, OfNat, Var};
    let p = vars(Relation(0), &[0]);
    let clauses = [
        rule("seed", &[], &[], app(Relation(0), &[e(&[Int(0)])])),
        // Same fact, exactly one more evaluated token in the initial head.
        rule(
            "alternative",
            &[],
            &[],
            app(Relation(0), &[e(&[Nat(0), OfNat])]),
        ),
        rule(
            "next",
            &[Sort::Int],
            std::slice::from_ref(&p),
            app(Relation(0), &[e(&[Var(0), Int(1), Add])]),
        ),
    ];
    Program {
        relations: (0..=ROOTS)
            .map(|i| {
                (
                    format!("r{i}").into_boxed_str(),
                    Box::<[Sort]>::from([Sort::Int]),
                )
            })
            .collect(),
        flags: Box::new([]),
        clauses: clauses
            .into_iter()
            .chain((1..=ROOTS).map(|i| {
                rule(
                    &format!("finish{i}"),
                    &[Sort::Int],
                    std::slice::from_ref(&p),
                    vars(Relation(i), &[0]),
                )
            }))
            .collect(),
        query: Query::ReachAlarm,
        variables: Box::new([Sort::Int]),
        alarms: (1..=ROOTS).map(|i| vars(Relation(i), &[0])).collect(),
    }
}

fn linear_paths(n: usize, roots: u16, controls: bool) {
    let (left, right) = fixture();
    let tables = model(&left, &right);
    let (reviewed, proposed) = (program(), program());
    let mut expected = request(&reviewed, tables);
    let mut submitted = request(&proposed, tables);
    // Do not attribute this test-only arithmetic chain to source declarations.
    expected.source_manifest_sha256 = [0; 32];
    submitted.source_manifest_sha256 = [0; 32];
    let matched = admit(expected, submitted).unwrap();
    let input_digest = *matched.input_digest().unwrap().as_bytes();

    let values: Box<[_]> = (0..n).map(|i| [Value::Int(i as i64)]).collect();
    let mut steps: Box<[_]> = (0..=n)
        .map(|i| Step {
            clause: if i == 0 { 0 } else { 2 },
            substitution: if i == 0 { &[] } else { &values[i - 1] },
            from: i.checked_sub(1),
            result: Fact {
                relation: 0,
                args: &values[i.min(n - 1)],
            },
        })
        .collect();
    // Reuse the prefix storage, but replay still checks every step of
    // every path. The small case makes 64 * 129 independent step visits.
    for i in 0..roots {
        let goal = Goal {
            alarm: usize::from(i),
            substitution: &values[n - 1],
        };
        steps[n].clause = 3 + usize::from(i);
        steps[n].result.relation = i + 1;
        let path = Path {
            input_digest,
            steps: &steps,
        };
        assert_eq!(replay(&matched, goal, path), Ok(AlarmReached));
        if controls && i == 0 {
            let swapped = Goal { alarm: 1, ..goal };
            assert_eq!(
                replay(&matched, swapped, path),
                Err(Failure {
                    site: Site::Goal,
                    reason: Reason::WrongAlarm
                })
            );
            let wrong_sort = Goal {
                substitution: &[Value::Nat((n - 1) as u64)],
                ..goal
            };
            assert_eq!(
                replay(&matched, wrong_sort, path),
                Err(Failure {
                    site: Site::Goal,
                    reason: Reason::InvalidBinding
                })
            );
            steps[0].clause = 1;
            let alternate = Path {
                input_digest,
                steps: &steps,
            };
            let result = replay(&matched, goal, alternate);
            if 7 * n + 2 == MAX_NODES {
                assert_eq!(
                    result,
                    Err(Failure {
                        site: Site::Goal,
                        reason: Reason::ResourceExhausted,
                    })
                );
            } else {
                assert_eq!(result, Ok(AlarmReached));
            }
            steps[0].clause = 0;
        }
    }
}

#[test]
fn shared_prefix_64_roots_baseline() {
    linear_paths(128, ROOTS, false);
}

#[test]
fn shared_prefix_rejects_a_swapped_root_and_exhausts_on_one_extra_token() {
    // n prefix facts. Path entries n+1, seed 1, successors 6 each,
    // final rule 4, selected alarm 2. No table bytes are consumed.
    let exact = (MAX_NODES - 2) / 7;
    assert_eq!(7 * exact + 2, MAX_NODES);
    linear_paths(2, 2, true);
    linear_paths(exact, 2, true);
}
