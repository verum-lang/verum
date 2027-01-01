//! The fixture is the existing byte-pinned source, with the same two
//! independent mutations of the guard and the requires clause.
use super::renew_source;
use verum_proof::{
    difference::{
        Evidence::{self, Cycle, Model},
        Step::{Forward as F, Reverse as R},
    },
    difference_branch::{
        Atom::{Le, Lt, Ne},
        Case, Error as Branch,
        Term::{Int, Var},
    },
    difference_branch_load::{self as wire, Error as Wire},
};
use verum_source_proof::guard_intent::plan::{
    difference::{
        affine::{
            Failure,
            conditional::{
                Outcome,
                Query::{self, Domain, Inactive, Violation},
                Rejection, Scope, Split, Submission,
            },
        },
        symbolic::Arm::{Else, Then},
    },
    file::{FilePlan, Scope::Only},
};

const NAME: &str = "renew_deadline";
const EDGE: [i64; 8] = [1, 7, 1, 10, 7, 1, 10, 2];
const LIVE: [i64; 8] = [1, 7, 1, 10, 7, 1, 9, 2];
const LATE: [i64; 8] = [1, 7, 1, 10, 7, 1, 11, 2];
type Packet = Box<[u8]>;
type Packets = [[Packet; 3]; 2];

fn plan(narrow: bool, inclusive: bool) -> FilePlan {
    let src = renew_source(narrow, inclusive);
    FilePlan::prepare(src.as_str(), Only(&[NAME])).unwrap()
}

fn bind<'a>(file: &'a FilePlan, scope: Scope<'_>) -> Split<'a> {
    Split::from_selection(file.selections().next().unwrap(), scope).unwrap()
}

fn issue(s: &Split<'_>, slot: usize, query: Query, proofs: &[Evidence<'_>]) -> Packet {
    let cases: Box<[_]> = proofs
        .iter()
        .enumerate()
        .map(|(index, &evidence)| Case { index, evidence })
        .collect();
    s.with_request(slot, query, |q| {
        serde_json::to_vec(&wire::packet(q, &cases))
            .unwrap()
            .into_boxed_slice()
    })
    .unwrap()
}

fn replay(s: &Split<'_>, packets: &Packets) -> Result<Outcome, Rejection> {
    let selectors: Box<[_]> = s.obligations().map(|(key, _)| key).collect();
    assert_eq!(selectors.len(), 2);
    let arms: [[&[u8]; 2]; 2] = std::array::from_fn(|i| [&*packets[i][1], &*packets[i][2]]);
    let submitted: [Submission<'_>; 2] = std::array::from_fn(|i| Submission {
        selector: selectors[i],
        domain: &packets[i][0],
        arms: &arms[i],
    });
    s.replay(&submitted)
}

// The negative guard has six alternatives in source order. The first
// five contradict a positive owner/fence/holder row. The sixth is
// incompatible with strict liveness, but is feasible at the inclusive edge.
fn all(s: &Split<'_>, inclusive: bool) -> Packets {
    let d = |slot| issue(s, slot, Domain, &[Model(&EDGE)]);
    let a = issue(s, 0, Violation(Then), &[Cycle(&[F(16)]); 2]);
    let b = issue(
        s,
        0,
        Inactive(Else),
        &[
            Cycle(&[F(8), F(9)]),
            Cycle(&[F(8), R(10)]),
            Cycle(&[F(8), F(10)]),
            Cycle(&[F(8), R(11)]),
            Cycle(&[F(8), F(11)]),
            Cycle(&[F(8), F(12)]),
        ],
    );
    let c = issue(
        s,
        1,
        Inactive(Then),
        &[
            Cycle(&[F(12), F(8)]),
            Cycle(&[F(12), R(9)]),
            Cycle(&[F(12), F(9)]),
            Cycle(&[F(12), R(10)]),
            Cycle(&[F(12), F(10)]),
            if inclusive {
                Model(&EDGE)
            } else {
                Cycle(&[F(12), F(11)])
            },
        ],
    );
    let e = issue(s, 1, Violation(Else), &[Cycle(&[F(10)]); 72]);
    [[d(0), a, b], [d(1), c, e]]
}

#[test]
fn entire_domain_requires_both_polarities_and_complete_cross_cases() {
    let f = plan(false, false);
    let s = bind(&f, Scope::All);
    let sender = bind(&f, Scope::All);
    let queries: Box<[_]> = s.obligations().map(|(_, q)| q).collect();
    assert_eq!(
        &*queries,
        &[
            [Domain, Violation(Then), Inactive(Else)],
            [Domain, Inactive(Then), Violation(Else)]
        ]
    );
    s.with_request(1, Inactive(Then), |q| {
        assert_eq!(q.variables.len(), 8);
        assert_eq!(q.rows.len(), 13);
        assert_eq!(q.rows[0].any, &[Le(Int(0), Var(0))]);
        assert_eq!(q.rows[11].any, &[Lt(Var(6), Var(3))]);
        assert_eq!(
            q.rows[12].any,
            &[
                Le(Var(0), Int(0)),
                Ne(Var(1), Var(4)),
                Ne(Var(2), Var(5)),
                Le(Var(3), Var(6))
            ]
        );
    })
    .unwrap();
    assert!(s.with_request(1, Violation(Then), |_| ()).is_err());
    let mut data = all(&sender, false);
    assert_eq!(replay(&s, &data), Ok(Outcome::NoViolationInDomain));
    data[1].swap(1, 2);
    assert_eq!(
        replay(&s, &data).unwrap_err().error,
        Failure::Packet(Wire::WrongInputOrEncoding)
    );
    data[1].swap(1, 2);
    data[1][2] = issue(&sender, 1, Violation(Else), &[Cycle(&[F(10)]); 71]);
    assert_eq!(
        replay(&s, &data),
        Err(Rejection {
            ordinal: 1,
            query: Some(Violation(Else)),
            error: Failure::Packet(Wire::Replay(Branch::Coverage))
        })
    );
}

#[test]
fn activation_alone_is_not_a_refutation_or_a_proof() {
    let file = plan(false, true);
    let s = bind(&file, Scope::All);
    let data = all(&s, true);
    assert_eq!(
        replay(&s, &data),
        Err(Rejection {
            ordinal: 1,
            query: Some(Inactive(Then)),
            error: Failure::NotDifference
        })
    );
}

// In both restricted versions, now != expires_at splits every branch
// again. The last conflict needs the explicit exclusion for the inclusive
// body. Contradictions remain sufficient without imposing any point values.
#[test]
fn excluded_equality_can_hide_the_mutated_body() {
    for inclusive in [false, true] {
        let file = plan(true, inclusive);
        let s = bind(&file, Scope::All);
        let d = |slot| issue(&s, slot, Domain, &[Model(&LIVE), Model(&LATE)]);
        let a = issue(&s, 0, Violation(Then), &[Cycle(&[F(17)]); 4]);
        let b = issue(
            &s,
            0,
            Inactive(Else),
            &[
                Cycle(&[F(9), F(10)]),
                Cycle(&[F(9), F(10)]),
                Cycle(&[F(9), R(11)]),
                Cycle(&[F(9), R(11)]),
                Cycle(&[F(9), F(11)]),
                Cycle(&[F(9), F(11)]),
                Cycle(&[F(9), R(12)]),
                Cycle(&[F(9), R(12)]),
                Cycle(&[F(9), F(12)]),
                Cycle(&[F(9), F(12)]),
                Cycle(&[F(9), F(13)]),
                Cycle(&[F(9), F(13)]),
            ],
        );
        let c = issue(
            &s,
            1,
            Inactive(Then),
            &[
                Cycle(&[F(13), F(9)]),
                Cycle(&[F(13), F(9)]),
                Cycle(&[F(13), R(10)]),
                Cycle(&[F(13), R(10)]),
                Cycle(&[F(13), F(10)]),
                Cycle(&[F(13), F(10)]),
                Cycle(&[F(13), R(11)]),
                Cycle(&[F(13), R(11)]),
                Cycle(&[F(13), F(11)]),
                Cycle(&[F(13), F(11)]),
                Cycle(&[F(8), F(13)]),
                Cycle(&[F(8), F(12)]),
            ],
        );
        let e = issue(&s, 1, Violation(Else), &[Cycle(&[F(11)]); 144]);
        let data = [[d(0), a, b], [d(1), c, e]];
        assert_eq!(replay(&s, &data), Ok(Outcome::NoViolationInDomain));
        let full = plan(false, inclusive);
        assert_eq!(
            replay(&bind(&full, Scope::All), &data).unwrap_err().error,
            Failure::Packet(Wire::WrongInputOrEncoding)
        );
    }
}

// Point mode binds eight exact input equations after the eight premises.
// The mixed residual is a checked integer comparison at this point only.
fn point(s: &Split<'_>, args: &[i64; 8], edge_violation: bool) -> Packets {
    let d = |slot| issue(s, slot, Domain, &[Model(args)]);
    let a = issue(s, 0, Violation(Then), &[Cycle(&[F(24)]); 2]);
    let b = issue(
        s,
        0,
        Violation(Else),
        &[
            Cycle(&[F(16), F(17)]),
            Cycle(&[F(16), R(18)]),
            Cycle(&[F(16), F(18)]),
            Cycle(&[F(16), R(19)]),
            Cycle(&[F(16), F(19)]),
            Cycle(&[F(16), F(20)]),
            Cycle(&[F(16), F(17)]),
            Cycle(&[F(16), R(18)]),
            Cycle(&[F(16), F(18)]),
            Cycle(&[F(16), R(19)]),
            Cycle(&[F(16), F(19)]),
            Cycle(&[F(16), F(20)]),
        ],
    );
    let c = issue(
        s,
        1,
        Violation(Then),
        &[
            Cycle(&[F(20), F(16)]),
            Cycle(&[F(20), R(17)]),
            Cycle(&[F(20), F(17)]),
            Cycle(&[F(20), R(18)]),
            Cycle(&[F(20), F(18)]),
            if edge_violation {
                Cycle(&[F(21)])
            } else {
                Cycle(&[F(20), F(19)])
            },
            Cycle(&[F(20), F(16)]),
            Cycle(&[F(20), R(17)]),
            Cycle(&[F(20), F(17)]),
            Cycle(&[F(20), R(18)]),
            Cycle(&[F(20), F(18)]),
            if edge_violation {
                Model(args)
            } else {
                Cycle(&[F(20), F(19)])
            },
        ],
    );
    let e = issue(s, 1, Violation(Else), &[Cycle(&[F(18)]); 72]);
    [[d(0), a, b], [d(1), c, e]]
}

#[test]
fn equality_is_counterexample_only_in_full_inclusive_projection() {
    for inclusive in [false, true] {
        let file = plan(false, inclusive);
        let s = bind(&file, Scope::Point(&EDGE));
        let mut data = point(&s, &EDGE, inclusive);
        let expected = if inclusive {
            Outcome::Counterexample {
                slot: 1,
                component: 0,
                arm: Then,
                point_result: Some(12),
            }
        } else {
            Outcome::NoViolationAtPoint
        };
        assert_eq!(replay(&s, &data), Ok(expected));
        let unrestricted = bind(&file, Scope::All);
        assert_eq!(
            replay(&unrestricted, &data).unwrap_err().error,
            Failure::Packet(Wire::WrongInputOrEncoding)
        );
        let old = plan(false, !inclusive);
        assert_eq!(
            replay(&bind(&old, Scope::Point(&EDGE)), &data)
                .unwrap_err()
                .error,
            Failure::Packet(Wire::WrongInputOrEncoding)
        );
        // The last arm remains mandatory after a valid SAT model.
        data[1][2] = issue(&s, 1, Violation(Else), &[Cycle(&[F(18)]); 71]);
        assert_eq!(
            replay(&s, &data).unwrap_err().error,
            Failure::Packet(Wire::Replay(Branch::Coverage))
        );
        let restricted = plan(true, inclusive);
        let narrow = bind(&restricted, Scope::Point(&EDGE));
        let certificate = |slot| {
            issue(
                &narrow,
                slot,
                Domain,
                &[Cycle(&[F(8), R(15), F(12)]), Cycle(&[F(8), R(12), F(15)])],
            )
        };
        let packets = [certificate(0), certificate(1)];
        let sent: Box<[_]> = narrow
            .obligations()
            .enumerate()
            .map(|(i, (selector, _))| Submission {
                selector,
                domain: &packets[i],
                arms: &[],
            })
            .collect();
        assert_eq!(narrow.replay(&sent), Ok(Outcome::OutsideDomain));
        assert_eq!(
            narrow.replay(&sent[..1]).unwrap_err().error,
            Failure::Missing
        );
        let mut extra = sent;
        let tail = [data[0][1].as_ref()];
        extra[0].arms = &tail;
        assert_eq!(narrow.replay(&extra).unwrap_err().error, Failure::Trailing);
    }
}

#[test]
fn opposite_sides_of_expiry_and_bool_scope_are_distinct() {
    let f = plan(false, false);
    let live = bind(&f, Scope::Point(&LIVE));
    let late = bind(&f, Scope::Point(&LATE));
    let first = point(&live, &LIVE, false);
    let last = point(&late, &LATE, false);
    assert_eq!(replay(&live, &first), Ok(Outcome::NoViolationAtPoint));
    assert_eq!(replay(&late, &last), Ok(Outcome::NoViolationAtPoint));
    assert_eq!(
        replay(&late, &first).unwrap_err().error,
        Failure::Packet(Wire::WrongInputOrEncoding)
    );
    let mut invalid = EDGE;
    invalid[0] = 2;
    assert!(matches!(
        Split::from_selection(f.selections().next().unwrap(), Scope::Point(&invalid)),
        Err(Failure::Unsupported)
    ));
    assert!(matches!(
        Split::from_selection(f.selections().next().unwrap(), Scope::Point(&EDGE[..7])),
        Err(Failure::Missing)
    ));
}

#[test]
fn no_result_alias_in_antecedent_and_no_other_body_in_split() {
    let source = renew_source(false, false);
    let changed = source.replace(
        "!(has_holder && holder_id == req_owner",
        "!(has_holder && result == req_owner",
    );
    let file = FilePlan::prepare(changed.as_str(), Only(&[NAME])).unwrap();
    assert!(matches!(
        Split::from_selection(file.selections().next().unwrap(), Scope::All),
        Err(Failure::Source(
            verum_source_proof::guard_intent::Error::Unsupported
        ))
    ));
    let f = FilePlan::prepare(source.as_str(), Only(&["acquire_deadline"])).unwrap();
    assert!(matches!(
        Split::from_selection(f.selections().next().unwrap(), Scope::All),
        Err(Failure::Unsupported)
    ));
}

#[test]
fn equal_formulas_do_not_move_a_missing_selector_or_arm() {
    let source = r#"@verify(formal)
fn choose(enabled: Bool, x: Int) -> Int
    ensures result >= 0 && result >= 0
    ensures result >= 0
{ if enabled { x } else { x } }
"#;
    let file = FilePlan::prepare(source, Only(&["choose"])).unwrap();
    let s = bind(&file, Scope::All);
    let keys: Box<[_]> = s.obligations().map(|(key, _)| key).collect();
    assert_eq!(keys.len(), 3);
    assert_ne!(keys[0].id, keys[1].id);
    let packets: [[Packet; 3]; 3] = std::array::from_fn(|i| {
        [
            issue(&s, i, Domain, &[Model(&[1, -1])]),
            issue(&s, i, Violation(Then), &[Model(&[1, -1])]),
            issue(&s, i, Violation(Else), &[Model(&[0, -1])]),
        ]
    });
    let arms: [[&[u8]; 2]; 3] = std::array::from_fn(|i| [&*packets[i][1], &*packets[i][2]]);
    let rows: [Submission<'_>; 3] = std::array::from_fn(|i| Submission {
        selector: keys[i],
        domain: &packets[i][0],
        arms: &arms[i],
    });
    assert_eq!(
        s.replay(&rows),
        Ok(Outcome::Counterexample {
            slot: 0,
            component: 0,
            arm: Then,
            point_result: None,
        })
    );
    let [a, b, c] = rows;
    let refuse = |items: &[Submission<'_>], ordinal, query, error| {
        assert_eq!(
            s.replay(items),
            Err(Rejection {
                ordinal,
                query,
                error
            })
        );
    };
    refuse(&[b, c], 0, None, Failure::Missing);
    refuse(&[a, c], 1, None, Failure::Missing);
    refuse(&[a, b], 2, None, Failure::Missing);
    refuse(&[b, a], 0, None, Failure::TraceMismatch);
    refuse(&[a, a], 1, None, Failure::TraceMismatch);
    let mut wrong = b;
    wrong.selector.id = a.selector.id;
    refuse(&[a, wrong], 1, None, Failure::TraceMismatch);

    // The first checked counterexample cannot cover a later gap. Keep the
    // expected address and distinguish an invalid prefix from a missing tail.
    let last = |tail: &[&[u8]], arm, error| {
        refuse(
            &[a, b, Submission { arms: tail, ..c }],
            2,
            Some(Violation(arm)),
            error,
        );
    };
    let mismatch = Failure::Packet(Wire::WrongInputOrEncoding);
    last(&[], Then, Failure::Missing);
    last(&c.arms[..1], Else, Failure::Missing);
    last(&c.arms[1..], Then, mismatch);
    last(&b.arms[..1], Then, mismatch);
    last(b.arms, Then, mismatch);
}
