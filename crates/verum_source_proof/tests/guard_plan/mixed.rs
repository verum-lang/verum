//! Exact, independently supplied cycles for both arms of the pinned
//! mixed-input declaration. Each row index addresses the original request.
use super::SOURCE;
use verum_proof::{
    difference::{
        Evidence::{self, Cycle, Model},
        Failure,
        Step::{Forward as F, Reverse as R},
    },
    difference_branch::{
        Atom::{Eq, Le, Lt},
        Case, Error as Branch,
        Term::{Int, Shift, Var},
    },
    difference_branch_load::{self as wire, Error as Wire},
};
use verum_source_proof::guard_intent::{
    Error, Primitive,
    plan::{
        build_integer,
        difference::{
            BoundPlan, ReplayError,
            symbolic::{
                Arm::{Else, Then},
                Complete, CompleteError, CompleteOutcome, Outcome,
                Query::{self, Domain, Violation},
                Submission, Symbolic,
            },
        },
    },
};

const NAME: &str = "acquire_next_fence";
type Packet = Box<[u8]>;
const POINT: [i64; 6] = [0, 7, 9, 9, 1, -19];

fn issue(sender: &Symbolic<'_>, q: Query, proofs: &[Evidence<'_>]) -> Packet {
    let cases: Box<[_]> = proofs
        .iter()
        .enumerate()
        .map(|(index, &evidence)| Case { index, evidence })
        .collect();
    sender
        .with_request(q, |req| {
            serde_json::to_vec(&wire::packet(req, &cases))
                .unwrap()
                .into_boxed_slice()
        })
        .unwrap()
}

#[test]
fn exact_mixed_domain_and_all_guard_alternatives() {
    let approved = build_integer(SOURCE, NAME).unwrap();
    let reported = build_integer(SOURCE, NAME).unwrap();
    let all = Complete::prepare(SOURCE, &approved, &reported).unwrap();
    let selectors: Box<[_]> = all.selectors().collect();
    assert_eq!(selectors.len(), 3);
    assert_eq!(all.arms(), &[Then, Else]);
    assert_eq!(approved.context.parameters[0].1, Primitive::Bool);
    // A Bool in the symbolic wire does not enable untyped point binding.
    assert!(matches!(
        BoundPlan::bind(SOURCE, &approved, &reported, &POINT[..5]),
        Err(Error::Unsupported)
    ));
    let mut forged = reported.clone();
    forged.context.parameters[0].1 = Primitive::Int;
    assert!(matches!(
        Complete::prepare(SOURCE, &approved, &forged),
        Err(Error::ChangedContext)
    ));

    all.with_request(selectors[0], Domain, |q| {
        assert_eq!(q.rows.len(), 8);
        assert_eq!(q.rows[0].any, &[Le(Int(0), Var(0))]);
        assert_eq!(q.rows[1].any, &[Le(Var(0), Int(1))]);
        assert!(
            q.rows[2..]
                .iter()
                .all(|row| row.label.starts_with("requires:"))
        );
    })
    .unwrap();
    all.with_request(selectors[0], Violation(Then), |q| {
        assert_eq!(q.rows[8].any, &[Eq(Var(5), Var(1))]);
        assert_eq!(q.rows[9].any, &[Lt(Int(0), Var(0))]);
        assert_eq!(q.rows[10].any, &[Lt(Var(3), Var(2))]);
        assert_eq!(q.rows[11].any, &[Le(Var(0), Int(0)), Le(Var(2), Var(3))]);
    })
    .unwrap();
    all.with_request(selectors[0], Violation(Else), |q| {
        assert_eq!(q.rows[8].any, &[Eq(Var(5), Shift(1, 1))]);
        assert_eq!(q.rows[9].any, &[Le(Var(0), Int(0)), Le(Var(2), Var(3))]);
    })
    .unwrap();

    let send = |slot, yes: &[Evidence<'_>], no: &[Evidence<'_>]| {
        let sender = Symbolic::prepare(SOURCE, &reported, &reported, slot, 0).unwrap();
        [
            issue(&sender, Domain, &[Model(&POINT)]),
            issue(&sender, Violation(Then), yes),
            issue(&sender, Violation(Else), no),
        ]
    };
    // First active disjunction varies fastest. For ensures 0 the Then
    // antecedent conflicts with the guard. Else returns exactly fence+1.
    let h = Cycle(&[F(9), F(11)]);
    let t = Cycle(&[F(10), F(11)]);
    let lower = Cycle(&[F(11), R(8)]);
    let upper = Cycle(&[F(11), F(8)]);
    let absent = Cycle(&[F(9), F(10)]);
    let expired = Cycle(&[F(9), F(11)]);
    let packets = [
        send(
            0,
            &[h, t, h, t],
            &[lower, lower, lower, lower, upper, upper, upper, upper],
        ),
        send(
            1,
            &[Cycle(&[F(13), R(8)]), Cycle(&[F(13), F(8)])],
            &[absent, expired, absent, expired],
        ),
        send(2, &[lower], &[Cycle(&[F(10), R(8)]); 2]),
    ];
    let arms: [[&[u8]; 2]; 3] =
        std::array::from_fn(|i| [packets[i][1].as_ref(), packets[i][2].as_ref()]);
    let submitted: [Submission<'_>; 3] = std::array::from_fn(|i| Submission {
        selector: selectors[i],
        domain: &packets[i][0],
        violations: &arms[i],
    });
    assert_eq!(
        all.replay(&submitted),
        Ok(CompleteOutcome::NoViolationInDomain)
    );
    let sender = Symbolic::prepare(SOURCE, &reported, &reported, 0, 0).unwrap();
    let short = issue(
        &sender,
        Violation(Else),
        &[lower, lower, lower, lower, upper, upper, upper],
    );
    let missing = [arms[0][0], short.as_ref()];
    let mut bad = submitted;
    bad[0].violations = &missing;
    assert_eq!(
        all.replay(&bad),
        Err(CompleteError::Component {
            ordinal: 0,
            error: ReplayError::Packet(Wire::Replay(Branch::Coverage))
        })
    );
    for (bit, row) in [(-1, 0), (2, 1)] {
        let mut point = POINT;
        point[0] = bit;
        let domain = issue(&sender, Domain, &[Model(&point)]);
        assert_eq!(
            sender.replay(&domain, &arms[0]),
            Err(ReplayError::Packet(Wire::Replay(Branch::Branch(
                0,
                Failure::FalseRow(row)
            ))))
        );
    }
    assert_eq!(
        sender.replay(&packets[0][0], &[arms[0][1], arms[0][0]]),
        Err(ReplayError::Packet(Wire::WrongInputOrEncoding))
    );
}

#[test]
fn weakened_guard_has_a_real_boundary_counterexample() {
    let changed = SOURCE.replacen("if has_holder && now < expires_at {", "if has_holder {", 1);
    let p = build_integer(&changed, NAME).unwrap();
    let old = build_integer(SOURCE, NAME).unwrap();
    let original = Symbolic::prepare(SOURCE, &old, &old, 0, 0).unwrap();
    let check = Symbolic::prepare(&changed, &p, &p, 0, 0).unwrap();
    let d = issue(&check, Domain, &[Model(&POINT)]);
    assert_eq!(
        original.replay(&d, &[]),
        Err(ReplayError::Packet(Wire::WrongInputOrEncoding))
    );
    // At equality of now and expires_at, a holder alone cannot keep 7.
    let h = Cycle(&[F(9), F(10)]);
    let y = issue(
        &check,
        Violation(Then),
        &[h, Model(&[1, 7, 9, 9, 1, 7]), h, Cycle(&[F(11), F(8)])],
    );
    let a = Cycle(&[F(11), R(8)]);
    let b = Cycle(&[F(11), F(8)]);
    let n = issue(&check, Violation(Else), &[a, a, b, b]);
    assert_eq!(
        check.replay(&d, &[&y, &n]),
        Ok(Outcome::Counterexample(Then))
    );
    assert_eq!(
        check.replay(&d, &[&y]),
        Err(ReplayError::Projection(Error::Missing))
    );
    for name in ["acquire_deadline", "renew_deadline"] {
        let plan = build_integer(SOURCE, name).unwrap();
        assert!(matches!(
            Complete::prepare(SOURCE, &plan, &plan),
            Err(Error::Unsupported)
        ));
    }
}

/// Independently interpret the issued rows. Include illegal encodings
/// for both bits. The proof tests still require coverage over all Int.
#[test]
fn two_bits_domain_and_both_denials_match_the_source_table() {
    use verum_proof::difference_branch::{Atom, Term};
    let source = r#"@verify(formal)
fn choose(a: Bool, x: Int, b: Bool) -> Int
    requires a || b
    ensures (a && !b) -> result == 1 + x
    ensures (!a || b) -> result != x
{ if !a || b { x } else { x + 1 } }
"#;
    let plan = build_integer(source, "choose").unwrap();
    let all = Complete::prepare(source, &plan, &plan).unwrap();
    let mut inspected = 0;
    for target in all.selectors() {
        for query in [Domain, Violation(Then), Violation(Else)] {
            all.with_request(target, query, |request| {
                for a in -1..=2 {
                    for b in -1..=2 {
                        for x in -1..=1 {
                            for y in -2..=2 {
                                let val = |i: u16| [a, x, b, y][usize::from(i)];
                                let read = |term| match term {
                                    Int(k) => k,
                                    Var(i) => val(i),
                                    Shift(i, k) => val(i) + k,
                                    Term::Difference(..) => panic!("unexpected form"),
                                };
                                let answer = request.rows.iter().all(|row| {
                                    row.any.iter().any(|atom| match *atom {
                                        Eq(l, r) => read(l) == read(r),
                                        Atom::Ne(l, r) => read(l) != read(r),
                                        Lt(l, r) => read(l) < read(r),
                                        Le(l, r) => read(l) <= read(r),
                                    })
                                });
                                let domain =
                                    matches!(a, 0 | 1) && matches!(b, 0 | 1) && (a == 1 || b == 1);
                                let guard = a == 0 || b == 1;
                                let denial = if target.slot == 0 {
                                    a == 1 && b == 0 && y != 1 + x
                                } else {
                                    guard && y == x
                                };
                                let expected = domain
                                    && match query {
                                        Domain => true,
                                        Violation(Then) => guard && y == x && denial,
                                        Violation(Else) => !guard && y == x + 1 && denial,
                                        _ => unreachable!(),
                                    };
                                assert_eq!(
                                    answer, expected,
                                    "{query:?} {target:?} {a} {b} {x} {y}"
                                );
                                inspected += 1;
                            }
                        }
                    }
                }
            })
            .unwrap();
        }
    }
    assert_eq!(inspected, 1440);
}
