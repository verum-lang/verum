//! Exact mathematical Int obligations, never a sampled set of arguments.
//! All certificates below are explicit; no guest execution or solver call.
use super::{Case, Cycle, Error, F, MISMATCH, Model, R, ReplayError, SOURCE, build_integer, wire};
use verum_proof::{
    difference::Evidence,
    difference_branch::{
        Atom::{Eq, Le, Lt},
        Term::{Int, Var},
    },
};
use verum_source_proof::guard_intent::plan::difference::symbolic::{
    Arm::{Direct, Else, Then},
    Outcome,
    Query::{self, Domain, Violation},
    Symbolic,
};

fn packet(source: &str, slot: usize, q: Query, proofs: &[Evidence<'_>]) -> Box<[u8]> {
    let plan = build_integer(source, "cap").unwrap();
    let sender = Symbolic::prepare(source, &plan, &plan, slot, 0).unwrap();
    let cases: Box<[_]> = proofs
        .iter()
        .enumerate()
        .map(|(index, &evidence)| Case { index, evidence })
        .collect();
    sender
        .with_request(q, |input| {
            serde_json::to_vec(&wire::packet(input, &cases))
                .unwrap()
                .into_boxed_slice()
        })
        .unwrap()
}

#[test]
fn an_unfixed_minimum_requires_both_guards_and_all_denials() {
    let source = SOURCE.replace("{ 1 }", "{ if ttl < remaining { ttl } else { remaining } }");
    let approved = build_integer(&source, "cap").unwrap();
    let reported = build_integer(&source, "cap").unwrap();
    let check = Symbolic::prepare(&source, &approved, &reported, 2, 0).unwrap();
    assert_eq!(check.arms(), &[Then, Else]);
    check
        .with_request(Domain, |q| {
            assert_eq!(q.variables.len(), 3);
            assert_eq!(q.rows.len(), 2);
            assert_eq!(q.rows[0].any, &[Lt(Int(0), Var(0))]);
            assert_eq!(q.rows[1].any, &[Le(Int(0), Var(1))]);
            assert!(q.rows.iter().all(|r| r.label.starts_with("requires:")));
        })
        .unwrap();
    for (arm, rhs, guard) in [
        (Then, Var(0), Lt(Var(0), Var(1))),
        (Else, Var(1), Le(Var(1), Var(0))),
    ] {
        check
            .with_request(Violation(arm), |q| {
                assert_eq!(q.rows.len(), 5);
                assert_eq!(q.rows[2].any, &[Eq(Var(2), rhs)]);
                assert_eq!(q.rows[3].any, &[guard]);
                assert_eq!(q.rows[4].any, &[Lt(Var(1), Var(2))]);
            })
            .unwrap();
    }
    let domain = packet(&source, 2, Domain, &[Model(&[1, 0, -71])]);
    let yes = packet(&source, 2, Violation(Then), &[Cycle(&[F(2), F(4), F(3)])]);
    let no = packet(&source, 2, Violation(Else), &[Cycle(&[F(2), F(4)])]);
    assert_eq!(
        check.replay(&domain, &[&yes, &no]),
        Ok(Outcome::NoViolationInDomain)
    );
    assert_eq!(
        check.replay(&domain, &[&yes]),
        Err(ReplayError::Projection(Error::Missing))
    );
    assert_eq!(check.replay(&domain, &[&no, &yes]), Err(MISMATCH));
    assert_eq!(check.replay(&domain, &[&yes, &yes]), Err(MISMATCH));
    assert_eq!(
        check.replay(&domain, &[&yes, &no, &no]),
        Err(ReplayError::TrailingPacket)
    );
    let changed = source.replace("remaining >= 0", "remaining > 0");
    let stale = packet(&changed, 2, Violation(Then), &[Cycle(&[F(2), F(4), F(3)])]);
    assert_eq!(check.replay(&domain, &[&stale, &no]), Err(MISMATCH));

    // Negating the two endpoint alternatives creates two Ne rows. Even
    // with both body arms present, every inner case must be accounted for.
    let either = Symbolic::prepare(&source, &approved, &reported, 1, 0).unwrap();
    let d = packet(&source, 1, Domain, &[Model(&[2, 3, 0])]);
    let forward = Cycle(&[F(4), R(2)]);
    let reverse = Cycle(&[F(4), F(2)]);
    let yes = packet(
        &source,
        1,
        Violation(Then),
        &[forward, reverse, forward, reverse],
    );
    let c = Cycle(&[F(5), R(2)]);
    let r = Cycle(&[F(5), F(2)]);
    let no = packet(&source, 1, Violation(Else), &[c, c, r, r]);
    assert_eq!(
        either.replay(&d, &[&yes, &no]),
        Ok(Outcome::NoViolationInDomain)
    );
    let short = packet(&source, 1, Violation(Else), &[c, c, r]);
    assert!(matches!(
        either.replay(&d, &[&yes, &short]),
        Err(ReplayError::Packet(wire::Error::Replay(
            super::BranchError::Coverage
        )))
    ));
    assert_eq!(either.replay(&domain, &[&yes, &no]), Err(MISMATCH));
}

#[test]
fn an_early_model_never_hides_an_unsubmitted_else() {
    let source = SOURCE.replace("{ 1 }", "{ if ttl > remaining { ttl } else { remaining } }");
    let p = build_integer(&source, "cap").unwrap();
    let check = Symbolic::prepare(&source, &p, &p, 2, 0).unwrap();
    let domain = packet(&source, 2, Domain, &[Model(&[2, 2, 0])]);
    let yes = packet(&source, 2, Violation(Then), &[Model(&[1, 0, 1])]);
    let no = packet(&source, 2, Violation(Else), &[Cycle(&[F(2), F(4)])]);
    assert!(check.replay(&domain, &[&yes]).is_err());
    assert_eq!(
        check.replay(&domain, &[&yes, &no]),
        Ok(Outcome::Counterexample(Then))
    );
}

#[test]
fn negative_arguments_and_an_empty_domain_are_both_explicit() {
    let source = r#"@verify(formal)
fn cap(x: Int) -> Int
ensures result >= 0
{ x }"#;
    let p = build_integer(source, "cap").unwrap();
    let check = Symbolic::prepare(source, &p, &p, 0, 0).unwrap();
    let domain = packet(source, 0, Domain, &[Model(&[-1, 20])]);
    let negative = packet(source, 0, Violation(Direct), &[Model(&[-1, -1])]);
    assert_eq!(
        check.replay(&domain, &[&negative]),
        Ok(Outcome::Counterexample(Direct))
    );
    let impossible = source.replace("ensures", "requires x > 0 && x <= 0\nensures");
    let p = build_integer(&impossible, "cap").unwrap();
    let empty = Symbolic::prepare(&impossible, &p, &p, 0, 0).unwrap();
    let clash = packet(&impossible, 0, Domain, &[Cycle(&[F(0), F(1)])]);
    assert_eq!(empty.replay(&clash, &[]), Ok(Outcome::EmptyDomain));
    assert_eq!(
        empty.replay(&clash, &[&negative]),
        Err(ReplayError::TrailingPacket)
    );
    let add = SOURCE.replace("{ 1 }", "{ ttl + remaining }");
    let other = build_integer(&add, "cap").unwrap();
    assert!(matches!(
        Symbolic::prepare(&add, &other, &other, 0, 0),
        Err(Error::Unsupported)
    ));
}

#[test]
fn even_identical_argument_free_rows_cannot_reuse_a_point_packet() {
    let source = r#"@verify(formal)
fn cap() -> Int
ensures result >= 0
{ 1 }"#;
    let p = build_integer(source, "cap").unwrap();
    let check = Symbolic::prepare(source, &p, &p, 0, 0).unwrap();
    let d = packet(source, 0, Domain, &[Model(&[0])]);
    let v = packet(source, 0, Violation(Direct), &[Cycle(&[R(0), F(1)])]);
    assert_eq!(check.replay(&d, &[&v]), Ok(Outcome::NoViolationInDomain));
    let stale = super::issue(
        source,
        &[],
        super::Query::Domain,
        &[Case {
            index: 0,
            evidence: Model(&[0]),
        }],
    );
    assert_eq!(check.replay(&stale, &[&v]), Err(MISMATCH));
}

#[test]
fn an_unreachable_else_still_needs_evidence_and_does_not_empty_the_domain() {
    use verum_proof::difference::Failure::NonnegativeCycle;
    let wide = SOURCE.replace("{ 1 }", "{ if remaining > 0 { remaining } else { ttl } }");
    let narrow = wide.replace("remaining >= 0", "remaining > 0");
    for source in [&narrow, &wide] {
        let p = build_integer(source, "cap").unwrap();
        let check = Symbolic::prepare(source, &p, &p, 2, 0).unwrap();
        let domain = packet(source, 2, Domain, &[Model(&[1, 1, -71])]);
        let yes = packet(source, 2, Violation(Then), &[Cycle(&[F(2), F(4)])]);
        assert_eq!(
            check.replay(&domain, &[&yes]),
            Err(ReplayError::Projection(Error::Missing))
        );
        // Only the premise and the Else guard participate. No body or
        // denial edge is needed. This does not witness execution of Else.
        let no = packet(source, 2, Violation(Else), &[Cycle(&[F(1), F(3)])]);
        let result = check.replay(&domain, &[&yes, &no]);
        let boundary = packet(source, 2, Violation(Else), &[Model(&[1, 0, 1])]);
        if source == &narrow {
            assert_eq!(result, Ok(Outcome::NoViolationInDomain));
            assert_eq!(
                check.replay(&domain, &[&yes, &boundary]),
                Err(ReplayError::Packet(wire::Error::Replay(
                    super::BranchError::Branch(0, verum_proof::difference::Failure::FalseRow(1))
                )))
            );
        } else {
            // On widening only the premise, the cycle weighs zero.
            assert_eq!(
                result,
                Err(ReplayError::Packet(wire::Error::Replay(
                    super::BranchError::Branch(0, NonnegativeCycle)
                )))
            );
            assert_eq!(
                check.replay(&domain, &[&yes, &boundary]),
                Ok(Outcome::Counterexample(Else))
            );
        }
    }
    let impossible = narrow.replace(
        "remaining > 0\nensures",
        "remaining > 0 && remaining <= 0\nensures",
    );
    let p = build_integer(&impossible, "cap").unwrap();
    let empty = Symbolic::prepare(&impossible, &p, &p, 2, 0).unwrap();
    let clash = packet(&impossible, 2, Domain, &[Cycle(&[F(1), F(2)])]);
    assert_eq!(empty.replay(&clash, &[]), Ok(Outcome::EmptyDomain));
}
