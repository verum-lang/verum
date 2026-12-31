//! Stored packets use the signed difference reader; no search is involved.
use super::SOURCE;
use serde_json::{Value, json};
use verum_proof::{
    difference::{
        Evidence::{self, Cycle, Model},
        Step::Forward as F,
    },
    difference_branch::{
        Atom::{Le, Lt, Ne},
        Case, Error as Branch,
        Term::{Int, Var},
    },
    difference_branch_load::{self as wire, Error as Wire},
};
use verum_source_proof::guard_intent::{
    Error,
    plan::{
        build_integer,
        difference::{
            affine::{
                Elimination, Failure,
                Query::{self, Domain, Violation},
            },
            symbolic::{Arm::Direct, Outcome},
        },
    },
};
const NAME: &str = "acquire_deadline";

fn send(check: &Elimination<'_>, q: Query, proofs: &[Evidence<'_>]) -> Box<[u8]> {
    let cases: Box<[_]> = proofs
        .iter()
        .enumerate()
        .map(|(index, &evidence)| Case { index, evidence })
        .collect();
    check
        .with_request(q, |request| {
            serde_json::to_vec(&wire::packet(request, &cases))
                .unwrap()
                .into_boxed_slice()
        })
        .unwrap()
}

#[test]
fn all_three_residuals_use_only_source_inputs() {
    let approved = build_integer(SOURCE, NAME).unwrap();
    let sender = build_integer(SOURCE, NAME).unwrap();
    let premise = &approved.input_domain.premise_ids[0];
    let expected = [
        Ne(Int(0), Int(0)),
        Le(Var(1), Int(0)),
        Lt(Int(3600), Var(1)),
    ];
    let proof: &[&[Evidence<'_>]] = &[
        &[Cycle(&[F(4)]), Cycle(&[F(4)])],
        &[Cycle(&[F(2), F(4)])],
        &[Cycle(&[F(3), F(4)])],
    ];
    for component in 0..3 {
        let check = Elimination::prepare(SOURCE, &approved, &sender, 0, component).unwrap();
        let producer = Elimination::prepare(SOURCE, &sender, &sender, 0, component).unwrap();
        let trace: Value = serde_json::from_slice(check.trace()).unwrap();
        assert_eq!(trace["domain"], json!(approved.input_domain));
        assert_eq!(
            trace["definition"]["form"]["coefficients"],
            json!([1, 1, 0])
        );
        assert_eq!(
            trace["selector"]["id"],
            approved.ensures[0].conjuncts[component].id.as_str()
        );
        assert_eq!(
            trace["steps"][4]["reduced"]["coefficients"],
            if component == 0 {
                json!([0, 0, 0])
            } else {
                json!([0, 1, 0])
            }
        );
        for (i, (start, end)) in [(0, 3), (3, 6), (7, 10), (11, 14)].into_iter().enumerate() {
            assert_eq!(trace["labels"][i], format!("requires:{premise}:{i}"));
            assert_eq!(
                trace["steps"][i]["postfix"],
                json!({"start":start,"end":end})
            );
        }
        check
            .with_request(Domain, |q| {
                assert_eq!(q.variables.len(), 2);
                assert_eq!(q.rows.len(), 4);
                assert_eq!(q.rows[2].any, &[Le(Int(1), Var(1))]);
            })
            .unwrap();
        check
            .with_request(Violation, |q| {
                assert_eq!(q.rows.len(), 5);
                assert_eq!(q.rows[4].any, &[expected[component]]);
            })
            .unwrap();
        let domain = send(&producer, Domain, &[Model(&[5, 3600])]);
        let denied = send(&producer, Violation, proof[component]);
        assert_eq!(
            check.replay(producer.trace(), &domain, Some(&denied)),
            Ok(Outcome::NoViolationInDomain)
        );
        assert_eq!(
            check.replay(check.trace(), &domain, None),
            Err(Failure::Missing)
        );
        if component == 0 {
            let short = send(&producer, Violation, &[Cycle(&[F(4)])]);
            assert_eq!(
                check.replay(check.trace(), &domain, Some(&short)),
                Err(Failure::Packet(Wire::Replay(Branch::Coverage)))
            );
        }
    }
}

#[test]
fn trace_tampering_domain_and_wrong_component_are_detected() {
    let p = build_integer(SOURCE, NAME).unwrap();
    let gate = Elimination::prepare(SOURCE, &p, &p, 0, 1).unwrap();
    let d = send(&gate, Domain, &[Model(&[100, 1])]);
    let v = send(&gate, Violation, &[Cycle(&[F(2), F(4)])]);
    for (path, bad_value) in [
        ("/definition/form/coefficients/1", json!(0)),
        ("/steps/2/postfix/start", json!(0)),
        ("/steps/4/reduced/coefficients/0", json!(1)),
        ("/labels/0", json!("requires:other:0")),
        ("/domain/id", json!("another-domain")),
    ] {
        let mut bad: Value = serde_json::from_slice(gate.trace()).unwrap();
        *bad.pointer_mut(path).unwrap() = bad_value;
        let bytes = serde_json::to_vec(&bad).unwrap();
        assert_eq!(
            gate.replay(&bytes, &d, Some(&v)),
            Err(Failure::TraceMismatch)
        );
    }
    let adjacent = Elimination::prepare(SOURCE, &p, &p, 0, 2).unwrap();
    assert_eq!(
        adjacent.replay(adjacent.trace(), &d, Some(&v)),
        Err(Failure::Packet(Wire::WrongInputOrEncoding))
    );
    let changed = SOURCE.replace("ttl >= 1 && ttl <= 3600", "ttl >= 0 && ttl <= 3600");
    let q = build_integer(&changed, NAME).unwrap();
    assert!(matches!(
        Elimination::prepare(&changed, &p, &q, 0, 1),
        Err(Failure::Source(Error::ChangedContext))
    ));
    let other = Elimination::prepare(&changed, &q, &q, 0, 1).unwrap();
    let d = send(&other, Domain, &[Model(&[40, 0])]);
    let v = send(&other, Violation, &[Model(&[40, 0])]);
    assert_eq!(
        other.replay(other.trace(), &d, Some(&v)),
        Ok(Outcome::Counterexample(Direct))
    );
    assert_eq!(other.result_at(&[40, 0]), Ok(40));
    assert_eq!(
        gate.replay(gate.trace(), &d, Some(&v)),
        Err(Failure::Packet(Wire::WrongInputOrEncoding))
    );
}

#[test]
fn unsupported_residual_and_arithmetic_overflow_never_discharge_a_goal() {
    let changed = SOURCE.replace("result <= now + 3600", "result <= 3600");
    let p = build_integer(&changed, NAME).unwrap();
    assert!(matches!(
        Elimination::prepare(&changed, &p, &p, 0, 2),
        Err(Failure::NotDifference)
    ));
    let large = SOURCE.replacen(
        "\n    now + ttl\n}",
        "\n    now + ttl + 9223372036854775807 + 1\n}",
        1,
    );
    let p = build_integer(&large, NAME).unwrap();
    assert!(matches!(
        Elimination::prepare(&large, &p, &p, 0, 0),
        Err(Failure::ArithmeticRange)
    ));
    let empty = SOURCE.replace("ttl >= 1 && ttl <= 3600", "ttl >= 1 && ttl <= 0");
    let p = build_integer(&empty, NAME).unwrap();
    let gate = Elimination::prepare(&empty, &p, &p, 0, 0).unwrap();
    let d = send(&gate, Domain, &[Cycle(&[F(2), F(3)])]);
    assert_eq!(
        gate.replay(gate.trace(), &d, None),
        Ok(Outcome::EmptyDomain)
    );
    assert_eq!(
        gate.replay(gate.trace(), &d, Some(&d)),
        Err(Failure::Trailing)
    );
}
