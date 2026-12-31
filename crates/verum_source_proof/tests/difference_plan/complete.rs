//! Whole-function obligations with one domain and two violation packets
//! per occurrence. Produce evidence with the original single-component API.
use super::{Case, Cycle, Error, F, MISMATCH, Model, R, ReplayError, build_integer, wire};
use verum_proof::{admission::MAX_BYTES, difference::Evidence};
use verum_source_proof::guard_intent::plan::difference::symbolic::{
    Arm::{Else, Then},
    Complete, CompleteError, CompleteOutcome,
    Query::{self, Domain, Violation},
    Submission, Symbolic,
};

const MINIMUM: &str = r#"@verify(formal)
fn cap(ttl: Int, remaining: Int) -> Int
requires ttl > 0 && remaining >= 0
ensures 0 <= result && result <= ttl && result <= remaining
ensures result == ttl || result == remaining
{ if ttl < remaining { ttl } else { remaining } }"#;

type Packet = Box<[u8]>;

fn send(
    source: &str,
    slot: usize,
    component: usize,
    yes: &[Evidence<'_>],
    no: &[Evidence<'_>],
) -> [Packet; 3] {
    let p = build_integer(source, "cap").unwrap();
    let sender = Symbolic::prepare(source, &p, &p, slot, component).unwrap();
    let packet = |query: Query, proofs: &[Evidence<'_>]| {
        let cases: Box<[_]> = proofs
            .iter()
            .enumerate()
            .map(|(index, &evidence)| Case { index, evidence })
            .collect();
        sender
            .with_request(query, |request| {
                serde_json::to_vec(&wire::packet(request, &cases))
                    .unwrap()
                    .into_boxed_slice()
            })
            .unwrap()
    };
    [
        packet(Domain, &[Model(&[1, 0, -17])]),
        packet(Violation(Then), yes),
        packet(Violation(Else), no),
    ]
}

#[test]
fn all_occurrences_are_checked_even_after_a_counterexample() {
    let false_first = MINIMUM.replace("0 <= result", "result < 0");
    for source in [MINIMUM, false_first.as_str()] {
        let approved = build_integer(source, "cap").unwrap();
        let reported = build_integer(source, "cap").unwrap();
        let check = Complete::prepare(source, &approved, &reported).unwrap();
        let selectors: Box<[_]> = check.selectors().collect();
        assert_eq!(selectors.len(), 4);
        assert_eq!(check.arms(), &[Then, Else]);
        for (s, (slot, part)) in selectors.iter().zip([(0, 0), (0, 1), (0, 2), (1, 0)]) {
            assert_eq!((s.slot, s.component), (slot, part));
            assert_eq!(s.id, approved.ensures[slot].conjuncts[part].id.as_str());
        }
        let (first, expected) = if source == MINIMUM {
            (
                send(
                    source,
                    0,
                    0,
                    &[Cycle(&[F(4), R(2), F(0)])],
                    &[Cycle(&[F(4), R(2), F(1)])],
                ),
                CompleteOutcome::NoViolationInDomain,
            )
        } else {
            (
                send(source, 0, 0, &[Model(&[1, 2, 1])], &[Model(&[1, 0, 0])]),
                CompleteOutcome::Counterexample {
                    slot: 0,
                    component: 0,
                    arm: Then,
                },
            )
        };
        let direct = Cycle(&[F(2), F(4)]);
        let via_guard = Cycle(&[F(2), F(4), F(3)]);
        let a = Cycle(&[F(4), R(2)]);
        let b = Cycle(&[F(4), F(2)]);
        let c = Cycle(&[F(5), R(2)]);
        let d = Cycle(&[F(5), F(2)]);
        let packets = [
            first,
            send(source, 0, 1, &[direct], &[via_guard]),
            send(source, 0, 2, &[via_guard], &[direct]),
            send(source, 1, 0, &[a, b, a, b], &[c, c, d, d]),
        ];
        let arms: [[&[u8]; 2]; 4] =
            std::array::from_fn(|i| [packets[i][1].as_ref(), packets[i][2].as_ref()]);
        let items: [Submission<'_>; 4] = std::array::from_fn(|i| Submission {
            selector: selectors[i],
            domain: &packets[i][0],
            violations: &arms[i],
        });
        assert_eq!(check.replay(&items), Ok(expected));
        assert_eq!(
            check.replay(&items[..3]),
            Err(CompleteError::Count {
                expected: 4,
                received: 3
            })
        );
        let mut wrong = items;
        wrong[3] = items[2];
        assert_eq!(
            check.replay(&wrong),
            Err(CompleteError::Selector { ordinal: 3 })
        );
        let mut wrong = items;
        wrong.swap(1, 2);
        assert_eq!(
            check.replay(&wrong),
            Err(CompleteError::Selector { ordinal: 1 })
        );
        let mut wrong = items;
        wrong[1].selector.id = items[2].selector.id;
        assert_eq!(
            check.replay(&wrong),
            Err(CompleteError::Selector { ordinal: 1 })
        );
        assert_eq!(
            check.with_request(wrong[1].selector, Domain, |_| ()),
            Err(Error::ChangedRoot)
        );
        let mut wrong = items;
        wrong[3].domain = items[0].domain;
        assert_eq!(
            check.replay(&wrong),
            Err(CompleteError::Component {
                ordinal: 3,
                error: MISMATCH
            })
        );
        let mut wrong = items;
        wrong[3].violations = &arms[3][..1];
        assert_eq!(
            check.replay(&wrong),
            Err(CompleteError::Component {
                ordinal: 3,
                error: ReplayError::Projection(Error::Missing),
            })
        );
        // Malformed but individually within the byte limit. The first three
        // bundles must already have spent part of the common allowance.
        let large: Packet = std::iter::repeat_n(b' ', MAX_BYTES).collect();
        let final_arms = [arms[3][0], large.as_ref()];
        let mut wrong = items;
        wrong[3].violations = &final_arms;
        assert_eq!(
            check.replay(&wrong),
            Err(CompleteError::Component {
                ordinal: 3,
                error: ReplayError::Packet(wire::Error::ResourceExhausted),
            })
        );
    }
}

#[test]
fn empty_domain_still_requires_the_full_inventory_and_an_unsupported_tail_is_fatal() {
    let source = MINIMUM.replace("ttl > 0", "ttl > 0 && ttl <= 0");
    let p = build_integer(&source, "cap").unwrap();
    let check = Complete::prepare(&source, &p, &p).unwrap();
    let cases = [Case {
        index: 0,
        evidence: Cycle(&[F(0), F(1)]),
    }];
    let domain: Box<[_]> = check
        .selectors()
        .map(|selector| {
            check
                .with_request(selector, Domain, |q| {
                    serde_json::to_vec(&wire::packet(q, &cases)).unwrap()
                })
                .unwrap()
        })
        .collect();
    let items: Box<[_]> = check
        .selectors()
        .zip(domain.iter())
        .map(|(selector, bytes)| Submission {
            selector,
            domain: bytes.as_slice(),
            violations: &[],
        })
        .collect();
    assert_eq!(check.replay(&items), Ok(CompleteOutcome::EmptyDomain));
    assert!(matches!(
        check.replay(&items[..1]),
        Err(CompleteError::Count { .. })
    ));

    let unsupported = MINIMUM.replace("result == remaining", "result == remaining + ttl");
    let p = build_integer(&unsupported, "cap").unwrap();
    assert!(Symbolic::prepare(&unsupported, &p, &p, 0, 0).is_ok());
    assert!(matches!(
        Complete::prepare(&unsupported, &p, &p),
        Err(Error::Unsupported)
    ));
}
