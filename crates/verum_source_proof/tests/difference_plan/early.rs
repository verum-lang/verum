//! T6829. A fixed mathematical Int assignment and a fixed ordered plan.
//! Replay does not observe the compiler's execution or CLI status.
use super::{
    BoundPlan, BranchError, Case, Cycle, Error, F, MISMATCH, Model, PacketError, Query, R,
    ReplayError, Sat, Unsat, build_integer, wire,
};
use verum_proof::difference::Failure;
use verum_source_proof::guard_intent::plan::difference::{ComponentState, Outcome};

const CONTRACT: &str = r#"@verify(formal)
fn cap(ttl: Int, remaining: Int) -> Int
requires ttl > 0 && remaining >= 0
ensures 0 <= result && result <= ttl && result <= remaining
ensures result == ttl || result == remaining
{ BODY }"#;

const ORDER: [(usize, usize); 4] = [(0, 0), (0, 1), (0, 2), (1, 0)];
const PREMATURE: &str = "if remaining > 0 { 1 } else { 0 }";

fn violation((slot, component): (usize, usize)) -> Query<'static> {
    Query::Violation { slot, component }
}

// Rows 0,1 bind the two inputs, 2,3 hold the precondition, 4 is the
// equation for the chosen body. PREMATURE adds its guard at row 5.
// The last one or two rows deny the selected component.
// For the disjunction, the left disequality varies fastest.
fn proofs<'a>(body: &str, point: &'a [i64; 3], address: (usize, usize)) -> Box<[Case<'a>]> {
    let count = if address == (1, 0) { 4 } else { 1 };
    (0..count)
        .map(|index| {
            let evidence = match (body, address) {
                ("ttl", (0, 0)) => Cycle(&[F(5), R(4), R(0)]),
                ("ttl", (0, 1)) => Cycle(&[F(4), F(5)]),
                ("ttl", (0, 2)) => Model(point),
                ("ttl", (1, 0)) if index % 2 == 0 => Cycle(&[F(5), R(4)]),
                ("ttl", (1, 0)) => Cycle(&[F(4), F(5)]),

                ("remaining", (0, 0)) => Cycle(&[F(5), R(4), R(1)]),
                ("remaining", (0, 1)) => Model(point),
                ("remaining", (0, 2)) => Cycle(&[F(4), F(5)]),
                ("remaining", (1, 0)) if index < 2 => Cycle(&[F(6), R(4)]),
                ("remaining", (1, 0)) => Cycle(&[F(4), F(6)]),

                (PREMATURE, (0, 0)) => Cycle(&[F(6), R(4)]),
                (PREMATURE, (0, 1)) => Cycle(&[F(4), F(6), R(0)]),
                (PREMATURE, (0, 2)) => Cycle(&[F(4), F(6), R(1)]),
                (PREMATURE, (1, 0)) if index == 0 => Model(point),
                (PREMATURE, (1, 0)) if index == 2 => Cycle(&[F(4), F(7), R(1)]),
                (PREMATURE, (1, 0)) => Cycle(&[F(4), F(6), R(0)]),
                _ => panic!("unexpected fixture address"),
            };
            Case { index, evidence }
        })
        .collect()
}

fn issue(sender: &BoundPlan<'_>, query: Query<'_>, cases: &[Case<'_>]) -> Box<[u8]> {
    sender
        .with_request(query, |candidate| {
            serde_json::to_vec(&wire::packet(candidate, cases))
                .unwrap()
                .into_boxed_slice()
        })
        .unwrap()
}

#[test]
fn stop_on_first_violation_does_not_check_the_suffix() {
    for (body, point, first) in [
        ("ttl", [1, 0, 1], 2usize),
        ("remaining", [1, 2, 2], 1),
        (PREMATURE, [2, 2, 1], 3),
    ] {
        let [t, r, d] = point;
        let args = [t, r];
        let source = CONTRACT.replace("BODY", body);
        let approved = build_integer(&source, "cap").unwrap();
        let offered = build_integer(&source, "cap").unwrap();
        let receiver = BoundPlan::bind(&source, &approved, &offered, &args).unwrap();
        let sender = BoundPlan::bind(&source, &offered, &offered, &args).unwrap();
        let domain = issue(
            &sender,
            Query::Domain,
            &[Case {
                index: 0,
                evidence: Model(&[t, r, -1]),
            }],
        );
        assert_eq!(receiver.replay(Query::Domain, &domain), Ok(Sat));

        // A model of the background alone does not fix the result.
        let all =
            ORDER.map(|address| issue(&sender, violation(address), &proofs(body, &point, address)));
        let packets = all.each_ref().map(|packet| packet.as_ref());
        let prefix = receiver.replay_prefix(&domain, &packets[..=first]).unwrap();
        assert_eq!(prefix.outcome, Outcome::Counterexample);
        assert_eq!(prefix.domain, Sat);
        assert_eq!(prefix.plan, &approved);
        assert_eq!(prefix.arguments, &args);
        assert_eq!(prefix.counterexample_result, Some(d));
        assert_eq!(prefix.components.len(), ORDER.len());
        assert_eq!(
            prefix.domain_packet_sha256.as_str(),
            verum_source_proof::sha256(&domain)
        );
        let json = serde_json::to_value(&prefix).unwrap();
        assert_eq!(json["outcome"], "counterexample");
        assert_eq!(json["schema"], "verum-int-violation-prefix/1");
        assert_eq!(
            json["plan"]["context"]["arithmetic"],
            "source_int_unresolved"
        );
        let math = &json["projection_arithmetic"];
        assert_eq!(math["domain"], "mathematical_int");
        assert_eq!(math["encoded_min"], i64::MIN.to_string());
        assert_eq!(math["encoded_max"], i64::MAX.to_string());
        assert_eq!(math["range_failure"], "arithmetic_range");
        assert_eq!(json["counterexample_result"], d);
        let holds = [0 <= d, d <= t, d <= r, d == t || d == r];
        for (i, &(slot, part)) in ORDER.iter().enumerate() {
            assert_eq!(holds[i], i != first);
            let (id, state) = &prefix.components[i];
            assert_eq!(*id, approved.ensures[slot].conjuncts[part].id.as_str());
            let expected = if holds[i] { Unsat } else { Sat };
            let packet = packets[i];
            assert_eq!(receiver.replay(violation(ORDER[i]), packet), Ok(expected));
            if i > first {
                assert_eq!(state, &ComponentState::Unsubmitted);
                assert_eq!(json["components"][i][1]["status"], "unsubmitted");
            } else {
                assert_eq!(
                    state,
                    &ComponentState::Replayed {
                        violation: expected,
                        packet_sha256: verum_source_proof::sha256(packet).into()
                    }
                );
            }
        }
        for n in 0..=first {
            let partial = receiver.replay_prefix(&domain, &packets[..n]).unwrap();
            assert_eq!(partial.outcome, Outcome::Incomplete);
            assert_eq!(partial.counterexample_result, None);
            assert!(
                partial
                    .components
                    .iter()
                    .skip(n)
                    .all(|(_, state)| state == &ComponentState::Unsubmitted)
            );
        }
        let extra = [&packets[..=first], &packets[..1]].concat();
        assert_eq!(
            receiver.replay_prefix(&domain, &extra).unwrap_err(),
            ReplayError::TrailingPacket
        );
        let mut swapped = packets;
        swapped.swap(1, 2);
        assert_eq!(
            receiver.replay_prefix(&domain, &swapped).unwrap_err(),
            MISMATCH
        );
        assert_eq!(
            receiver.replay_prefix(&packets[0], &[]).unwrap_err(),
            MISMATCH
        );

        // Separate experiment. Check only both caps as assumptions. With
        // both inputs equal to 2 the point d=1 satisfies those caps.
        let caps = Query::Contract {
            enabled: &[false, true, true, false],
            differs_from: None,
        };
        let selected = issue(
            &sender,
            caps,
            &[Case {
                index: 0,
                evidence: Model(&point),
            }],
        );
        let expected = if first == 3 {
            Ok(Sat)
        } else {
            Err(ReplayError::Packet(PacketError::Replay(
                BranchError::Branch(0, Failure::FalseRow(4 + first)),
            )))
        };
        assert_eq!(receiver.replay(caps, &selected), expected);

        // A point with the same legal inputs but a different result fails
        // at the equation for the body, before the denied comparison.
        let witness = violation(ORDER[first]);
        let wrong = [t, r, 0];
        let packet = issue(&sender, witness, &proofs(body, &wrong, ORDER[first]));
        assert_eq!(
            receiver.replay(witness, &packet),
            Err(ReplayError::Packet(PacketError::Replay(
                BranchError::Branch(0, Failure::FalseRow(4))
            )))
        );

        // Retain both addresses and formulas while swapping their IDs.
        let mut moved = offered.clone();
        let parts = &mut moved.ensures[0].conjuncts;
        parts[1].id = offered.ensures[0].conjuncts[2].id.clone();
        parts[2].id = offered.ensures[0].conjuncts[1].id.clone();
        assert!(matches!(
            BoundPlan::bind(&source, &approved, &moved, &args),
            Err(Error::ChangedRoot)
        ));
    }
}
