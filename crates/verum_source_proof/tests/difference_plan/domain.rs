//! The prefix is interpreted only at one independently approved point.
use super::{
    BoundPlan, Case, Cycle, F, Model, PacketError, Query, R, ReplayError, SOURCE, Sat, TARGET,
    Unsat, build_integer, issue,
};
use verum_proof::admission::MAX_BYTES;
use verum_source_proof::{
    guard_intent::plan::difference::{ComponentState, Outcome},
    sha256,
};

const ARGS: [i64; 2] = [1, 2];
const FIRST: Query<'static> = Query::Violation {
    slot: 0,
    component: 0,
};

fn admitted() -> Box<[u8]> {
    // The last coordinate is unconstrained here. The actual body returns 1.
    issue(
        SOURCE,
        &ARGS,
        Query::Domain,
        &[Case {
            index: 0,
            evidence: Model(&[1, 2, i64::MIN]),
        }],
    )
}

// Each repetition is a closed negative walk. Share the proof construction
// between the ordinary fixture and the aggregate byte cap regression.
fn leading(repeat: usize) -> [Box<[u8]>; 2] {
    let above = [F(4), F(5), R(0)].repeat(4 * repeat);
    let below = [F(0), F(5), R(4)].repeat(repeat);
    let first = issue(
        SOURCE,
        &ARGS,
        FIRST,
        &[Case {
            index: 0,
            evidence: Cycle(&above),
        }],
    );
    // Negating d == ttl || d == remaining produces four branches.
    // Both directions of d != ttl already contradict d = ttl = 1.
    let cases: [Case<'_>; 4] = std::array::from_fn(|index| Case {
        index,
        evidence: Cycle(if index % 2 == 0 {
            &below[..]
        } else {
            &above[..below.len()]
        }),
    });
    [first, issue(SOURCE, &ARGS, TARGET, &cases)]
}

#[test]
fn outside_domain_cannot_be_credited_even_with_a_valid_violation_refutation() {
    let plan = build_integer(SOURCE, "cap").unwrap();
    let args = [0, 2];
    let bound = BoundPlan::bind(SOURCE, &plan, &plan, &args).unwrap();
    let conflict = [Case {
        index: 0,
        evidence: Cycle(&[F(0), F(2)]),
    }];
    let domain = issue(SOURCE, &args, Query::Domain, &conflict);
    let vacant = issue(SOURCE, &args, FIRST, &conflict);
    assert_eq!(bound.replay(FIRST, &vacant), Ok(Unsat));

    let report = bound.replay_prefix(&domain, &[]).unwrap();
    assert_eq!(report.domain, Unsat);
    assert_eq!(report.domain_packet_sha256.as_str(), sha256(&domain));
    assert_eq!(report.outcome, Outcome::OutsideDomain);
    assert_eq!(report.counterexample_result, None);
    assert_eq!(report.components.len(), 3);
    for (slot, (id, state)) in report.components.iter().enumerate() {
        assert_eq!(*id, plan.ensures[slot].conjuncts[0].id.as_str());
        assert_eq!(*state, ComponentState::Unsubmitted);
    }
    assert_eq!(
        bound.replay_prefix(&domain, &[&vacant]).unwrap_err(),
        ReplayError::TrailingPacket
    );
}

#[test]
fn no_violation_at_this_point_requires_the_entire_ordered_inventory() {
    let plan = build_integer(SOURCE, "cap").unwrap();
    let bound = BoundPlan::bind(SOURCE, &plan, &plan, &ARGS).unwrap();
    let domain = admitted();
    let [first, second] = leading(1);
    let final_query = Query::Violation {
        slot: 2,
        component: 0,
    };
    let third = issue(
        SOURCE,
        &ARGS,
        final_query,
        &[Case {
            index: 0,
            evidence: Cycle(&[F(4), F(5), R(1)]),
        }],
    );
    let packets: [&[u8]; 3] = [&first, &second, &third];
    let report = bound.replay_prefix(&domain, &packets).unwrap();
    assert_eq!(report.domain, Sat);
    assert_eq!(report.domain_packet_sha256.as_str(), sha256(&domain));
    assert_eq!(report.outcome, Outcome::NoViolationAtPoint);
    assert_eq!(report.arguments, &ARGS);
    assert_eq!(report.plan, &plan);
    assert_eq!(report.counterexample_result, None);
    assert_eq!(report.components.len(), packets.len());
    for (i, (id, state)) in report.components.iter().enumerate() {
        assert_eq!(*id, plan.ensures[i].conjuncts[0].id.as_str());
        assert_eq!(
            *state,
            ComponentState::Replayed {
                packet_sha256: sha256(packets[i]).into(),
                violation: Unsat,
            }
        );
    }
}

#[test]
fn individually_valid_packets_can_exhaust_the_aggregate_byte_limit() {
    let plan = build_integer(SOURCE, "cap").unwrap();
    let bound = BoundPlan::bind(SOURCE, &plan, &plan, &ARGS).unwrap();
    let domain = admitted();
    let [first, second] = leading(3250);
    // 39,000 steps per packet, each below the existing work and byte limits.
    assert!(domain.len() + first.len() <= MAX_BYTES);
    assert!(domain.len() + second.len() <= MAX_BYTES);
    assert!(domain.len() + first.len() + second.len() > MAX_BYTES);
    assert_eq!(bound.replay(FIRST, &first), Ok(Unsat));
    assert_eq!(bound.replay(TARGET, &second), Ok(Unsat));
    assert_eq!(
        bound
            .replay_prefix(&domain, &[&first, &second])
            .unwrap_err(),
        ReplayError::Packet(PacketError::ResourceExhausted)
    );
}
