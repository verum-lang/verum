//! A first-branch witness cannot attest a missing or invalid second arm.
use verum_proof::{
    difference::{
        Conclusion::Sat,
        Evidence::{Cycle, Model},
        Failure,
        Step::Forward as F,
    },
    difference_branch::{Case, Error as BranchError},
    difference_branch_load::{self as wire, Error as PacketError},
};
use verum_source_proof::guard_intent::plan::{
    build_integer,
    difference::{BoundPlan, Query, ReplayError},
};

#[test]
fn a_serializable_packet_still_requires_all_integer_branches() {
    const SOURCE: &str = "@verify(formal) fn cap(x: Int) -> Int ensures result == x { x }";
    let reviewed = build_integer(SOURCE, "cap").unwrap();
    let offered = build_integer(SOURCE, "cap").unwrap();
    let receiver = BoundPlan::bind(SOURCE, &reviewed, &offered, &[0]).unwrap();
    let sender = BoundPlan::bind(SOURCE, &offered, &offered, &[0]).unwrap();
    let save = |query: Query<'_>, cases: &[Case<'_>]| {
        sender
            .with_request(query, |submitted| {
                serde_json::to_vec(&wire::packet(submitted, cases)).unwrap()
            })
            .unwrap()
    };
    let contract = |k| Query::Contract {
        enabled: &[true],
        differs_from: Some(k),
    };
    let refused = |failure| Err(ReplayError::Packet(PacketError::Replay(failure)));

    // x=0, result=x, result!=k. The lower arm has result=0.
    // The upper arm gives 0 <= -(k+1) along origin -> x -> result -> origin.
    let left = Case {
        index: 0,
        evidence: Model(&[0, 0]),
    };
    let right = Case {
        index: 1,
        evidence: Cycle(&[F(0), F(1), F(2)]),
    };
    let near = contract(i64::MAX - 1);
    let complete = save(near, &[left, right]);
    assert_eq!(receiver.replay(near, &complete), Ok(Sat));
    for cases in [&[left][..], &[right, left][..]] {
        assert_eq!(
            receiver.replay(near, &save(near, cases)),
            refused(BranchError::Coverage)
        );
    }
    let reused = Case { index: 1, ..left };
    assert_eq!(
        receiver.replay(near, &save(near, &[left, reused])),
        refused(BranchError::Branch(1, Failure::FalseRow(2)))
    );

    // The same path for k=MAX would weigh MIN, but /1 first needs
    // the unrepresentable positive literal MAX+1 in MAX+1 <= result.
    let edge = contract(i64::MAX);
    let too_wide = save(edge, &[left, right]);
    assert_eq!(
        receiver.replay(edge, &too_wide),
        refused(BranchError::ArithmeticRange(2))
    );
    for (target, other) in [(near, &too_wide), (edge, &complete)] {
        assert_eq!(
            receiver.replay(target, other),
            Err(ReplayError::Packet(PacketError::WrongInputOrEncoding))
        );
    }
}
