//! The published tree and the exact issued choice precede every reply.
use super::{PROBES, TABLE, ask, tree};
use verum_proof::{
    one_loss::{self, Checked, Goal, Input, Node},
    one_loss_execution::{
        Approval, Entry, Failure, Offer, Prefix, Reason, Status, plan_digest, replay,
    },
};

fn checked<'a>(input: Input<'a>, nodes: &'a [Node<'a>]) -> Checked<'a> {
    one_loss::replay(
        Goal::Closed(input),
        &one_loss::Evidence {
            input,
            nodes,
            worst_cost: 3,
        },
    )
    .unwrap()
}

// At equal worst cost, losing b can also be followed by c and d.
// Other continuations and their node numbers are unchanged.
fn cheap_after_loss() -> [Node<'static>; 20] {
    let original = tree();
    let mut nodes = [original[4]; 20];
    nodes[..18].copy_from_slice(&original);
    nodes[3] = ask(2, &[("0", 10), ("1", 11)], None);
    nodes[10] = ask(3, &[("0", 18), ("1", 12)], None);
    nodes[11] = ask(3, &[("0", 13), ("1", 19)], None);
    nodes[18] = original[10];
    nodes[19] = original[11];
    nodes
}

fn next<'a>(prefix: &Prefix<'a>) -> Offer<'a> {
    let Status::Pending(issued) = prefix.status() else {
        panic!("expected offer")
    };
    issued
}

#[test]
fn all_prefixes_of_both_fixed_policies_keep_one_world_and_exact_charges() {
    let original = tree();
    let cheap = cheap_after_loss();
    let mut renamed = PROBES;
    renamed[0].id = "z";
    let other = Input {
        probes: &renamed,
        ..TABLE
    };
    for (strategy, direct) in [
        (checked(TABLE, &original), true),
        (checked(other, &cheap), false),
    ] {
        let input = strategy.input();
        let plan = plan_digest(&strategy);
        for (i, world) in input.worlds.iter().enumerate() {
            let approval = Approval {
                plan,
                world: world.id,
            };
            for loss in [None, Some(0), Some(1)] {
                let mut prefix = replay(approval, &strategy, world.id, &[]).unwrap();
                let mut log = [Entry {
                    issued: next(&prefix),
                    observed: None,
                }; 3];
                let probes: &[usize] = match loss {
                    None => &[1, 2],
                    Some(0) if direct => &[1, 0],
                    _ => &[1, 2, 3],
                };
                let mut spent = 0u64;
                let mut live = 0b1111u128;
                let mut used = 0u128;
                for (turn, &p) in probes.iter().enumerate() {
                    let issued = next(&prefix);
                    let probe = input.probes[p];
                    assert_eq!((issued.probe, issued.cost), (probe.id, probe.cost));
                    let observed = if loss == Some(turn) {
                        None
                    } else {
                        let reply = world.predictions[p];
                        for (row, candidate) in input.worlds.iter().enumerate() {
                            if candidate.predictions[p] != reply {
                                live &= !(1u128 << row);
                            }
                        }
                        reply
                    };
                    log[turn] = Entry { issued, observed };
                    prefix = prefix.advance(log[turn]).unwrap();
                    let repeated = replay(approval, &strategy, world.id, &log[..=turn]).unwrap();
                    spent += probe.cost;
                    used |= 1u128 << p;
                    assert_eq!(prefix.status(), repeated.status());
                    assert_eq!((repeated.live(), repeated.used()), (live, used));
                    assert_eq!((repeated.spent(), repeated.remaining()), (spent, 3 - spent));
                    assert_eq!(repeated.loss_used(), loss.is_some_and(|t| t <= turn));
                }
                assert_eq!(prefix.status(), Status::Determined(world.decision));
                assert_eq!(prefix.live(), 1u128 << i);
                assert_eq!(spent, if loss.is_some() { 3 } else { 2 });
                assert_eq!(
                    prefix.advance(log[0]).unwrap_err().reason,
                    Reason::AfterDecision
                );
            }
        }
    }
}

#[test]
fn even_an_unvisited_equal_cost_subtree_is_part_of_the_approval() {
    let original = tree();
    let cheap = cheap_after_loss();
    let mut probes = PROBES;
    probes[0].id = "z";
    let renamed = Input {
        probes: &probes,
        ..TABLE
    };
    let strategy = checked(renamed, &cheap);
    let approval = Approval {
        plan: plan_digest(&strategy),
        world: "w0",
    };
    let issued = next(&replay(approval, &strategy, "w0", &[]).unwrap());
    assert_eq!(issued.probe, "b");
    for foreign in [checked(renamed, &original), checked(TABLE, &cheap)] {
        assert_eq!(foreign.worst_cost(), strategy.worst_cost());
        assert_eq!(
            replay(approval, &foreign, "w0", &[]).unwrap_err().reason,
            Reason::Plan
        );
        let other = Approval {
            plan: plan_digest(&foreign),
            ..approval
        };
        let alien = next(&replay(other, &foreign, "w0", &[]).unwrap());
        assert_eq!((alien.probe, alien.cost), ("b", 1));
        let log = [Entry {
            issued: alien,
            observed: Some("0"),
        }];
        assert_eq!(
            replay(approval, &strategy, "w0", &log).unwrap_err(),
            Failure {
                at: 0,
                reason: Reason::Plan,
                spent: 0
            }
        );
    }
}

#[test]
fn check_the_issue_before_payment_and_the_original_world_after_it() {
    let nodes = tree();
    let strategy = checked(TABLE, &nodes);
    let approval = Approval {
        plan: plan_digest(&strategy),
        world: "w0",
    };
    let start = || replay(approval, &strategy, "w0", &[]).unwrap();
    let b = next(&start());
    let first = Entry {
        issued: b,
        observed: Some("0"),
    };
    // w1 also predicts b=0, but cannot replace the pinned world.
    assert_eq!(
        replay(approval, &strategy, "w1", &[first])
            .unwrap_err()
            .reason,
        Reason::World
    );
    for (issued, reason) in [
        (
            Offer {
                probe: "a",
                cost: 2,
                ..b
            },
            Reason::Probe,
        ),
        (Offer { cost: 0, ..b }, Reason::Price),
    ] {
        let error = start()
            .advance(Entry {
                issued,
                observed: None,
            })
            .unwrap_err();
        assert_eq!(
            error,
            Failure {
                at: 0,
                reason,
                spent: 0
            }
        );
    }
    let after = || start().advance(first).unwrap();
    let c = next(&after());
    // The other b branch also asks c for the same price.
    let foreign = Offer { node: 2, ..c };
    assert_eq!(
        after()
            .advance(Entry {
                issued: foreign,
                observed: Some("0")
            })
            .unwrap_err(),
        Failure {
            at: 1,
            reason: Reason::Prefix,
            spent: 1
        }
    );
    // c=1 is legal for a still-live row, but contradicts w0.
    assert_eq!(
        after()
            .advance(Entry {
                issued: c,
                observed: Some("1")
            })
            .unwrap_err(),
        Failure {
            at: 1,
            reason: Reason::Observation,
            spent: 2
        }
    );
    let loss = start()
        .advance(Entry {
            issued: b,
            observed: None,
        })
        .unwrap();
    let a = next(&loss);
    assert_eq!((a.probe, a.cost), ("a", 2));
    assert_eq!(
        loss.advance(Entry {
            issued: a,
            observed: None
        })
        .unwrap_err(),
        Failure {
            at: 1,
            reason: Reason::LossExceeded,
            spent: 3
        }
    );
}
