//! Child module of tests/paid_suffix.rs, reusing its externally calculated
//! independent source receipt, observation address and UTF-8/16 control.
use super::{CONTEXT, RAW, measured};
use verum_proof::{
    paid_attempts::{
        Action, Attempt, Claim, Committed, Event, Failure, Journal, Run, Submitted, freeze,
    },
    paid_lifecycle::{self as life, Event as Callback, Reply},
    paid_suffix::Outcome,
};

const RUN: Run<'static> = Run {
    sender: "issuer",
    instance: "run-A",
};
const ITEMS: [Attempt<'static>; 2] = [
    Attempt {
        key: "first",
        context: CONTEXT,
        cost: 3,
    },
    Attempt {
        key: "second",
        context: CONTEXT,
        cost: 3,
    },
];

#[derive(Clone)]
struct Session {
    rows: [Committed<'static>; 2],
    events: [Event<'static>; 10],
    claims: [Claim<'static>; 2],
}

fn duplicate_content() -> Session {
    let (a, evidence) = measured();
    let pin = CONTEXT.pin;
    let probe = CONTEXT.probe;
    let reply = Reply {
        pin,
        probe,
        raw: Some(RAW),
    };
    let callbacks = [
        Callback::Publish { pin, probe },
        Callback::Ack { pin },
        Callback::Read(reply),
        Callback::Record(reply),
    ];
    let trace = life::Trace {
        events: &callbacks,
        end: life::End::Closed,
    };
    let approval = life::Approval {
        suffix: a,
        trace_blake3: life::trace_digest(a, trace).unwrap(),
    };
    let ids = ["commit-A", "commit-B"];
    Session {
        rows: std::array::from_fn(|i| Committed {
            key: ITEMS[i].key,
            id: ids[i],
            cost: 3,
            read_at: 5 * i + 3,
            committed_at: 5 * i + 5,
            approval,
        }),
        events: std::array::from_fn(|k| {
            let i = k / 5;
            Event {
                ordinal: k + 1,
                key: ITEMS[i].key,
                action: if k % 5 == 4 {
                    Action::Commit {
                        id: ids[i],
                        cost: 3,
                        observed: a.observed.unwrap(),
                        source_pin: a.source_pin.unwrap(),
                    }
                } else {
                    Action::Callback(callbacks[k % 5])
                },
            }
        }),
        claims: std::array::from_fn(|i| Claim {
            key: ITEMS[i].key,
            commit: ids[i],
            evidence,
        }),
    }
}

impl Session {
    fn ledger(&self) -> Journal<'_> {
        Journal {
            run: RUN,
            rows: &self.rows,
            closed_at: Some(10),
        }
    }
    fn proof(&self) -> Submitted<'_> {
        Submitted {
            run: RUN,
            events: &self.events,
            claims: &self.claims,
        }
    }
    fn refusal(&self) -> Failure {
        freeze(RUN, &ITEMS)
            .unwrap()
            .verify(self.ledger(), self.proof())
            .unwrap_err()
    }
}

#[test]
fn two_equal_paid_suffixes_still_need_two_distinct_keys_and_commits() {
    let data = duplicate_content();
    let frozen = freeze(RUN, &ITEMS).unwrap();
    assert_eq!(
        data.rows[0].approval.trace_blake3,
        data.rows[1].approval.trace_blake3
    );
    let ok = frozen.verify(data.ledger(), data.proof()).unwrap();
    assert_eq!(ok.closed_at, 10);
    assert_eq!(ok.rows.len(), 2);
    assert_eq!(ok.rows[1].result, Outcome::Projected);
    assert_ne!(ok.rows[0].key, ok.rows[1].key);
    assert_ne!(ok.rows[0].commit, ok.rows[1].commit);

    let dup = [ITEMS[0], ITEMS[0]];
    assert!(matches!(freeze(RUN, &dup), Err(Failure::DuplicateKey(1))));
    let mut wrong = data.clone();
    wrong.rows[1].id = wrong.rows[0].id;
    wrong.claims[1].commit = wrong.rows[0].id;
    wrong.events[9].action = data.events[4].action;
    assert_eq!(wrong.refusal(), Failure::DuplicateCommit(1));
    let mut wrong = data.clone();
    wrong.claims.swap(0, 1);
    assert_eq!(wrong.refusal(), Failure::Claim(0));
    let mut wrong = data.clone();
    wrong.claims[0].commit = wrong.claims[1].commit;
    assert_eq!(wrong.refusal(), Failure::Claim(0));
    let mut wrong = data.clone();
    wrong.events[4].action = data.events[9].action;
    assert_eq!(wrong.refusal(), Failure::Commit(0));
}

#[test]
fn identity_is_fixed_at_every_event_and_across_runs() {
    let data = duplicate_content();
    for k in 0..10 {
        let mut swapped = data.clone();
        swapped.events[k].key = ITEMS[1 - k / 5].key;
        assert_eq!(swapped.refusal(), Failure::Instance(k / 5));
    }
    let mut switched = data.clone();
    // A coordinated edit of the later ledger and proof cannot rewrite the inventory.
    switched.rows[0].key = "other";
    switched.claims[0].key = "other";
    for event in &mut switched.events[..5] {
        event.key = "other";
    }
    assert_eq!(switched.refusal(), Failure::Instance(0));
    for foreign in [
        Run {
            instance: "run-B",
            ..RUN
        },
        Run {
            sender: "elsewhere",
            ..RUN
        },
    ] {
        let ledger = Journal {
            run: foreign,
            ..data.ledger()
        };
        let proof = Submitted {
            run: foreign,
            ..data.proof()
        };
        assert_eq!(
            freeze(RUN, &ITEMS).unwrap().verify(ledger, proof),
            Err(Failure::RunMismatch)
        );
    }
}

#[test]
fn a_successful_record_without_commit_never_closes_the_run() {
    let data = duplicate_content();
    let frozen = freeze(RUN, &ITEMS).unwrap();
    for n in [3, 4, 8, 9] {
        let proof = Submitted {
            events: &data.events[..n],
            ..data.proof()
        };
        assert_eq!(
            frozen.verify(data.ledger(), proof),
            Err(Failure::BeforeCommit(n / 5))
        );
    }
    let mut wrong = data.clone();
    wrong.events[9].action = data.events[8].action;
    assert_eq!(wrong.refusal(), Failure::BeforeCommit(1));
    let mut wrong = data.clone();
    wrong.events[5].ordinal = 5;
    assert_eq!(wrong.refusal(), Failure::Order(5));
    let mut wrong = data.clone();
    wrong.rows[0].read_at = 4;
    assert_eq!(wrong.refusal(), Failure::Horizon);
    let mut wrong = data.clone();
    wrong.rows[0].cost = 0;
    assert_eq!(wrong.refusal(), Failure::Cost(0));
    for (closed_at, why) in [
        (None, Failure::Open),
        (Some(9), Failure::Horizon),
        (Some(11), Failure::Horizon),
    ] {
        assert_eq!(
            frozen.verify(
                Journal {
                    closed_at,
                    ..data.ledger()
                },
                data.proof()
            ),
            Err(why)
        );
    }
    assert_eq!(
        frozen.verify(
            Journal {
                rows: &data.rows[..1],
                ..data.ledger()
            },
            data.proof()
        ),
        Err(Failure::Incomplete)
    );
}

#[test]
fn operative_commit_and_lifecycle_bind_the_actual_source_and_bytes() {
    let data = duplicate_content();
    let mut wrong = data.clone();
    if let Action::Commit { source_pin, .. } = &mut wrong.events[9].action {
        source_pin[0] ^= 1;
    }
    assert_eq!(wrong.refusal(), Failure::Commit(1));
    let mut wrong = data.clone();
    wrong.claims[1].evidence.source = "some other document";
    assert!(matches!(
        wrong.refusal(),
        Failure::Lifecycle(1, life::Failure::Source(_))
    ));
    let mut wrong = data.clone();
    wrong.events[7].action = Action::Callback(Callback::Read(Reply {
        pin: CONTEXT.pin,
        probe: CONTEXT.probe,
        raw: None,
    }));
    assert_eq!(
        wrong.refusal(),
        Failure::Lifecycle(1, life::Failure::TraceMismatch)
    );
    let mut wrong = data;
    wrong.claims[1].evidence.observation_bytes = None;
    assert!(matches!(
        wrong.refusal(),
        Failure::Lifecycle(1, life::Failure::Source(_))
    ));
}

#[test]
fn freeze_rejects_an_impossible_prior_before_any_callback() {
    for context in [
        super::Context {
            pin: "bad",
            ..CONTEXT
        },
        super::Context {
            question_start: 1,
            ..CONTEXT
        },
        super::Context {
            owner: "\u{feff} ",
            ..CONTEXT
        },
    ] {
        let mut plan = ITEMS;
        plan[1].context = context;
        assert!(matches!(freeze(RUN, &plan), Err(Failure::Context(1))));
    }
    let mut plan = ITEMS;
    plan[0].context.question_start = usize::MAX;
    assert!(matches!(freeze(RUN, &plan), Err(Failure::Limit)));
    plan[0].context.fact = "😀";
    plan[0].context.question_start = 2;
    assert!(freeze(RUN, &plan).is_ok());
}
