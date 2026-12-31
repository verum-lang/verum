//! Independent two-step replay tests. No generator or GST invocation.
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::io::Write;
use verum_proof::paid_chain::{
    Entry, Failure, Forecast, Plan, Probe, Published, Status, World, verify,
};

const SESSION: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const D: &str = r#"["d"]"#;
const E: &str = r#"["e"]"#;
const P: &str = r#"["p"]"#;
const Q: &str = r#"["q"]"#;
// Both probes have two distinct decisions in their largest cell. The
// cheaper probe wins. Worlds w2 and w3 are separate despite agreeing.
const PLAN: Plan<'static> = Plan {
    session: SESSION,
    budget: 3,
    probes: &[
        Probe {
            id: "a",
            cost: 1,
            available: Some(true),
        },
        Probe {
            id: "b",
            cost: 2,
            available: Some(true),
        },
    ],
    worlds: &[
        World {
            id: "w0",
            decision: "x",
            predictions: &[Some(D), Some(P)],
        },
        World {
            id: "w1",
            decision: "y",
            predictions: &[Some(E), Some(P)],
        },
        World {
            id: "w2",
            decision: "z",
            predictions: &[Some(D), Some(Q)],
        },
        World {
            id: "w3",
            decision: "z",
            predictions: &[Some(D), Some(Q)],
        },
    ],
};
// Spell out the original plan once. Never use the checker to generate a pin.
const FIXED: &str = concat!(
    r#"{"session":"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef","budget":3,"probes":["#,
    r#"{"id":"a","cost":1,"available":true},{"id":"b","cost":2,"available":true}],"worlds":["#,
    r#"{"id":"w0","decision":"x","predictions":["[\"d\"]","[\"p\"]"]},"#,
    r#"{"id":"w1","decision":"y","predictions":["[\"e\"]","[\"p\"]"]},"#,
    r#"{"id":"w2","decision":"z","predictions":["[\"d\"]","[\"q\"]"]},"#,
    r#"{"id":"w3","decision":"z","predictions":["[\"d\"]","[\"q\"]"]}]}"#,
);
const FIRST: [Published<'static>; 4] = [
    Published {
        world: "w0",
        observation: D,
        decision: "x",
    },
    Published {
        world: "w1",
        observation: E,
        decision: "y",
    },
    Published {
        world: "w2",
        observation: D,
        decision: "z",
    },
    Published {
        world: "w3",
        observation: D,
        decision: "z",
    },
];
const SECOND: [Published<'static>; 4] = [
    Published {
        world: "w0",
        observation: P,
        decision: "x",
    },
    Published {
        world: "w1",
        observation: P,
        decision: "y",
    },
    Published {
        world: "w2",
        observation: Q,
        decision: "z",
    },
    Published {
        world: "w3",
        observation: Q,
        decision: "z",
    },
];
const LIVE: [Published<'static>; 3] = [SECOND[0], SECOND[2], SECOND[3]];

fn bind(value: impl Serialize) -> Box<str> {
    let mut hex = [0; 64];
    let mut writer = &mut hex[..];
    for byte in Sha256::digest(serde_json::to_vec(&value).unwrap()).iter() {
        write!(writer, "{byte:02x}").unwrap();
    }
    std::str::from_utf8(&hex).unwrap().into()
}

fn commit(choice: impl Serialize, receipts: &[&str]) -> Box<str> {
    let decision = serde_json::to_string(&choice).unwrap();
    bind((format!("[{FIXED},{decision}]"), receipts))
}

fn first(pin: &str) -> Forecast<'_> {
    Forecast {
        session: SESSION,
        pin,
        probe: "a",
        cost: 1,
        predictions: &FIRST,
    }
}

fn second(pin: &str) -> Forecast<'_> {
    Forecast {
        session: SESSION,
        pin,
        probe: "b",
        cost: 2,
        predictions: &LIVE,
    }
}

fn one<'a>(reply: &'a str, observed: &'a str) -> Entry<'a> {
    Entry::Measured {
        reply,
        observed,
        signal: D,
        survivors: &[0, 2, 3],
    }
}

fn two<'a>(observed: &'a str, survivors: &'a [usize]) -> Entry<'a> {
    Entry::Measured {
        reply: "Wait. Q.",
        observed,
        signal: Q,
        survivors,
    }
}

#[test]
fn raw_case_binds_the_next_pin_and_local_indices_are_not_original_indices() {
    assert_eq!(serde_json::to_string(&PLAN).unwrap(), FIXED);
    let p1 = commit(([(); 0], "a", 1, 2), &[]);
    let upper = bind((&p1, "a", "Wait. D."));
    let lower = bind((&p1, "a", "Wait. d."));
    let choice = ([("a", D)], "b", 2, 1);
    let p2 = commit(choice, &[&upper]);
    let p2_lower = commit(choice, &[&lower]);
    assert_ne!(upper, lower);
    assert_ne!(p2, p2_lower);
    for (raw, receipt, pin) in [("Wait. D.", &upper, &p2), ("Wait. d.", &lower, &p2_lower)] {
        let last = bind((pin, "b", "Wait. Q."));
        let run = |indices: &[usize]| {
            verify(
                PLAN,
                first(&p1),
                one(raw, receipt),
                second(pin),
                two(&last, indices),
            )
        };
        let t = run(&[1, 2]).unwrap();
        assert_eq!(&*t.first_active, &[0, 2, 3]);
        assert_eq!(&*t.active, &[2, 3]);
        assert_eq!(
            (t.recorded, t.remaining, t.status),
            (2, 0, Status::Observed)
        );
        for bad in [&[2, 3][..], &[2, 1], &[1, 1], &[1], &[]] {
            assert_eq!(run(bad), Err(Failure::Survivors(1)));
        }
    }
    assert_eq!(
        verify(
            PLAN,
            first(&p1),
            one("Wait. d.", &upper),
            second(&p2),
            Entry::Interrupted
        ),
        Err(Failure::Receipt(0))
    );
    assert_eq!(
        verify(
            PLAN,
            first(&p1),
            one("Wait. d.", &lower),
            second(&p2),
            Entry::Interrupted
        ),
        Err(Failure::Pin(1))
    );
}

#[test]
fn an_interrupted_record_is_not_a_paid_loss_and_a_loss_is_not_an_empty_reply() {
    let p1 = commit(([(); 0], "a", 1, 2), &[]);
    let r1 = bind((&p1, "a", "Wait. D."));
    let p2 = commit(([("a", D)], "b", 2, 1), &[&r1]);
    assert_eq!(
        verify(
            PLAN,
            first(&p1),
            Entry::Interrupted,
            second(&p2),
            Entry::Interrupted
        ),
        Err(Failure::InterruptedPrefix)
    );
    let run = |entry| verify(PLAN, first(&p1), one("Wait. D.", &r1), second(&p2), entry);
    let stopped = run(Entry::Interrupted).unwrap();
    assert_eq!(
        (stopped.recorded, stopped.remaining, stopped.status),
        (1, 2, Status::Interrupted)
    );
    assert_eq!(&*stopped.active, &[0, 2, 3]);
    let loss = bind((&p2, "b", None::<&str>));
    let empty = bind((&p2, "b", ""));
    assert_ne!(loss, empty);
    for entry in [
        Entry::Loss { observed: &loss },
        Entry::Unmeasured {
            reply: "",
            observed: &empty,
        },
    ] {
        let t = run(entry).unwrap();
        assert_eq!((t.recorded, t.remaining, t.status), (2, 0, Status::Absent));
        assert_eq!(t.active, stopped.active);
    }
    assert_eq!(
        run(Entry::Loss { observed: &empty }),
        Err(Failure::Receipt(1))
    );
    assert_eq!(
        run(Entry::Unmeasured {
            reply: "",
            observed: &loss
        }),
        Err(Failure::Receipt(1))
    );
    let r = bind((&p2, "b", "Wait. R."));
    let t = run(Entry::Measured {
        reply: "Wait. R.",
        observed: &r,
        signal: r#"["r"]"#,
        survivors: &[],
    })
    .unwrap();
    assert_eq!((t.status, t.remaining, t.recorded), (Status::Refuted, 0, 2));
    assert!(t.active.is_empty());
}

#[test]
fn a_null_first_observation_keeps_every_world_but_uses_a_raw_receipt() {
    let p1 = commit(([(); 0], "a", 1, 2), &[]);
    let loss = bind((&p1, "a", None::<&str>));
    let empty = bind((&p1, "a", ""));
    let choice = ([("a", None::<&str>)], "b", 2, 2);
    let p2 = commit(choice, &[&loss]);
    let other = commit(choice, &[&empty]);
    assert_ne!(p2, other);
    for (pin, entry) in [
        (&p2, Entry::Loss { observed: &loss }),
        (
            &other,
            Entry::Unmeasured {
                reply: "",
                observed: &empty,
            },
        ),
    ] {
        let live = Forecast {
            predictions: &SECOND,
            ..second(pin)
        };
        let r2 = bind((pin, "b", "Wait. Q."));
        let t = verify(PLAN, first(&p1), entry, live, two(&r2, &[2, 3])).unwrap();
        assert_eq!(&*t.first_active, &[0, 1, 2, 3]);
        assert_eq!(&*t.active, &[2, 3]);
        assert_eq!(
            verify(PLAN, first(&p1), entry, second(pin), Entry::Interrupted),
            Err(Failure::Roster(1))
        );
    }
}

#[test]
fn a_changed_prefix_or_second_publication_never_reuses_the_correct_pin() {
    let p1 = commit(([(); 0], "a", 1, 2), &[]);
    let r1 = bind((&p1, "a", "Wait. D."));
    let p2 = commit(([("a", D)], "b", 2, 1), &[&r1]);
    let check = |f| {
        verify(
            PLAN,
            first(&p1),
            one("Wait. D.", &r1),
            f,
            Entry::Interrupted,
        )
    };
    let omitted = commit(([("a", D)], "b", 2, 1), &[]);
    let wrong_signal = commit(([("a", E)], "b", 2, 1), &[&r1]);
    assert_eq!(check(second(&omitted)), Err(Failure::Pin(1)));
    assert_eq!(check(second(&wrong_signal)), Err(Failure::Pin(1)));
    assert_eq!(check(first(&p1)), Err(Failure::Selection(1)));
    let mut swapped = LIVE;
    swapped.swap(1, 2);
    assert_eq!(
        check(Forecast {
            predictions: &swapped,
            ..second(&p2)
        }),
        Err(Failure::ForecastRow { step: 1, row: 1 })
    );
    let filtered = Entry::Measured {
        reply: "Wait. D.",
        observed: &r1,
        signal: D,
        survivors: &[0, 2],
    };
    assert_eq!(
        verify(PLAN, first(&p1), filtered, second(&p2), Entry::Interrupted),
        Err(Failure::Survivors(0))
    );
}
