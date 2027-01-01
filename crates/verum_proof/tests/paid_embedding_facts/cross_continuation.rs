use super::cross_control::with_scene;
use verum_proof::{
    paid_chain::{self as chain, Entry, Forecast, Plan, Probe, Published, World},
    paid_continuation::Prefix,
    paid_embedding_cross as cross,
    paid_embedding_cross_continuation::{Failure, freeze},
    paid_embedding_cross_control as control, paid_embedding_equal as equal,
    paid_provenance::{
        Program,
        renaming::{self as model, Record},
    },
};

const IDS: [&str; 4] = ["[0,0,0]", "[0,1,0]", "[0,2,0]", "[0,2,1]"];
const D: &str = r#"["d"]"#;
const E: &str = r#"["e"]"#;
const B: &str = r#"["b"]"#;
const C: &str = r#"["c"]"#;
const SESSION: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
// External SHA-256 of [compact([plan,choice]),receipts] and of the raw
// first entry. Both orderings leave the probe policy and survivors unchanged.
const PINS: [[&str; 3]; 2] = [
    [
        "5006ac0ad9eb3a9d015ef98f888236acd3d1d0aaac0d4353d1eca8b3828375c1",
        "d79dc9926df42f9a43aaa431cc8aa4104a1baed01b524fff1a67c98be9968720",
        "03f4d55b54d5f898d29670eb4f5ebce4d1890dfde1fc5fcd4a5393d96c726392",
    ],
    [
        "9432c7d665e73468fb274fbc18744e31ecf96243c54fb23953489692e9fb2067",
        "9e721ba14ff00ab3f2a729c6c24f75519c0ad9db6da47bbaebed6fe2a8077f43",
        "abf6b3c0574cb62173f975455e4ebd95f9ce042f9f9f295d668a821405d53f66",
    ],
];

#[test]
fn equal_predictions_keep_original_world_indices_after_a_drop() {
    // Two paths from one edge rule use the very same source. The other
    // rule (relative offset -2) reaches a distinct control word.
    for (local, original) in [(0, 0), (1, 2), (2, 3)] {
        with_scene(usize::from(local == 0), |goal, item, proof| {
            let mut g = goal;
            let mut e = proof;
            let edge = goal.pair.programs[0].rule_json;
            let back = goal.pair.programs[1].rule_json;
            let programs = [0, 1, 2, 3].map(|i| Program {
                id: IDS[i],
                cue: r#"["?","who",1]"#,
                rule_json: if i == 0 { back } else { edge },
            });
            let live = [0, 2, 3].map(|i| model::Program {
                id: IDS[i],
                rule_json: programs[i].rule_json,
            });
            g.pair.programs = &live;
            g.program = local;
            let pivots = [e.seeds.pivots[0]; 3];
            e.seeds.pivots = &pivots;
            let old = proof.seeds.lessons.records;
            let mut seeds = [0, 1, 2, 4, 3, 3, 5, 6, 8, 7, 7].map(|i| old[i]);
            for start in [3, 8] {
                for (i, p) in live.iter().enumerate() {
                    let Record::Copy { program, .. } = &mut seeds[start + i] else {
                        panic!()
                    };
                    *program = p.id;
                }
            }
            let mut records = Box::<[_]>::from(proof.ledger.records);
            for row in &mut records {
                if let Record::Copy { program, .. } = row {
                    *program = live[local].id;
                }
            }
            e.seeds.lessons.records = &seeds;
            e.seeds.lessons.pin = g.pair.pin().unwrap();
            e.ledger.records = &records;
            let choice = cross::choice(equal::pin(e.seeds.lessons.pin), local);
            e.ledger.pin = cross::pin(choice, e.joint.pin);
            for (case, [first, observed, offer]) in PINS.into_iter().enumerate() {
                let [x, y] = if case == 0 { [C, B] } else { [B, C] };
                let signals = [
                    [Some(D), Some(x)],
                    [Some(E), Some(y)],
                    [Some(D), Some(y)],
                    [Some(D), Some(y)],
                ];
                let worlds = [0, 1, 2, 3].map(|i| World {
                    id: IDS[i],
                    decision: ["C", "B", "A", "A"][i],
                    predictions: &signals[i],
                });
                let plan = Plan {
                    session: SESSION,
                    budget: 3,
                    worlds: &worlds,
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
                };
                let show = |i: usize, j: usize| Published {
                    world: IDS[i],
                    decision: worlds[i].decision,
                    observation: signals[i][j].unwrap(),
                };
                let initial = [0, 1, 2, 3].map(|i| show(i, 0));
                let active = [0, 2, 3].map(|i| show(i, 1));
                let prefix = Prefix {
                    plan,
                    programs: &programs,
                    first: Forecast {
                        session: SESSION,
                        pin: first,
                        probe: "a",
                        cost: 1,
                        predictions: &initial,
                    },
                    entry: Entry::Measured {
                        reply: "Note. D.",
                        observed,
                        signal: D,
                        survivors: &[0, 2, 3],
                    },
                };
                let second = Forecast {
                    session: SESSION,
                    pin: offer,
                    probe: "b",
                    cost: 2,
                    predictions: &active,
                };
                let reg = control::Registration {
                    choice,
                    joint: e.joint.pin,
                    offer,
                    probe: "b",
                };
                let check = |prior, publication, registration: control::Registration<'static>| {
                    freeze(
                        prior,
                        publication,
                        registration.pin().unwrap(),
                        registration,
                        g,
                        item,
                        e,
                    )
                };
                if case != 0 {
                    // A freshly bound forecast has a different predicted
                    // signal than the verified copy, even before any read.
                    assert_eq!(
                        check(prefix, second, reg).err(),
                        Some(Failure::Prediction { local, original })
                    );
                    continue;
                }
                let frozen = check(prefix, second, reg).unwrap();
                assert_eq!(frozen.original(), &[0, 2, 3]);
                assert_eq!(frozen.selected_original(), original);
                assert_eq!(frozen.remaining(), 2);
                let _token = frozen.into_control();
                let mut stale = programs;
                stale[1].id = IDS[2];
                assert_eq!(
                    check(
                        Prefix {
                            programs: &stale,
                            ..prefix
                        },
                        second,
                        reg
                    )
                    .err(),
                    Some(Failure::Roster)
                );
                let mut changed = programs;
                changed[original].rule_json = if original == 0 { edge } else { back };
                assert_eq!(
                    check(
                        Prefix {
                            programs: &changed,
                            ..prefix
                        },
                        second,
                        reg
                    )
                    .err(),
                    Some(Failure::Program { local, original })
                );
                let mut swapped = active;
                swapped.swap(1, 2);
                assert_eq!(
                    check(
                        prefix,
                        Forecast {
                            predictions: &swapped,
                            ..second
                        },
                        reg
                    )
                    .err(),
                    Some(Failure::Chain(chain::Failure::ForecastRow {
                        step: 1,
                        row: 1
                    }))
                );
                assert_eq!(
                    check(
                        prefix,
                        second,
                        control::Registration {
                            offer: first,
                            ..reg
                        }
                    )
                    .err(),
                    Some(Failure::Publication)
                );
                assert_eq!(
                    check(
                        Prefix {
                            entry: Entry::Interrupted,
                            ..prefix
                        },
                        second,
                        reg
                    )
                    .err(),
                    Some(Failure::Chain(chain::Failure::InterruptedPrefix))
                );
            }
        });
    }
}
