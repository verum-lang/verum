//! One choice per registration, identical signals at distinct physical sites.
//! The surviving local pair [1,2] must retain its original world IDs [2,3].
use super::{
    cross_control::{Change, checked_record},
    *,
};
use verum_proof::{
    paid_chain::{self as chain, Entry, Forecast, Plan, Probe, Published, World},
    paid_continuation::Prefix,
    paid_embedding_cross as cross,
    paid_embedding_cross_continuation::{Failure, freeze},
    paid_embedding_cross_control as control, paid_embedding_equal as equal,
    paid_embedding_joint as joint,
    paid_lifecycle::End,
    paid_provenance::{
        Program,
        renaming::{self as r, Record},
    },
    paid_suffix::Context,
};

const SESSION: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const FIRST: &str = "5aaff951a8012add462156a236b47deaa89b024e2cc55c075a1ca8fd0312843b";
// SHA-256 vectors for the first observation, second offer and second B or C.
const PINS: [[&str; 4]; 2] = [
    [
        "f8025a4dcdc0664820a41635988278275821918f776c0bef0bab57350d8275d6",
        "6daff6a8bdde79a315f8899dabfc9e1bf9e46c007de8faf2a877f0e6a7fd7147",
        "5039551877ef7dc10b6de3638388974a8c97a44b1c3f509367cd14450d57f908",
        "d7c1a8800c19179028e68de33021190c355cdd33982b76724555d865d745d8c1",
    ],
    [
        "fc1e1a2de8c81900c1f6a68522ba0e7f41d95df6dcfc4cbbc3e1d6da33ce36fd",
        "bdc810fd4420b4a3de397978a46bde27cea1c756ebb6fb5f7fe7d38595946200",
        "5c5263300fd3df4588611b2178bc77b61180ceaefa9519894a5cf1e3889beaa8",
        "74da41713a7e48b4091076cedf477cce1aa79a6103a12998c3a570f5fd99b5e2",
    ],
];
const ID: [&str; 4] = ["[0,0,0]", "[0,1,0]", "[0,2,0]", "[0,3,0]"];
const D: &str = r#"["d"]"#;
const E: &str = r#"["e"]"#;
const B: &str = r#"["b"]"#;
const C: &str = r#"["c"]"#;
const RULES: [&str; 4] = [
    r#"{"pivot":1,"offset":-3,"width":1,"via":null}"#,
    r#"{"pivot":0,"offset":-1,"width":1,"via":null}"#,
    r#"{"pivot":0,"offset":0,"edge":0,"width":1,"via":null}"#,
    r#"{"pivot":0,"offset":-2,"width":1,"via":null}"#,
];
const ACTIVE: [usize; 3] = [0, 2, 3];
const FACT: &str = "B tags RED red B X lid C Y Z pot.";
const QUERY: &str = "Who tags red red lid pot?";

fn copy(
    program: usize,
    slot: usize,
    query: usize,
    anchor: usize,
    source: usize,
    value: &'static str,
) -> Record<'static> {
    Record::Copy {
        program: ID[program],
        slot,
        query: s(query, query + 3),
        anchor: s(anchor, anchor + 3),
        source: s(source, source + 1),
        value,
    }
}
fn row(window: usize, end: usize) -> Record<'static> {
    Record::Row {
        window,
        row: 0,
        event: s(0, end),
    }
}
fn contact(slot: usize, query: usize, anchor: usize, n: usize) -> Record<'static> {
    Record::Contact {
        slot,
        query: s(query, query + n),
        anchor: s(anchor, anchor + n),
    }
}

#[test]
fn two_worlds_with_one_reading_retain_both_registered_sites() {
    let programs = [0, 1, 2, 3].map(|i| Program {
        id: ID[i],
        cue: r#"["?","who",2]"#,
        rule_json: RULES[i],
    });
    let live = ACTIVE.map(|i| r::Program {
        id: ID[i],
        rule_json: RULES[i],
    });
    let pair = r::Pair {
        lessons: [
            r::Lesson {
                owner: "a",
                text: "A tags box bag. Who tags box bag? A.",
                mask: &[1, 2, 3],
            },
            r::Lesson {
                owner: "b",
                text: "B lifts lid pot. Who tags lid pot? B.",
                mask: &[2, 3],
            },
        ],
        slots: &[2, 3],
        pattern: &[L("who"), L("tags"), V(2), V(3)],
        programs: &live,
    };
    let pp = pair.pin().unwrap();
    let pivots = [1, 0, 0].map(|i| equal::Pivot {
        rank: i,
        position: i + 2,
        mask_ranks: [i + 1, i],
        anchors: [s(7 + 4 * i, 10 + 4 * i), s(8 + 4 * i, 11 + 4 * i)],
        sources: [s(0, 1); 2],
    });
    let seeds = equal::Evidence {
        closed: true,
        lessons: r::Evidence {
            pin: pp,
            closed: true,
            records: &[
                row(0, 14),
                contact(1, 20, 2, 4),
                contact(2, 25, 7, 3),
                contact(3, 29, 11, 3),
                copy(0, 3, 29, 11, 0, "a"),
                copy(2, 2, 25, 7, 0, "a"),
                copy(3, 2, 25, 7, 0, "a"),
                row(1, 15),
                contact(2, 26, 8, 3),
                contact(3, 30, 12, 3),
                copy(0, 3, 30, 12, 0, "b"),
                copy(2, 2, 26, 8, 0, "b"),
                copy(3, 2, 26, 8, 0, "b"),
            ],
        },
        words: &[(16, 17, 3), (20, 21, 4), (25, 26, 3), (29, 30, 3)].map(|(a, b, n)| Image {
            left: s(a, a + n),
            right: s(b, b + n),
        }),
        pivots: &pivots,
    };
    let (_, mut selection, mut extension, base) = fixture();
    let masks: [&[usize]; 2] = [&[1, 2, 3], &[1, 2, 3, 4, 5]];
    let plan = path::Plan {
        left: Sequence {
            owner: "short",
            text: "Who tags box bag?",
        },
        right: Sequence {
            owner: "long",
            text: QUERY,
        },
        relation: &[
            A, F, F, F, F, F, F, A, F, F, F, F, F, F, F, F, A, A, F, F, F, F, A, A,
        ],
        closed: true,
    };
    let root = plan.pin().unwrap();
    let images = [
        PATH[0],
        PATH[1],
        PATH[2],
        Image {
            left: s(13, 16),
            right: s(21, 24),
        },
    ];
    let item = Submission {
        plan,
        scopes: [
            Scope {
                mask: masks[0],
                closed: true,
                counts: &[
                    count("Who", 1, 0),
                    count("tags", 1, 1),
                    count("box", 1, 1),
                    count("bag", 1, 1),
                ],
            },
            Scope {
                mask: masks[1],
                closed: true,
                counts: &[
                    count("Who", 1, 0),
                    count("tags", 1, 1),
                    count("red", 2, 2),
                    count("lid", 1, 1),
                    count("pot", 1, 1),
                ],
            },
        ],
        evidence: path::Evidence {
            pin: root,
            earliest: Witness::Full(&images),
            latest: Witness::Full(&images),
        },
        ..base
    };
    extension.slot.masks = masks;
    extension.slot.root = root;
    extension.slot.budget = 12;
    extension.pattern = &[L("Who"), L("tags"), V(2), V(3)];
    extension.expanded = &[L("Who"), L("tags"), L("red"), L("red"), V(4), V(5)];
    extension.embedding = &[0, 1, 4, 5];
    extension.projected = &[1, 4, 5];
    selection.slots = pair.slots;
    selection.extension_pin = extension.pin().unwrap();
    let bindings = [
        BINDINGS[0],
        anchor::Binding {
            positions: [3, 5],
            mask_ranks: [2, 4],
            image: images[3],
        },
    ];
    let contacts = [
        ALL[0],
        ALL[1],
        hit(0, 3, s(13, 16), 0, s(11, 14)),
        ALL[2],
        ALL[3],
        ALL[4],
        ALL[5],
        ALL[6],
        hit(1, 4, s(17, 20), 0, s(19, 22)),
        hit(1, 5, s(21, 24), 0, s(29, 32)),
    ];
    let rows = [
        joint::Row {
            side: 0,
            row: 0,
            event: s(0, 14),
            indices: &[0, 1, 2],
        },
        joint::Row {
            side: 1,
            row: 0,
            event: s(0, 32),
            indices: &[3, 4, 7, 8, 9],
        },
    ];
    let context = Context {
        owner: "long",
        probe: "b",
        pin: "",
        fact: FACT,
        question: QUERY,
        question_start: FACT.len() + 1,
        synthesize: false,
    };
    let signals = [
        [Some(D), Some(C)],
        [Some(E), Some(B)],
        [Some(D), Some(B)],
        [Some(D), Some(B)],
    ];
    let worlds = [0, 1, 2, 3].map(|i| World {
        id: ID[i],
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
        world: ID[i],
        decision: worlds[i].decision,
        observation: signals[i][j].unwrap(),
    };
    let initial = [0, 1, 2, 3].map(|i| show(i, 0));
    let active = ACTIVE.map(|i| show(i, 1));
    let first = Forecast {
        session: SESSION,
        pin: FIRST,
        probe: "a",
        cost: 1,
        predictions: &initial,
    };
    for (local, original) in ACTIVE.into_iter().enumerate() {
        selection.pivot = pivots[local].rank;
        let prior = Approval {
            anchor_pin: selection.pin().unwrap(),
            sources: [
                Source {
                    owner: "short",
                    facts: "A tags box bag.",
                    closed: true,
                },
                Source {
                    owner: "long",
                    facts: FACT,
                    closed: true,
                },
            ],
        };
        let goal = cross::Goal {
            program: local,
            pair,
            prior,
            selection,
            extension,
        };
        let fp = prior.pin().unwrap();
        let joint = joint::Evidence {
            pin: joint::pin(fp),
            closed: true,
            rows: &rows,
            facts: facts::Evidence {
                pin: fp,
                closed: true,
                contacts: &contacts,
                anchor: anchor::Evidence {
                    pin: prior.anchor_pin,
                    bindings: &bindings,
                },
            },
        };
        let tgt = if local == 0 {
            copy(0, 3, 13, 11, 0, "a")
        } else {
            copy(original, 2, 9, 7, 0, "a")
        };
        let src = [
            copy(0, 5, 21, 29, 23, "c"),
            copy(2, 4, 17, 19, 0, "b"),
            copy(3, 4, 17, 19, 15, "b"),
        ][local];
        let as_contact = |c: Contact| Record::Contact {
            slot: c.position,
            query: c.query,
            anchor: c.mention,
        };
        let records = std::iter::once(row(2, 14))
            .chain(contacts[..3].iter().copied().map(as_contact))
            .chain([tgt, row(3, 32)])
            .chain(contacts[3..].iter().copied().map(as_contact))
            .chain([src])
            .collect::<Box<[_]>>();
        let choice = cross::choice(equal::pin(pp), local);
        let e = cross::Evidence {
            seeds,
            joint,
            ledger: r::Evidence {
                closed: true,
                pin: cross::pin(choice, joint.pin),
                records: &records,
            },
        };
        let mut previous = None;
        for (case, [observed, offer, b_pin, c_pin]) in PINS.into_iter().enumerate() {
            let entry = Entry::Measured {
                reply: ["Note. D.", "Note. d."][case],
                observed,
                signal: D,
                survivors: &ACTIVE,
            };
            let prefix = Prefix {
                plan,
                programs: &programs,
                first,
                entry,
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
                joint: joint.pin,
                offer,
                probe: "b",
            };
            let rp = reg.pin().unwrap();
            let frozen = freeze(prefix, second, rp, reg, goal, item, e).unwrap();
            assert_eq!(frozen.remaining(), 2);
            assert_eq!(frozen.original(), &ACTIVE);
            assert_eq!(frozen.selected_original(), original);
            if local == 1 && case == 0 {
                // Keep the chosen row. Drop only the other B, which has
                // the same decision but a different original address.
                let rejected = |p, f, g| freeze(p, f, rp, reg, g, item, e).err();
                let mut lost = prefix;
                lost.programs = &programs[..3];
                assert_eq!(rejected(lost, second, goal), Some(Failure::Roster));
                lost = prefix;
                lost.first.predictions = &initial[..3];
                assert_eq!(
                    rejected(lost, second, goal),
                    Some(Failure::Chain(chain::Failure::Roster(0)))
                );
                lost = prefix;
                lost.entry = Entry::Measured {
                    reply: "Note. D.",
                    observed,
                    signal: D,
                    survivors: &[0, 2],
                };
                assert_eq!(
                    rejected(lost, second, goal),
                    Some(Failure::Chain(chain::Failure::Survivors(0)))
                );
                let short = Forecast {
                    predictions: &active[..2],
                    ..second
                };
                assert_eq!(
                    rejected(prefix, short, goal),
                    Some(Failure::Chain(chain::Failure::Roster(1)))
                );
                let mut partial = goal;
                partial.pair.programs = &live[..2];
                assert_eq!(rejected(prefix, second, partial), Some(Failure::Roster));
            }
            if let Some(old) = previous {
                assert_ne!(old, rp);
                assert_eq!(
                    freeze(prefix, second, old, reg, goal, item, e).err(),
                    Some(Failure::Control(control::Error::Approval))
                );
                assert_eq!(
                    freeze(
                        prefix,
                        Forecast {
                            pin: PINS[0][1],
                            ..second
                        },
                        rp,
                        reg,
                        goal,
                        item,
                        e
                    )
                    .err(),
                    Some(Failure::Chain(chain::Failure::Pin(1)))
                );
            }
            previous = Some(rp);
            if local != 0 {
                let mut bad = records.clone();
                let Record::Copy { source, .. } = bad.last_mut().unwrap() else {
                    panic!()
                };
                *source = if local == 1 { s(15, 16) } else { s(0, 1) };
                let changed = cross::Evidence {
                    ledger: r::Evidence {
                        records: &bad,
                        ..e.ledger
                    },
                    ..e
                };
                assert_eq!(
                    freeze(prefix, second, rp, reg, goal, item, changed).err(),
                    Some(Failure::Control(control::Error::Cross(
                        cross::Error::Ledger(r::Failure::Mismatch(13))
                    )))
                );
            }
            let (raw, signal, receipt, survivors, global): (_, _, _, &[usize], &[usize]) =
                if local == 0 {
                    (" C.", C, c_pin, &[0], &[0])
                } else {
                    (" B.", B, b_pin, &[1, 2], &[2, 3])
                };
            assert_eq!(
                checked_record(
                    frozen.into_control(),
                    rp,
                    Context {
                        pin: offer,
                        ..context
                    },
                    Some(raw),
                    4,
                    End::Closed,
                    Change::Nothing
                ),
                Ok(tgt)
            );
            let second_entry = |survivors| Entry::Measured {
                reply: raw,
                observed: receipt,
                signal,
                survivors,
            };
            let transition =
                chain::verify(plan, first, entry, second, second_entry(survivors)).unwrap();
            assert_eq!(&*transition.active, global);
            assert_eq!(transition.remaining, 0);
            if local != 0 {
                for omitted in [&[1][..], &[2][..], &[1, 1][..], &[2, 1][..]] {
                    assert_eq!(
                        chain::verify(plan, first, entry, second, second_entry(omitted)),
                        Err(chain::Failure::Survivors(1))
                    );
                }
                assert_eq!(
                    chain::verify(plan, first, entry, second, second_entry(global)),
                    Err(chain::Failure::Survivors(1))
                );
            }
        }
    }
}
