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
    paid_embedding_cross_continuation::{Failure, coverage, freeze},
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

struct Inputs<'a> {
    programs: &'a [Program<'a>],
    plan: Plan<'a>,
    first: Forecast<'a>,
    active: &'a [Published<'a>],
    context: Context<'a>,
    item: Submission<'a>,
    goals: [cross::Goal<'a>; 3],
    proofs: [cross::Evidence<'a>; 3],
    targets: [Record<'a>; 3],
}

fn with_inputs(check: impl FnOnce(Inputs<'_>)) {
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
    let paths = [0usize, 1, 2].map(|local| {
        let original = ACTIVE[local];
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
        (goal, joint, tgt, records)
    });
    let proofs = [0usize, 1, 2].map(|local| {
        let (_, joint, _, ref records) = paths[local];
        let choice = cross::choice(equal::pin(pp), local);
        cross::Evidence {
            seeds,
            joint,
            ledger: r::Evidence {
                closed: true,
                pin: cross::pin(choice, joint.pin),
                records,
            },
        }
    });
    check(Inputs {
        programs: &programs,
        plan,
        first,
        active: &active,
        context,
        item,
        goals: paths.each_ref().map(|p| p.0),
        proofs,
        targets: paths.each_ref().map(|p| p.2),
    });
}

#[test]
fn two_worlds_with_one_reading_retain_both_registered_sites() {
    with_inputs(individual)
}

fn individual(input: Inputs<'_>) {
    let Inputs {
        programs,
        plan,
        first,
        active,
        context,
        item,
        goals,
        proofs,
        targets,
    } = input;
    let initial = first.predictions;
    let live = goals[0].pair.programs;
    for (local, original) in ACTIVE.into_iter().enumerate() {
        let goal = goals[local];
        let e = proofs[local];
        let tgt = targets[local];
        let choice = cross::choice(equal::pin(e.seeds.lessons.pin), local);
        let joint = e.joint;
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
                programs,
                first,
                entry,
            };
            let second = Forecast {
                session: SESSION,
                pin: offer,
                probe: "b",
                cost: 2,
                predictions: active,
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
                let mut bad = Box::<[_]>::from(e.ledger.records);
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

// Compute the independent approval from the declared goals and original
// publication, before considering the physical ledgers or a control reply.
fn slots(goals: [cross::Goal<'_>; 3], offer: &str) -> [coverage::Slot; 3] {
    [0usize, 1, 2].map(|local| {
        let goal = goals[local];
        let registration = control::Registration {
            choice: cross::choice(equal::pin(goal.pair.pin().unwrap()), local),
            joint: joint::pin(goal.prior.pin().unwrap()),
            offer,
            probe: "b",
        };
        coverage::Slot {
            original: ACTIVE[local],
            rpin: registration.pin().unwrap(),
        }
    })
}

fn approval(slots: &[coverage::Slot]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key("verum-ascii-cross-continuation-coverage/1");
    h.update(&(slots.len() as u64).to_le_bytes());
    for slot in slots {
        h.update(&(slot.original as u64).to_le_bytes());
        h.update(&slot.rpin);
    }
    h.finalize().into()
}

fn batch<'a>(
    input: &Inputs<'a>,
) -> (
    Prefix<'a>,
    Forecast<'a>,
    coverage::Scene<'a>,
    [coverage::Proof<'a>; 3],
) {
    use coverage::{Proof, Scene};
    let [observed, offer, _, _] = PINS[0];
    let prefix = Prefix {
        plan: input.plan,
        programs: input.programs,
        first: input.first,
        entry: Entry::Measured {
            reply: "Note. D.",
            observed,
            signal: D,
            survivors: &ACTIVE,
        },
    };
    let second = Forecast {
        session: SESSION,
        pin: offer,
        probe: "b",
        cost: 2,
        predictions: input.active,
    };
    let first = input.goals[0];
    let scene = Scene {
        pair: first.pair,
        sources: first.prior.sources,
        item: input.item,
        extension: first.extension,
        seeds: input.proofs[0].seeds,
    };
    let proofs = input.proofs.map(|e| Proof {
        joint: e.joint,
        ledger: e.ledger,
    });
    (prefix, second, scene, proofs)
}

#[test]
fn all_live_worlds_require_their_own_proof_before_the_same_control() {
    use coverage::{Error as E, Proof, Registry, freeze_all};
    with_inputs(|input| {
        let (prefix, second, scene, proofs) = batch(&input);
        let offer = second.pin;
        let pins = slots(input.goals, offer);
        let registered = Registry {
            closed: true,
            slots: &pins,
        };
        let approved = approval(&pins);
        assert_eq!(registered.pin(), Ok(approved));
        let all = freeze_all(prefix, second, approved, registered, scene, &proofs).unwrap();
        assert_eq!(all.remaining(), 2);
        let rows = all.into_rows();
        assert_eq!(rows.len(), 3);
        let expected = [
            copy(0, 5, 21, 29, 23, "c"),
            copy(2, 4, 17, 19, 0, "b"),
            copy(3, 4, 17, 19, 15, "b"),
        ];
        for (i, row) in IntoIterator::into_iter(rows).enumerate() {
            assert_eq!(row.slot().original, ACTIVE[i]);
            assert_eq!(row.slot().rpin, pins[i].rpin);
            assert_eq!(row.long_copy(), expected[i]);
            // One identical external B response is compared locally against
            // all three controls. The C prediction must not receive a target.
            let result = checked_record(
                row.into_control(),
                pins[i].rpin,
                Context {
                    pin: offer,
                    ..input.context
                },
                Some(" B."),
                4,
                End::Closed,
                Change::Nothing,
            );
            if i == 0 {
                assert_eq!(result, Err(control::Error::ControlMismatch));
            } else {
                assert_eq!(result, Ok(input.targets[i]));
            }
        }

        let rejected = |pin, registry, items: &[Proof<'_>]| {
            freeze_all(prefix, second, pin, registry, scene, items).err()
        };
        assert_eq!(
            rejected(
                approved,
                Registry {
                    closed: false,
                    ..registered
                },
                &proofs
            ),
            Some(E::Open)
        );
        assert_eq!(rejected(approved, registered, &proofs[..2]), Some(E::Count));
        // Even with a fresh approval for a shortened register, the original
        // publication still requires the last B. Local indices are not IDs.
        let short = Registry {
            closed: true,
            slots: &pins[..2],
        };
        assert_eq!(
            rejected(approval(short.slots), short, &proofs[..2]),
            Some(E::Roster)
        );
        let mut renumbered = pins;
        renumbered[1].original = 1;
        let wrong = Registry {
            closed: true,
            slots: &renumbered,
        };
        assert_eq!(
            rejected(approval(&renumbered), wrong, &proofs),
            Some(E::Roster)
        );
        let mut duplicate = pins;
        duplicate[2] = pins[1];
        assert_eq!(
            rejected(
                approval(&duplicate),
                Registry {
                    closed: true,
                    slots: &duplicate
                },
                &proofs
            ),
            Some(E::Order(2))
        );

        let mut exchanged = pins;
        exchanged[1].rpin = pins[2].rpin;
        exchanged[2].rpin = pins[1].rpin;
        let swapped = Registry {
            closed: true,
            slots: &exchanged,
        };
        assert_eq!(rejected(approved, swapped, &proofs), Some(E::Approval));
        assert_eq!(
            rejected(approval(&exchanged), swapped, &proofs),
            Some(E::Row {
                local: 1,
                cause: Failure::Control(control::Error::Approval)
            })
        );

        // Different first raw reply with identical signal, valid new offer,
        // stale full registry. It must not authorize the old controls.
        let changed = Prefix {
            entry: Entry::Measured {
                reply: "Note. d.",
                observed: PINS[1][0],
                signal: D,
                survivors: &ACTIVE,
            },
            ..prefix
        };
        let new = Forecast {
            pin: PINS[1][1],
            ..second
        };
        assert_eq!(
            freeze_all(changed, new, approved, registered, scene, &proofs).err(),
            Some(E::Row {
                local: 0,
                cause: Failure::Control(control::Error::Approval)
            })
        );
        let fresh = slots(input.goals, new.pin);
        assert!(
            freeze_all(
                changed,
                new,
                approval(&fresh),
                Registry {
                    closed: true,
                    slots: &fresh
                },
                scene,
                &proofs
            )
            .is_ok()
        );

        let mut replaced = proofs;
        replaced[2] = proofs[1];
        assert_eq!(
            rejected(approved, registered, &replaced),
            Some(E::Row {
                local: 2,
                cause: Failure::Control(control::Error::Cross(cross::Error::Approval))
            })
        );
        // Keep the published rule ID and all pins. Move only its final
        // address to the other B. No partial controls may escape on failure.
        let mut altered = Box::<[_]>::from(proofs[2].ledger.records);
        altered[13] = copy(3, 4, 17, 19, 0, "b");
        let mut wrong_site = proofs;
        wrong_site[2].ledger.records = &altered;
        assert_eq!(
            rejected(approved, registered, &wrong_site),
            Some(E::Row {
                local: 2,
                cause: Failure::Control(control::Error::Cross(cross::Error::Ledger(
                    r::Failure::Mismatch(13)
                )))
            })
        );
    });
}

#[test]
fn one_journal_binds_every_control_and_the_ordered_survivors() {
    use super::cross_control::with_record;
    use coverage::{Comparison, ObservationError as Rejected, Registry};
    use verum_proof::{paid_lifecycle as life, paid_suffix as suffix};
    with_inputs(|input| {
        let (prefix, second, scene, proofs) = batch(&input);
        let pins = slots(input.goals, second.pin);
        let before = approval(&pins);
        let registry = Registry {
            closed: true,
            slots: &pins,
        };
        let context = Context {
            pin: second.pin,
            ..input.context
        };
        let run = |raw, n, end, change, survivors: &[usize], prior: Option<[u8; 32]>| {
            let admitted =
                coverage::freeze_all(prefix, second, before, registry, scene, &proofs).unwrap();
            with_record(context, raw, n, end, change, |a, e, t| {
                let mut bytes = [0u8; 64];
                bytes[..32].copy_from_slice(&before);
                bytes[32..].copy_from_slice(&a.trace_blake3);
                let pin =
                    blake3::derive_key("verum-ascii-cross-continuation-observation/1", &bytes);
                assert_eq!(pin, coverage::observation_pin(before, a.trace_blake3));
                (
                    pin,
                    admitted.observe(prior.unwrap_or(pin), a, e, t, survivors),
                )
            })
        };
        let b = Some(" B.");
        let (old, got) = run(b, 4, End::Closed, Change::Nothing, &[1, 2], None);
        let expected = [0usize, 1, 2].map(|i| Comparison {
            original: ACTIVE[i],
            target: (i != 0).then_some(input.targets[i]),
        });
        assert_eq!(got.unwrap().as_ref(), &expected);
        for survivors in [&[1][..], &[1, 1], &[2, 1], &[2, 3]] {
            assert_eq!(
                run(b, 4, End::Closed, Change::Nothing, survivors, Some(old)).1,
                Err(Rejected::Survivors)
            );
        }
        // A different raw spelling has the very same projection and IDs.
        let (new, result) = run(
            Some(" b."),
            4,
            End::Closed,
            Change::Nothing,
            &[1, 2],
            Some(old),
        );
        assert_ne!(old, new);
        assert_eq!(result, Err(Rejected::History));
        assert_eq!(
            run(
                Some(" b."),
                4,
                End::Closed,
                Change::Nothing,
                &[1, 2],
                Some(new)
            )
            .1
            .unwrap()
            .as_ref(),
            &expected
        );
        let (_, c) = run(Some(" C."), 4, End::Closed, Change::Nothing, &[0], None);
        assert_eq!(
            c.unwrap().as_ref(),
            &[0usize, 1, 2].map(|i| Comparison {
                original: ACTIVE[i],
                target: (i == 0).then_some(input.targets[i])
            })
        );

        // Re-approve each invalid journal. Digest equality cannot excuse
        // an order error, a missing commit, a changed reply or a loss.
        use control::Error::{NoSignal, Trace};
        use life::Failure::{AfterRead, ChangedReply, Order};
        for (raw, n, change, reason) in [
            (b, 4, Change::Swap, Trace(Order(1))),
            (b, 4, Change::ChangedRecord, Trace(ChangedReply)),
            (None, 3, Change::Nothing, Trace(AfterRead)),
            (
                None,
                4,
                Change::Nothing,
                NoSignal(life::Outcome::Recorded(suffix::Outcome::Loss)),
            ),
        ] {
            assert_eq!(
                run(raw, n, End::Closed, change, &[], None).1,
                Err(Rejected::Control(reason))
            );
        }
    });
}

#[test]
fn shared_replay_is_local_lazy_and_checks_each_physical_row() {
    use coverage::{Error as E, Registry, freeze_all};
    use verum_proof::paid_embedding_slots::Failure as SlotError;

    with_inputs(|input| {
        let (prefix, second, mut scene, mut proofs) = batch(&input);
        let mut pins = slots(input.goals, second.pin);
        let run = |scene, proofs: &[coverage::Proof<'_>], slots: &[coverage::Slot]| {
            let registry = Registry {
                closed: true,
                slots,
            };
            freeze_all(prefix, second, approval(slots), registry, scene, proofs).err()
        };
        let rejected = |local, cause| {
            Some(E::Row {
                local,
                cause: Failure::Control(control::Error::Cross(cause)),
            })
        };
        let fact_error = |reason| cross::Error::Joint(joint::Error::Facts(reason));

        // Three controls share two lesson pivots. None may skip the second
        // proof at the same pivot or substitute the other B's contacts.
        assert_eq!(run(scene, &proofs, &pins), None);
        let mut partial = proofs;
        partial[2].joint.facts.contacts = &proofs[2].joint.facts.contacts[..9];
        assert_eq!(
            run(scene, &partial, &pins),
            rejected(2, fact_error(facts::Error::Missing(9)))
        );
        let mut stale = scene;
        stale.item.evidence.latest = Witness::Missing;
        let replay_error = |cause| {
            fact_error(facts::Error::Anchor(anchor::Error::Extension(
                ext::Error::Replay(SlotError::Replay(0, cause)),
            )))
        };
        assert_eq!(
            run(stale, &proofs, &pins),
            rejected(0, replay_error(path::Failure::Incomplete))
        );
        stale.seeds.closed = false;
        assert_eq!(
            run(stale, &proofs, &pins),
            rejected(0, cross::Error::Equal(equal::Error::Open))
        );
        partial[0].ledger.pin[0] ^= 1;
        assert_eq!(
            run(stale, &partial, &pins),
            rejected(0, cross::Error::Approval)
        );

        // The common witness visits six right words in each direction.
        // Independently re-register every row with one step too few.
        scene.extension.slot.budget = 11;
        let mut goals = input.goals;
        for (local, goal) in goals.iter_mut().enumerate() {
            goal.extension = scene.extension;
            goal.selection.extension_pin = scene.extension.pin().unwrap();
            goal.prior.anchor_pin = goal.selection.pin().unwrap();
            let proof = &mut proofs[local];
            proof.joint.facts.anchor.pin = goal.prior.anchor_pin;
            proof.joint.facts.pin = goal.prior.pin().unwrap();
            proof.joint.pin = joint::pin(proof.joint.facts.pin);
            let choice = cross::choice(equal::pin(scene.seeds.lessons.pin), local);
            proof.ledger.pin = cross::pin(choice, proof.joint.pin);
        }
        pins = slots(goals, second.pin);
        assert_eq!(
            run(scene, &proofs, &pins),
            rejected(0, replay_error(path::Failure::Budget))
        );
    });
}
