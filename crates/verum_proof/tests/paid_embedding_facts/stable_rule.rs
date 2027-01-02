use super::*;
use verum_proof::paid_embedding_stable_rule as rule;

#[path = "../paid_embedding_support/stable_rule_receipt.rs"]
mod receipt;

#[test]
fn an_admitted_matrix_preserves_the_exact_receipt_and_requires_both_paths() {
    with_stable_lesson(|entries, original, item, e| {
        let pins = [equal::pin(entries[1].proof.lessons.pin)];
        let roster = registry(&pins);
        let root = roster.pin().unwrap();
        let g = goal(original);
        let lp = approve(root, g);
        let pin = rule::pin(lp);
        let proof = proof_for(lp, g, e.joint);
        let log = r::Evidence { pin, ..e.ledger };
        let admit = || rule::freeze(root, pin, roster, &entries[1..], g).unwrap();
        let before = admit().verify_with_receipt(item, proof, log).unwrap();
        let prepared = verum_proof::paid_embedding_relation::prepare(
            [item.plan.left, item.plan.right], item.scopes,
        ).unwrap();
        let mut bound = Submission { plan: prepared.plan(), ..item };
        let replay = || admit().with_prepared(&prepared);
        let after = replay().verify_with_receipt(bound, proof, log).unwrap();
        assert_eq!(after.as_bytes(), before.as_bytes());
        bound.evidence.latest = Witness::Missing;
        let why = admit().verify(bound, proof, log).unwrap_err();
        assert_eq!(replay().verify(bound, proof, log).unwrap_err(), why);
    });
}

#[test]
fn check_both_absolute_slots_and_the_full_copy_ledger() {
    with_stable_lesson(|entries, original, item, e| {
        let pins = [equal::pin(entries[1].proof.lessons.pin)];
        let roster = registry(&pins);
        let r = roster.pin().unwrap();
        let g = goal(original);
        let lp = approve(r, g);
        let pin = blake3::derive_key(rule::PROFILE, &lp);
        let proof = proof_for(lp, g, e.joint);
        let token = || rule::freeze(r, pin, roster, &entries[1..], g).unwrap();
        let log = r::Evidence { pin, ..e.ledger };
        // Both public entry points now share one preflight. Neither can
        // accept the other authorization, even with identical typed inputs.
        assert_eq!(
            rule::freeze(r, lp, roster, &entries[1..], g).err(),
            Some(rule::Error::Approval)
        );
        assert_eq!(
            combined::freeze(r, pin, roster, &entries[1..], g).err(),
            Some(Failure::Approval)
        );
        let mut stale = proof;
        stale.pin = pin;
        assert_eq!(
            token().verify(item, stale, log).err(),
            Some(rule::Error::Link(Failure::Approval))
        );
        let mut changed = g;
        changed.facts.sources[1].facts = "B tags RED red lid!";
        assert_eq!(
            rule::freeze(r, pin, roster, &entries[1..], changed).err(),
            Some(rule::Error::Approval)
        );
        changed.facts.sources[1].closed = false;
        assert_eq!(
            rule::freeze(r, pin, roster, &entries[1..], changed).err(),
            Some(rule::Error::Link(Failure::Facts(facts::Error::OpenSource(
                1
            ))))
        );
        let checked = token().verify(item, proof, log).unwrap();
        assert_eq!(checked.pin, pin);
        assert_eq!(
            checked.copies,
            [
                Record::Copy {
                    program: "first",
                    slot: 2,
                    query: s(9, 12),
                    anchor: s(7, 10),
                    source: s(0, 1),
                    value: "a"
                },
                Record::Copy {
                    program: "first",
                    slot: 4,
                    query: s(17, 20),
                    anchor: s(15, 18),
                    source: s(0, 1),
                    value: "b"
                },
            ]
        );
        assert_eq!(
            token().verify(item, proof, e.ledger).err(),
            Some(rule::Error::Approval)
        );
        assert_eq!(
            token()
                .verify(
                    item,
                    proof,
                    r::Evidence {
                        closed: false,
                        ..log
                    }
                )
                .err(),
            Some(rule::Error::Ledger(r::Failure::Open))
        );
        let run = |records: &[Record<'_>]| {
            token()
                .verify(item, proof, r::Evidence { records, ..log })
                .err()
        };
        assert_eq!(
            run(&log.records[..11]),
            Some(rule::Error::Ledger(r::Failure::Missing(11)))
        );
        // The pivot rank is 1 within [1,2]. Its absolute ordinals are
        // 2 and 4; reusing either rank as the absolute slot must fail.
        for (index, rank) in [(3, 1), (11, 3)] {
            let mut records = Box::<[_]>::from(log.records);
            let Record::Copy { slot, .. } = &mut records[index] else {
                panic!()
            };
            *slot = rank;
            assert_eq!(
                run(&records),
                Some(rule::Error::Ledger(r::Failure::Mismatch(index)))
            );
        }
        // Distinguish the common record ceiling from the lower shape bound
        // of joint rows. Exactly at the ceiling row validation is reached.
        let limit = verum_proof::admission::MAX_NODES
            - 2 * entries[1].proof.lessons.records.len()
            - proof.joint.facts.contacts.len()
            - log.records.len();
        let rows = std::iter::repeat_n(proof.joint.rows[0], limit + 1).collect::<Box<[_]>>();
        let mut excess = proof;
        excess.joint.rows = &rows[..limit];
        assert_eq!(
            token().verify(item, excess, log).err(),
            Some(rule::Error::Link(Failure::Joint(rows::Error::Limit)))
        );
        excess.joint.rows = &rows;
        assert_eq!(
            token().verify(item, excess, log).err(),
            Some(rule::Error::Limit)
        );
    });
}

#[path = "../paid_embedding_support/stable_rule_wire.rs"]
mod wire_tests;

#[test]
fn equal_support_must_retain_the_registered_pair_and_check_the_tail() {
    with_stable_lesson(|entries, original, item, e| {
        let first = entries[1];
        let programs = [Program {
            id: "other",
            ..first.pair.programs[0]
        }];
        let mut other = first;
        other.pair.programs = &programs;
        let mut records = Box::<[_]>::from(first.proof.lessons.records);
        for record in records.iter_mut() {
            if let Record::Copy { program, .. } = record {
                *program = "other";
            }
        }
        other.proof.lessons.records = &records;
        other.proof.lessons.pin = other.pair.pin().unwrap();
        let lessons = [first, other, other];
        let pins = lessons.map(|l| equal::pin(l.pair.pin().unwrap()));
        let g = goal(original);
        for pair in 0..3 {
            let reg = stable::Registry {
                pair,
                ..registry(&pins)
            };
            let root = reg.pin().unwrap();
            let lp = approve(root, g);
            let pin = rule::pin(lp);
            let token = rule::freeze(root, pin, reg, &lessons, g).unwrap();
            let log = r::Evidence { pin, ..e.ledger };
            let got = token.verify(item, proof_for(lp, g, e.joint), log);
            if pair == 0 {
                assert_eq!(got.unwrap().copies[0], log.records[3]);
                let reject = |entries: &[Lessons<'_>], why| {
                    assert_eq!(
                        rule::freeze(root, pin, reg, entries, g).err(),
                        Some(rule::Error::Link(Failure::Support(why)))
                    );
                };
                let tail = |e| stable::Error::Lessons(2, e);
                let mut bad = lessons;
                bad[2].proof.closed = false;
                reject(&bad, tail(equal::Error::Open));
                // A valid pair with the same slots but the wrong registered ID.
                bad[2] = first;
                reject(&bad, tail(equal::Error::Approval));
                reject(&[first, other, other, first], stable::Error::Count);

                // Trailing ledger records are outside the pair pin. The last
                // entry is a repeated pair and still needs a full replay.
                let extra = records.iter().copied().chain([records[0]]).collect::<Box<[_]>>();
                bad[2] = other;
                bad[2].proof.lessons.records = &extra;
                reject(&bad, tail(equal::Error::Lessons(r::Failure::Extra(records.len()))));
                bad[2].proof.lessons.records = &records[..records.len() - 1];
                reject(
                    &bad,
                    tail(equal::Error::Lessons(r::Failure::Missing(records.len() - 1))),
                );
            } else {
                assert_eq!(got.err(), Some(rule::Error::Ledger(r::Failure::Mismatch(3))));
            }
        }
    });
}

#[test]
fn same_support_and_pivot_do_not_make_the_relative_rule_applicable() {
    with_stable_lesson(|entries, original, item, e| {
        // Moving the extra lesson contact to the end preserves query offsets.
        // Both edge 0 and offset -2 now succeed on both lessons. They agree
        // on the short target; the second points to RED on the long target.
        let mut wide = entries[1];
        wide.pair.lessons[0].text = "J read pan who. Who read pan? J.";
        const PROGRAMS: &[Program] = &[
            Program {
                id: "first",
                rule_json: r#"{"pivot":1,"width":1,"edge":0,"offset":0,"via":null}"#,
            },
            Program {
                id: "back",
                rule_json: r#"{"pivot":1,"width":1,"offset":-2,"via":null}"#,
            },
        ];
        wide.pair.programs = PROGRAMS;
        let rename = |mut r: Record<'static>| {
            if let Record::Copy { program, .. } = &mut r {
                *program = "back";
            }
            r
        };
        let records = ledger(0, "J read pan who.", "Who read pan?", 16, "j")
            .chain(ledger(1, "K sees cup.", "Who sees cup?", 12, "k"))
            .flat_map(|r| {
                std::iter::once(r).chain(matches!(r, Record::Copy { .. }).then(|| rename(r)))
            })
            .collect::<Box<[_]>>();
        let mut pivot = wide.proof.pivots[0];
        pivot.anchors[0] = s(7, 10);
        let pivots = [pivot, pivot];
        let pp = wide.pair.pin().unwrap();
        let lessons = [Lessons {
            pair: wide.pair,
            proof: equal::Evidence {
                lessons: r::Evidence {
                    pin: pp,
                    closed: true,
                    records: &records,
                },
                pivots: &pivots,
                ..wide.proof
            },
        }];
        let pins = [equal::pin(pp)];
        let first = registry(&pins);
        let back = stable::Registry {
            program: 1,
            ..first
        };
        let g = goal(original);
        let admit = |reg: stable::Registry<'_>| {
            let root = reg.pin().unwrap();
            let lp = approve(root, g);
            let pin = rule::pin(lp);
            let frozen = rule::freeze(root, pin, reg, &lessons, g).unwrap();
            (pin, frozen, proof_for(lp, g, e.joint))
        };
        let (p, f, proof) = admit(first);
        let (q, b, second) = admit(back);
        assert_ne!(p, q);
        assert_eq!(
            f.verify(item, proof, r::Evidence { pin: p, ..e.ledger })
                .unwrap()
                .copies[1],
            e.ledger.records[11]
        );
        assert_eq!(
            rule::freeze(first.pin().unwrap(), p, back, &lessons, g).err(),
            Some(rule::Error::Link(Failure::Support(stable::Error::Approval)))
        );
        let altered = e
            .ledger
            .records
            .iter()
            .copied()
            .map(|mut r| {
                if let Record::Copy { program, .. } = &mut r {
                    *program = "back";
                }
                r
            })
            .collect::<Box<[_]>>();
        let log = r::Evidence {
            pin: q,
            closed: true,
            records: &altered,
        };
        assert_eq!(
            b.verify(item, second, log).err(),
            Some(rule::Error::Ledger(r::Failure::Uncovered {
                window: 3,
                program: 1
            }))
        );
    });
}

#[test]
fn even_identical_words_require_both_original_contact_addresses() {
    with_stable_lesson(|entries, original, item, e| {
        let pins = [equal::pin(entries[1].proof.lessons.pin)];
        let roster = registry(&pins);
        let r = roster.pin().unwrap();
        let mut g = goal(original);
        // Equal bytes, not just equal after folding. Offsets are unchanged.
        let facts = "B tags red red lid.";
        g.facts.sources[1].facts = facts;
        let lp = approve(r, g);
        let pin = rule::pin(lp);
        let proof = proof_for(lp, g, e.joint);
        let check = |records: &[Record<'_>]| {
            rule::freeze(r, pin, roster, &entries[1..], g)
                .unwrap()
                .verify(
                    item,
                    proof,
                    r::Evidence {
                        pin,
                        closed: true,
                        records,
                    },
                )
                .err()
        };
        let query = item.plan.right.text;
        assert_eq!(&query[9..12], &query[13..16]);
        assert_eq!(&facts[7..10], &facts[11..14]);
        assert_eq!(&query[17..20], &facts[15..18]);
        assert_eq!(check(e.ledger.records), None);
        // The selected copy, the other coordinate and all pins stay fixed.
        // A query occurrence, a fact occurrence and the two coordinate
        // systems of the final Copy are independently non-interchangeable.
        for (index, change_query, replacement) in [
            (6, true, s(13, 16)),
            (6, false, s(11, 14)),
            (11, true, s(15, 18)),
            (11, false, s(17, 20)),
        ] {
            let mut log = Box::<[_]>::from(e.ledger.records);
            let (Record::Contact { query, anchor, .. } | Record::Copy { query, anchor, .. }) =
                &mut log[index]
            else {
                panic!()
            };
            let field = if change_query { query } else { anchor };
            assert_ne!(*field, replacement);
            *field = replacement;
            assert_eq!(
                check(&log),
                Some(rule::Error::Ledger(r::Failure::Mismatch(index)))
            );
        }
    });
}

#[test]
fn stable_rule_width_binds_the_row_even_when_the_first_word_is_identical() {
    use verum_proof::paid_embedding_slots::Failure as SlotFailure;
    // Contacts in question order, independent of the row-major ledger.
    // Each red has a match in row zero, but only row one covers the mask.
    const TWO: &[Contact] = &[
        ALL[0],
        ALL[1],
        hit(1, 1, s(4, 8), 1, s(9, 13)),
        hit(1, 2, s(9, 12), 0, s(2, 5)),
        hit(1, 2, s(9, 12), 1, s(14, 17)),
        hit(1, 2, s(9, 12), 1, s(18, 21)),
        hit(1, 3, s(13, 16), 0, s(2, 5)),
        hit(1, 3, s(13, 16), 1, s(14, 17)),
        hit(1, 3, s(13, 16), 1, s(18, 21)),
        hit(1, 4, s(17, 20), 1, s(22, 25)),
    ];
    const ONE: &[Contact] = &[
        TWO[0],
        TWO[1],
        TWO[2],
        TWO[3],
        TWO[4],
        hit(1, 3, s(13, 16), 1, s(18, 21)),
    ];
    with_stable_lesson(|entries, original, base, e| {
        let pins = [equal::pin(entries[1].pair.pin().unwrap())];
        let roster = registry(&pins);
        let r = roster.pin().unwrap();
        for two in [true, false] {
            let mut item = base;
            let mut g = goal(original);
            let x = &mut g.extension;
            if two {
                item.plan.right.text = "Who tags red red lid?";
                item.plan_bytes = b"Who tags box?\nWho tags red red lid?\n";
                item.scope_bytes = b"1,2\n1,2,3,4\n";
                g.facts.sources[1].facts = "B red. B tags red red lid.";
            } else {
                item.plan.right.text = "Who tags red lid?";
                item.plan_bytes = b"Who tags box?\nWho tags red lid?\n";
                item.scope_bytes = b"1,2\n1,2,3\n";
                item.plan.relation = &[A, F, F, F, F, A, F, F, F, F, A, A];
                item.scopes[1].mask = &[1, 2, 3];
                const COUNTS: &[Count<'static>] = &[
                    count("Who", 1, 0),
                    count("tags", 1, 1),
                    count("red", 1, 1),
                    count("lid", 1, 1),
                ];
                item.scopes[1].counts = COUNTS;
                x.slot.masks[1] = item.scopes[1].mask;
                x.slot.budget = 7;
                x.embedding = &[0, 1, 3];
                x.projected = &[1, 3];
                x.expanded = &[L("Who"), L("tags"), L("red"), V(3)];
                g.facts.sources[1].facts = "B red. B tags red lid.";
            }
            x.slot.root = item.plan.pin().unwrap();
            x.slot.ppin = blake3::hash(item.plan_bytes).into();
            x.slot.spin = blake3::hash(item.scope_bytes).into();
            g.selection.extension_pin = x.pin().unwrap();
            g.facts.anchor_pin = g.selection.pin().unwrap();
            let lp = approve(r, g);
            let pin = rule::pin(lp);
            let admit = || rule::freeze(r, pin, roster, &entries[1..], g).unwrap();
            let frozen = admit();

            let mut hi = [PATH[0], PATH[1], PATH[2]];
            let mut lo = hi;
            let mut bindings = [WIDE[0], WIDE[1]];
            if !two {
                lo[2].right = s(9, 12);
                hi[2].right = s(13, 16);
                bindings[1] = anchor::Binding {
                    positions: [2, 3],
                    mask_ranks: [1, 2],
                    image: hi[2],
                };
            }
            item.evidence = path::Evidence {
                pin: g.extension.slot.root,
                earliest: Witness::Full(&lo),
                latest: Witness::Full(&hi),
            };
            let cover = [
                e.joint.rows[0],
                rows::Row {
                    side: 1,
                    row: 1,
                    event: s(7, if two { 25 } else { 21 }),
                    indices: if two { &[2, 4, 8, 9] } else { &[2, 4, 5] },
                },
            ];
            let mut proof = proof_for(lp, g, e.joint);
            proof.joint.rows = &cover;
            proof.joint.facts.contacts = if two { TWO } else { ONE };
            proof.joint.facts.anchor.bindings = &bindings;
            let field = g.facts.sources[1].facts;
            let records = ledger(2, g.facts.sources[0].facts, item.plan.left.text, 0, "a")
                .chain(ledger(3, field, item.plan.right.text, 0, "b"))
                .collect::<Box<[_]>>();
            let log = r::Evidence {
                pin,
                records: &records,
                closed: true,
            };
            let result = frozen.verify(item, proof, log);
            let anchor_error = |why| {
                rule::Error::Link(Failure::Joint(rows::Error::Facts(facts::Error::Anchor(
                    why,
                ))))
            };
            let path_error = |why| {
                anchor_error(anchor::Error::Extension(ext::Error::Replay(
                    SlotFailure::Replay(0, why),
                )))
            };
            let mut partial = item;
            partial.evidence.latest = Witness::Missing;
            assert_eq!(
                admit().verify(partial, proof, log).unwrap_err(),
                path_error(path::Failure::Incomplete)
            );
            if !two {
                assert_eq!(
                    result.unwrap_err(),
                    anchor_error(anchor::Error::Extension(ext::Error::Ambiguous))
                );
                item.evidence.earliest = Witness::Full(&hi);
                assert_eq!(
                    admit().verify(item, proof, log).unwrap_err(),
                    path_error(path::Failure::Mismatch(path::Direction::Earliest))
                );
                continue;
            }
            let got = result.unwrap();
            assert_eq!(got.link.joint.facts.anchor.pivot, WIDE[1]);
            assert_eq!(got.copies[0], records[3]);
            assert_eq!(
                got.copies[1],
                Record::Copy {
                    program: "first",
                    slot: 4,
                    query: s(17, 20),
                    anchor: s(22, 25),
                    source: s(7, 8),
                    value: "b"
                }
            );
            let mut pos = bindings;
            pos[1].positions[1] = 2;
            let mut moved = proof;
            moved.joint.facts.anchor.bindings = &pos;
            assert_eq!(
                admit().verify(item, moved, log).unwrap_err(),
                anchor_error(anchor::Error::Position { slot: 1, side: 1 })
            );
            let mut wrong = cover;
            wrong[1].indices = &[2, 3, 8, 9];
            moved = proof;
            moved.joint.rows = &wrong;
            assert_eq!(
                admit().verify(item, moved, log).unwrap_err(),
                rule::Error::Link(Failure::Joint(rows::Error::Address { index: 1, rank: 1 }))
            );
            // These two mutations keep all joint evidence intact. Only
            // replay of the actual rule on row one can reject the copy.
            assert_eq!(&field[0..1], &field[7..8]);
            for wrong_position in [false, true] {
                let mut altered = records.clone();
                let Record::Copy { source, slot, .. } = &mut altered[14] else {
                    panic!()
                };
                if wrong_position {
                    *slot = 3;
                } else {
                    *source = s(0, 1);
                }
                let changed = r::Evidence {
                    records: &altered,
                    ..log
                };
                assert_eq!(
                    admit().verify(item, proof, changed).unwrap_err(),
                    rule::Error::Ledger(r::Failure::Mismatch(14))
                );
            }
        }
    });
}
