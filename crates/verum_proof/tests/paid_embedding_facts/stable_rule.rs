use super::*;
use verum_proof::paid_embedding_stable_rule as rule;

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
