use super::*;

fn choice() -> [u8; 32] {
    bridge::choice(equal::pin(PAIR.pin().unwrap()), 0)
}

// Re-register both scene layers, leaving the historical program choice fixed.
fn reseal(goal: &mut Goal<'_>, proof: &mut Evidence<'_>) -> [u8; 32] {
    goal.selection.extension_pin = goal.extension.pin().unwrap();
    goal.prior.anchor_pin = goal.selection.pin().unwrap();
    proof.joint.facts.anchor.pin = goal.prior.anchor_pin;
    proof.joint.facts.pin = goal.prior.pin().unwrap();
    proof.joint.pin = joint::pin(proof.joint.facts.pin);
    proof.ledger.pin = bridge::pin(choice(), proof.joint.pin);
    proof.ledger.pin
}

#[test]
fn a_fresh_scene_cannot_replace_a_lesson_or_exchange_same_output_rules() {
    run(0, false, false, false, |old, mut goal, item, mut proof| {
        // New raw registration, same physical positions and folded words.
        goal.prior.sources[1].facts = "B tags RED RED lid.";
        let pin = reseal(&mut goal, &mut proof);
        assert_ne!(pin, old);
        bridge::verify(pin, goal, item, proof).unwrap();
        let mut pivots = Box::<[_]>::from(proof.seeds.pivots);
        pivots[0].anchors.swap(0, 1);
        let mut changed = proof;
        changed.seeds.pivots = &pivots;
        assert_eq!(
            bridge::verify(pin, goal, item, changed),
            Err(Error::Equal(equal::Error::Address {
                side: 0,
                program: 0
            }))
        );
        let mut records = Box::<[_]>::from(proof.seeds.lessons.records);
        records.swap(3, 4); // two correct answers at one source, different rule IDs
        let mut changed = proof;
        changed.seeds.lessons.records = &records;
        assert_eq!(
            bridge::verify(pin, goal, item, changed),
            Err(Error::Equal(equal::Error::Lessons(r::Failure::Mismatch(3))))
        );
        let mut changed = goal;
        changed.pair.lessons.swap(0, 1);
        let mut other = proof;
        other.seeds.lessons.pin = changed.pair.pin().unwrap();
        assert_ne!(
            bridge::choice(equal::pin(other.seeds.lessons.pin), 0),
            choice()
        );
        assert_eq!(
            bridge::verify(pin, changed, item, other),
            Err(Error::Approval)
        );
    });
}

#[test]
fn fresh_masks_need_physical_evidence_even_when_the_image_and_choice_agree() {
    run(0, false, false, false, |old, mut goal, item, proof| {
        // Change both inventories. Removing tags symmetrically leaves the
        // full word matrix unchanged. It shifts both ranks by one.
        let masks = [&[2][..], &[2, 3, 4][..]];
        let mut counts = item.scopes.map(|scope| Box::<[_]>::from(scope.counts));
        counts[0][1].selected = 0;
        counts[1][1].selected = 0;
        let item = Submission {
            scopes: [0, 1].map(|i| Scope {
                counts: &counts[i],
                mask: masks[i],
                closed: true,
            }),
            scope_bytes: b"scope without tags",
            ..item
        };
        goal.extension.slot.spin = blake3::hash(item.scope_bytes).into();
        goal.extension.slot.masks = masks;
        goal.extension.projected = &[4];
        let mut e = proof;
        let pin = reseal(&mut goal, &mut e);
        assert_ne!(pin, old);
        assert_eq!(
            bridge::verify(pin, goal, item, e),
            Err(Error::Joint(joint::Error::Facts(facts::Error::Anchor(
                anchor::Error::Rank { slot: 0, side: 0 }
            ))))
        );
        let binding = [anchor::Binding {
            mask_ranks: [0, 2],
            ..BINDINGS[0]
        }];
        e.joint.facts.anchor.bindings = &binding;
        // Correcting the ranks alone still leaves tags in both raw fields.
        assert_eq!(
            bridge::verify(pin, goal, item, e),
            Err(Error::Joint(joint::Error::Facts(facts::Error::Mask {
                side: 0,
                position: 1
            })))
        );
        goal.prior.sources[0].facts = "A sees box.";
        goal.prior.sources[1].facts = "B does RED red lid.";
        let corrected = reseal(&mut goal, &mut e);
        let contacts = [ALL[1], ALL[3], ALL[4], ALL[5], ALL[6], ALL[7]];
        let rows = [
            joint::Row {
                side: 0,
                row: 0,
                event: s(0, 10),
                indices: &[0],
            },
            joint::Row {
                side: 1,
                row: 0,
                event: s(0, 18),
                indices: &[1, 4, 5],
            },
        ];
        let records = ledger(2, "A sees box.", item.plan.left.text, 0, "a")
            .chain(ledger(
                3,
                "B does RED red lid.",
                item.plan.right.text,
                0,
                "b",
            ))
            .collect::<Box<[_]>>();
        e.joint.facts.contacts = &contacts;
        e.joint.rows = &rows;
        e.ledger.records = &records;
        let got = bridge::verify(corrected, goal, item, e).unwrap();
        assert_eq!(got.joint.facts.anchor.pivot, binding[0]);
        assert_eq!(got.joint.facts.contacts, [1, 5]);
    });
}

#[test]
fn physical_row_order_matters_under_a_fresh_joint_pin() {
    run(0, false, false, false, |_, goal, item, proof| {
        for (raw, row, offset) in [
            ("B tags RED red lid. Z.", 0, 0),
            ("Z. B tags RED red lid.", 1, 3),
        ] {
            let mut g = goal;
            g.prior.sources[1].facts = raw;
            let mut e = proof;
            let pin = reseal(&mut g, &mut e);
            let mut contacts = Box::<[_]>::from(proof.joint.facts.contacts);
            for c in &mut contacts[2..] {
                c.row = row;
                c.mention.start += offset;
                c.mention.end += offset;
            }
            let mut rows = Box::<[_]>::from(proof.joint.rows);
            rows[1].row = row;
            rows[1].event = s(offset, 18 + offset);
            let records = ledger(2, "A tags box.", item.plan.left.text, 0, "a")
                .chain(ledger(3, raw, item.plan.right.text, 0, "b"))
                .collect::<Box<[_]>>();
            e.joint.facts.contacts = &contacts;
            e.joint.rows = &rows;
            e.ledger.records = &records;
            let good = bridge::verify(pin, g, item, e).unwrap();
            assert!(matches!(good.copies[1], Record::Copy {anchor, source, ..}
                if anchor == s(15 + offset,18 + offset) && source == s(offset,1 + offset)));
            let mut swapped = records.clone();
            swapped.swap(4, if row == 0 { 12 } else { 5 });
            e.ledger.records = &swapped;
            assert_eq!(
                bridge::verify(pin, g, item, e),
                Err(Error::Ledger(r::Failure::Mismatch(4)))
            );
            let reversed = [rows[1], rows[0]];
            e.joint.rows = &reversed;
            e.ledger.records = &records;
            assert_eq!(
                bridge::verify(pin, g, item, e),
                Err(Error::Joint(joint::Error::Order(1)))
            );
        }
    });
}

#[test]
fn even_an_incomplete_second_row_can_offer_a_competing_source() {
    run(0, false, false, false, |_, mut goal, item, proof| {
        let raw = "B tags RED red lid. B lifts lid.";
        goal.prior.sources[1].facts = raw;
        let mut e = proof;
        let pin = reseal(&mut goal, &mut e);
        // ALL[8] is the second lid at [28,31). The row lacks both red tokens
        // and has no joint injection, but it covers the registered variable.
        e.joint.facts.contacts = &ALL;
        let log = ledger(2, "A tags box.", item.plan.left.text, 0, "a")
            .chain(ledger(3, raw, item.plan.right.text, 0, "b"))
            .collect::<Box<[_]>>();
        assert_eq!(log.len(), 15);
        e.ledger.records = &log;
        assert_eq!(
            bridge::verify(pin, goal, item, e),
            Err(Error::Ledger(r::Failure::CompetingAddresses(3)))
        );
        e.ledger.records = &log[..14];
        assert_eq!(
            bridge::verify(pin, goal, item, e),
            Err(Error::Ledger(r::Failure::Missing(14)))
        );
    });
}

#[test]
fn equal_width_keeps_the_original_width_and_complete_roster() {
    run(0, false, false, false, |_, goal, item, e| {
        let pp = PAIR.pin().unwrap();
        let frozen = equal::verify(equal::pin(pp), PAIR, e.seeds).unwrap();
        let trial = r::Trial {
            target: r::Scene {
                owner: "short",
                facts: "A tags box.",
                question: item.plan.left.text,
                mask: goal.extension.slot.masks[0],
            },
            control: r::Scene {
                owner: "long",
                facts: "B tags RED red lid.",
                question: item.plan.right.text,
                mask: goal.extension.slot.masks[1],
            },
        };
        let p = trial.pin(pp).unwrap();
        assert_eq!(
            r::verify(&frozen, trial, p, r::Evidence { pin: p, ..e.ledger }).err(),
            Some(r::Failure::Unsupported)
        );
        let same = r::Trial {
            control: r::Scene {
                facts: "B lifts lid.",
                question: "Who tags lid?",
                mask: &[2],
                ..trial.control
            },
            ..trial
        };
        let p = same.pin(pp).unwrap();
        let seeds = e.seeds.lessons.records;
        let mut records = [
            Record::Row {
                window: 2,
                row: 0,
                event: s(0, 10),
            },
            Record::Contact {
                slot: 1,
                query: s(4, 8),
                anchor: s(2, 6),
            },
            Record::Contact {
                slot: 2,
                query: s(9, 12),
                anchor: s(7, 10),
            },
            seeds[3],
            seeds[4],
            Record::Row {
                window: 3,
                row: 0,
                event: s(0, 11),
            },
            Record::Contact {
                slot: 2,
                query: s(9, 12),
                anchor: s(8, 11),
            },
            seeds[7],
            seeds[8],
        ];
        for i in [3, 4, 7, 8] {
            if let Record::Copy { ref mut query, .. } = records[i] {
                *query = s(9, 12);
            }
        }
        let replay = |records| {
            r::verify(
                &frozen,
                same,
                p,
                r::Evidence {
                    pin: p,
                    closed: true,
                    records,
                },
            )
            .err()
        };
        assert_eq!(replay(&records), None);
        assert_eq!(replay(&records[..8]), Some(r::Failure::Missing(8)));
    });
}
