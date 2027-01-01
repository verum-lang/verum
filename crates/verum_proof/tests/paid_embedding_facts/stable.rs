//! Use exactly the two registered reductions from the /1 boundary test.
use super::*;
use verum_proof::paid_embedding_stable::{self as stable, Registry};

#[test]
fn retained_variable_adds_a_competitor_before_the_program_choice() {
    with_stable_lesson(|entries, goal, _, _| {
        let wide = anchor::Approval {
            slots: entries[1].pair.slots,
            pivot: 1,
            ..goal.selection
        };
        for roster in [entries, [entries[1], entries[0]]] {
            let pins = roster.map(|e| equal::pin(e.pair.pin().unwrap()));
            for pair in 0..2 {
                let registry = Registry {
                    closed: true,
                    lesson_pins: &pins,
                    pair,
                    program: 0,
                };
                let selected = if roster[pair].pair.slots.len() == 1 {
                    goal.selection
                } else {
                    wide
                };
                let rp = registry.pin().unwrap();
                let approved = stable::pin(rp, selected.pin().unwrap());
                let check = |es: &[Lessons<'_>]| {
                    stable::freeze(rp, approved, registry, es, selected, goal.extension).err()
                };
                assert_eq!(
                    check(&roster),
                    Some(E::Ambiguous {
                        first: 0,
                        second: 1
                    })
                );
                assert_eq!(check(&roster[..1]), Some(E::Count));
            }
        }
        let mut tail = entries[0];
        tail.proof.closed = false;
        let all = [entries[0], entries[1], tail];
        let pins = all.map(|e| equal::pin(e.pair.pin().unwrap()));
        let r = Registry {
            closed: true,
            lesson_pins: &pins,
            pair: 0,
            program: 0,
        };
        let rp = r.pin().unwrap();
        let gp = stable::pin(rp, goal.selection.pin().unwrap());
        assert_eq!(
            stable::freeze(rp, gp, r, &all, goal.selection, goal.extension).err(),
            Some(E::Lessons(2, equal::Error::Open))
        );
    });
}

#[test]
fn retained_variable_is_allowed_only_under_its_registered_goal() {
    with_stable_lesson(|entries, goal, item, evidence| {
        let e = entries[1];
        let selection = anchor::Approval {
            slots: e.pair.slots,
            pivot: 1,
            ..goal.selection
        };
        let ap = selection.pin().unwrap();
        let pins = [equal::pin(e.pair.pin().unwrap())];
        let r = Registry {
            closed: true,
            lesson_pins: &pins,
            pair: 0,
            program: 0,
        };
        // Independent fixed-width encoding. [0], count 1, one equal pin,
        // then the selected pair and program (both u64 LE zero).
        let mut first = [0u8; 57];
        first[1] = 1;
        first[9..41].copy_from_slice(&pins[0]);
        let rp = blake3::derive_key("verum-ascii-embedding-support/2", &first);
        let mut second = [1u8; 65];
        second[1..33].copy_from_slice(&rp);
        second[33..].copy_from_slice(&ap);
        let gp = blake3::derive_key("verum-ascii-embedding-support/2", &second);
        assert_eq!(r.pin(), Ok(rp));
        assert_eq!(stable::pin(rp, ap), gp);
        let old = blake3::derive_key("verum-ascii-embedding-support/1", &second);
        let admit = || stable::freeze(rp, gp, r, &[e], selection, goal.extension).unwrap();
        let bindings = [
            anchor::Binding {
                positions: [1, 1],
                mask_ranks: [0, 0],
                image: PATH[1],
            },
            BINDINGS[0],
        ];
        let proof = stable::Evidence {
            pin: gp,
            anchor: anchor::Evidence {
                pin: ap,
                bindings: &bindings,
            },
        };
        let got = admit().verify(item, proof).unwrap();
        assert_eq!(got.pin, gp);
        assert_eq!(got.anchor.pivot, bindings[1]);
        assert_eq!(
            got.anchor.extension.embedding.outcome,
            path::Outcome::Unique
        );
        assert_eq!(
            admit().verify(item, stable::Evidence { pin: old, ..proof }),
            Err(E::Approval)
        );
        assert_eq!(
            stable::freeze(rp, old, r, &[e], selection, goal.extension).err(),
            Some(E::Approval)
        );
        assert_eq!(
            stable::freeze(
                rp,
                gp,
                Registry { program: 1, ..r },
                &[e],
                selection,
                goal.extension
            )
            .err(),
            Some(E::Approval)
        );
        assert_eq!(
            stable::freeze(rp, gp, r, &[e], goal.selection, goal.extension).err(),
            Some(E::Approval)
        );
        assert_eq!(
            admit().verify(
                item,
                stable::Evidence {
                    pin: gp,
                    anchor: evidence.joint.facts.anchor
                }
            ),
            Err(E::Anchor(anchor::Error::Approval))
        );
        let mut moved = bindings;
        moved[0].image.right = s(9, 12);
        let bad = stable::Evidence {
            pin: gp,
            anchor: anchor::Evidence {
                pin: ap,
                bindings: &moved,
            },
        };
        assert_eq!(
            admit().verify(item, bad),
            Err(E::Anchor(anchor::Error::Span { slot: 0, side: 1 }))
        );
    });
}

#[test]
fn no_variable_from_a_relabelled_constant_even_with_new_pins() {
    with_stable_lesson(|entries, goal, _, _| {
        let mut fake = entries[1];
        // Same mask and byte intervals. Both lessons now say read.
        fake.pair.lessons[1].text = "K read cup. Who read cup? K.";
        fake.proof.lessons.pin = fake.pair.pin().unwrap();
        let pins = [equal::pin(fake.proof.lessons.pin)];
        let r = Registry {
            closed: true,
            lesson_pins: &pins,
            pair: 0,
            program: 0,
        };
        let selection = anchor::Approval {
            slots: fake.pair.slots,
            pivot: 1,
            ..goal.selection
        };
        let rp = r.pin().unwrap();
        let gp = stable::pin(rp, selection.pin().unwrap());
        assert_eq!(
            stable::freeze(rp, gp, r, &[fake], selection, goal.extension).err(),
            Some(E::Lessons(0, equal::Error::Lessons(r::Failure::Pattern(1))))
        );
    });
}

#[test]
fn two_stable_variables_cannot_coalesce_even_on_a_unique_path() {
    with_stable_lesson(|entries, goal, item, _| {
        let plan = path::Plan {
            left: Sequence {
                text: "Who tags tags?",
                ..item.plan.left
            },
            right: Sequence {
                text: "Who tags red red tags?",
                ..item.plan.right
            },
            relation: &[A, F, F, F, F, F, A, F, F, A, F, A, F, F, A],
            closed: true,
        };
        let root = plan.pin().unwrap();
        let images = [
            PATH[0],
            PATH[1],
            Image {
                left: s(9, 13),
                right: s(17, 21),
            },
        ];
        let source = Submission {
            plan,
            scopes: [
                Scope {
                    counts: &[count("Who", 1, 0), count("tags", 2, 2)],
                    ..item.scopes[0]
                },
                Scope {
                    counts: &[count("Who", 1, 0), count("tags", 2, 2), count("red", 2, 2)],
                    ..item.scopes[1]
                },
            ],
            evidence: path::Evidence {
                pin: root,
                earliest: Witness::Full(&images),
                latest: Witness::Full(&images),
            },
            ..item
        };
        let extension = ext::Approval {
            slot: Slot {
                root,
                ..goal.extension.slot
            },
            pattern: &[L("Who"), L("tags"), L("tags")],
            expanded: &[L("Who"), L("tags"), L("red"), L("red"), L("tags")],
            ..goal.extension
        };
        let xp = extension.pin().unwrap();
        assert_eq!(
            ext::verify(xp, extension, source)
                .unwrap()
                .embedding
                .outcome,
            path::Outcome::Unique
        );
        let e = entries[1];
        let choice = anchor::Approval {
            extension_pin: xp,
            slots: e.pair.slots,
            pivot: 1,
        };
        let pins = [equal::pin(e.pair.pin().unwrap())];
        let r = Registry {
            closed: true,
            lesson_pins: &pins,
            pair: 0,
            program: 0,
        };
        let rp = r.pin().unwrap();
        let gp = stable::pin(rp, choice.pin().unwrap());
        assert_eq!(
            stable::freeze(rp, gp, r, &[e], choice, extension).err(),
            Some(E::UnsupportedChoice)
        );
    });
}

#[test]
fn both_policies_check_the_full_registry_before_comparing_templates() {
    with_stable_lesson(|entries, goal, _, _| {
        let pins = entries.map(|e| equal::pin(e.pair.pin().unwrap()));
        let old = masks::Approval {
            closed: true,
            lesson_pins: &pins,
            pair: 0,
            program: 0,
            anchor_pin: goal.selection.pin().unwrap(),
        };
        let new = Registry {
            closed: true,
            lesson_pins: &pins,
            pair: 0,
            program: 0,
        };
        let rp = new.pin().unwrap();
        let gp = stable::pin(rp, old.anchor_pin);
        let reject = |provided: &[Lessons<'_>], selection, why| {
            let a = masks::freeze(old, provided, selection, goal.extension).err();
            let b = stable::freeze(rp, gp, new, provided, selection, goal.extension).err();
            assert_eq!(a, b);
            assert_eq!(a, Some(why));
        };
        // Count precedes invalid selection, which in turn precedes lesson errors.
        let broken = anchor::Approval {
            slots: &[],
            ..goal.selection
        };
        reject(&entries[..1], broken, E::Count);
        let swapped = [entries[1], entries[0]];
        reject(&swapped, broken, E::Anchor(anchor::Error::Slots));
        reject(
            &swapped,
            goal.selection,
            E::Lessons(0, equal::Error::Approval),
        );
        let mut partial = entries;
        partial[1].proof.closed = false;
        reject(&partial, goal.selection, E::Lessons(1, equal::Error::Open));
    });
}
