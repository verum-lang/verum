use super::*;
use verum_proof::{
    paid_embedding_joint as rows, paid_embedding_stable as stable,
    paid_embedding_stable_joint::{self as combined, Error as Failure},
};

const WIDE: &[anchor::Binding] = &[
    anchor::Binding {
        positions: [1, 1],
        mask_ranks: [0, 0],
        image: PATH[1],
    },
    BINDINGS[0],
];

fn goal(g: Goal<'_>) -> combined::Goal<'_> {
    let selection = anchor::Approval {
        slots: &[1, 2],
        pivot: 1,
        ..g.selection
    };
    let facts = facts::Approval {
        anchor_pin: selection.pin().unwrap(),
        ..g.prior
    };
    combined::Goal {
        selection,
        facts,
        extension: g.extension,
    }
}

fn registry(pins: &[[u8; 32]]) -> stable::Registry<'_> {
    stable::Registry {
        closed: true,
        lesson_pins: pins,
        pair: 0,
        program: 0,
    }
}

fn approve(r: [u8; 32], g: combined::Goal<'_>) -> [u8; 32] {
    let gp = stable::pin(r, g.selection.pin().unwrap());
    let jp = rows::pin(g.facts.pin().unwrap());
    let mut bytes = [0u8; 64];
    bytes[..32].copy_from_slice(&gp);
    bytes[32..].copy_from_slice(&jp);
    blake3::derive_key(combined::PROFILE, &bytes)
}

fn proof_for<'a>(
    pin: [u8; 32],
    g: combined::Goal<'_>,
    mut proof: rows::Evidence<'a>,
) -> combined::Evidence<'a> {
    proof.facts.anchor = anchor::Evidence {
        pin: g.facts.anchor_pin,
        bindings: WIDE,
    };
    proof.facts.pin = g.facts.pin().unwrap();
    proof.pin = rows::pin(proof.facts.pin);
    combined::Evidence { pin, joint: proof }
}

#[test]
fn both_new_masks_share_the_same_retained_variable_and_physical_anchor() {
    with_stable_lesson(|entries, original, item, e| {
        let wide = &entries[1..];
        let pins = [equal::pin(wide[0].proof.lessons.pin)];
        let roster = registry(&pins);
        let r = roster.pin().unwrap();
        let g = goal(original);
        let pin = approve(r, g);
        let evidence = proof_for(pin, g, e.joint);
        let check = |proof| {
            combined::freeze(r, pin, roster, wide, g)
                .unwrap()
                .verify(item, proof)
        };
        let got = check(evidence).unwrap();
        assert_eq!(got.pin, pin);
        assert_eq!(got.joint.facts.contacts, [2, 6]);
        assert_eq!(got.joint.facts.pivot_mentions, [1, 1]);
        let gp = stable::pin(r, g.facts.anchor_pin);
        let baseline = stable::freeze(r, gp, roster, wide, g.selection, g.extension)
            .unwrap()
            .verify(
                item,
                stable::Evidence {
                    pin: gp,
                    anchor: evidence.joint.facts.anchor,
                },
            )
            .unwrap();
        assert_eq!(got.joint.facts.anchor, baseline.anchor);
        assert_eq!(got.joint.facts.anchor.pivot.positions, [2, 4]);

        let mut stale = evidence;
        stale.pin = gp;
        assert_eq!(check(stale), Err(Failure::Approval));
        let mut moved = evidence;
        let mut bindings = [WIDE[0], WIDE[1]];
        bindings[0].image.right = s(9, 12);
        moved.joint.facts.anchor.bindings = &bindings;
        assert_eq!(
            check(moved),
            Err(Failure::Joint(rows::Error::Facts(facts::Error::Anchor(
                anchor::Error::Span { slot: 0, side: 1 }
            ))))
        );
        let mut missed = evidence;
        missed.joint.rows = &evidence.joint.rows[..1];
        assert_eq!(
            check(missed),
            Err(Failure::Joint(rows::Error::Missing { side: 1, row: 0 }))
        );
        let mut changed = g;
        changed.facts.sources[1].facts = "B tags RED red lid!";
        assert_eq!(
            combined::freeze(r, pin, roster, wide, changed).err(),
            Some(Failure::Approval)
        );
        let mut old = g;
        old.facts.sources[0].owner = wide[0].pair.lessons[1].owner;
        assert_eq!(
            combined::freeze(r, approve(r, old), roster, wide, old).err(),
            Some(Failure::Owner(0))
        );
        let all = entries.map(|e| equal::pin(e.proof.lessons.pin));
        let both = registry(&all);
        let root = both.pin().unwrap();
        assert_eq!(
            combined::freeze(root, approve(root, g), both, &entries, g).err(),
            Some(Failure::Support(stable::Error::Ambiguous {
                first: 0,
                second: 1
            }))
        );
    });
}

#[test]
fn reapproval_cannot_turn_an_absent_contact_into_a_real_mask() {
    with_stable_lesson(|entries, original, item, e| {
        let roster_pins = [equal::pin(entries[1].proof.lessons.pin)];
        let roster = registry(&roster_pins);
        let r = roster.pin().unwrap();
        for side in 0..2 {
            let mut g = goal(original);
            g.facts.sources[side].facts = ["A sees box.", "B sees RED red lid."][side];
            let pin = approve(r, g);
            let token = combined::freeze(r, pin, roster, &entries[1..], g).unwrap();
            let proof = proof_for(pin, g, e.joint);
            assert_eq!(
                token.verify(item, proof),
                Err(Failure::Joint(rows::Error::Facts(facts::Error::Mask {
                    side,
                    position: 1
                })))
            );
        }
    });
}

#[test]
fn require_all_mentions_before_reporting_split_or_equal_spelling_competition() {
    with_stable_lesson(|entries, original, item, e| {
        let pins = [equal::pin(entries[1].proof.lessons.pin)];
        let roster = registry(&pins);
        let r = roster.pin().unwrap();
        let mut g = goal(original);
        g.facts.sources[1].facts = "B tags RED red lid. C lifts lid!";
        let pin = approve(r, g);
        let check = |p| {
            combined::freeze(r, pin, roster, &entries[1..], g)
                .unwrap()
                .verify(item, p)
        };
        let mut evidence = proof_for(pin, g, e.joint);
        assert_eq!(
            check(evidence),
            Err(Failure::Joint(rows::Error::Facts(facts::Error::Missing(8))))
        );
        evidence.joint.facts.contacts = &ALL;
        assert_eq!(
            check(evidence),
            Err(Failure::AmbiguousPivot { mentions: [1, 2] })
        );

        run(0, false, false, true, |_, other, _, ev| {
            let split = goal(other);
            let approved = approve(r, split);
            let proof = proof_for(approved, split, ev.joint);
            let token = combined::freeze(r, approved, roster, &entries[1..], split).unwrap();
            assert_eq!(
                token.verify(item, proof),
                Err(Failure::Split {
                    coverage: [rows::Coverage::Covered(1), rows::Coverage::Split],
                    mentions: [1, 1]
                })
            );
        });
    });
}

#[test]
fn identical_relation_and_words_do_not_authorize_other_masks_or_ranks() {
    with_stable_lesson(|entries, original, mut item, e| {
        let pins = [equal::pin(entries[1].proof.lessons.pin)];
        let roster = registry(&pins);
        let r = roster.pin().unwrap();
        let old = goal(original);
        let mut g = old;
        // Also select Who on BOTH axes. The shared Who still maps only to
        // itself. Neither matrix bytes nor the complete path can tell these
        // two valid scopes apart. Every existing mask rank moves by one.
        const LEFT: [Count<'static>; 3] =
            [count("Who", 1, 1), count("tags", 1, 1), count("box", 1, 1)];
        const RIGHT: [Count<'static>; 4] = [
            count("Who", 1, 1),
            count("tags", 1, 1),
            count("red", 2, 2),
            count("lid", 1, 1),
        ];
        item.scopes[0].counts = &LEFT;
        item.scopes[1].counts = &RIGHT;
        item.scopes[0].mask = &[0, 1, 2];
        item.scopes[1].mask = &[0, 1, 2, 3, 4];
        item.scope_bytes = b"all-positions";
        g.extension.slot.spin = blake3::hash(item.scope_bytes).into();
        g.extension.slot.masks = item.scopes.map(|s| s.mask);
        g.extension.projected = &[0, 1, 4];
        g.selection.extension_pin = g.extension.pin().unwrap();
        g.facts.anchor_pin = g.selection.pin().unwrap();
        let old_g = stable::pin(r, old.facts.anchor_pin);
        assert_ne!(old_g, stable::pin(r, g.facts.anchor_pin));
        let stale = combined::pin(old_g, rows::pin(g.facts.pin().unwrap()));
        assert_eq!(
            combined::freeze(r, stale, roster, &entries[1..], g).err(),
            Some(Failure::Approval)
        );
        g.facts.sources[0].facts = "A tags box Who.";
        g.facts.sources[1].facts = "B tags RED red lid Who.";
        let pin = approve(r, g);
        let token = || combined::freeze(r, pin, roster, &entries[1..], g).unwrap();
        let mut proof = proof_for(pin, g, e.joint);
        let contacts = [
            hit(0, 0, s(0, 3), 0, s(11, 14)),
            ALL[0],
            ALL[1],
            hit(1, 0, s(0, 3), 0, s(19, 22)),
            ALL[2],
            ALL[3],
            ALL[4],
            ALL[5],
            ALL[6],
            ALL[7],
        ];
        let rows = [
            rows::Row {
                event: s(0, 14),
                indices: &[0, 1, 2],
                ..e.joint.rows[0]
            },
            rows::Row {
                event: s(0, 22),
                indices: &[3, 4, 5, 8, 9],
                ..e.joint.rows[1]
            },
        ];
        proof.joint.rows = &rows;
        proof.joint.facts.contacts = &contacts;
        assert_eq!(
            token().verify(item, proof),
            Err(Failure::Joint(rows::Error::Facts(facts::Error::Anchor(
                anchor::Error::Rank { slot: 0, side: 0 }
            ))))
        );
        let bound = [
            anchor::Binding {
                mask_ranks: [1, 1],
                ..WIDE[0]
            },
            anchor::Binding {
                mask_ranks: [2, 4],
                ..WIDE[1]
            },
        ];
        proof.joint.facts.anchor.bindings = &bound;
        let checked = token().verify(item, proof).unwrap();
        assert_eq!(checked.joint.facts.contacts, [3, 7]);
        assert_eq!(checked.joint.facts.anchor.pivot.mask_ranks, [2, 4]);
    });
}

#[test]
fn same_names_cannot_supply_a_contact_from_a_different_row() {
    with_stable_lesson(|entries, original, item, e| {
        let pins = [equal::pin(entries[1].proof.lessons.pin)];
        let roster = registry(&pins);
        let r = roster.pin().unwrap();
        let mut g = goal(original);
        g.facts.sources[1].facts = " \t";
        assert_eq!(
            combined::freeze(r, approve(r, g), roster, &entries[1..], g).err(),
            Some(Failure::Facts(facts::Error::Unsupported))
        );
        g.facts.sources[1].facts = "B tags RED red lid. C tags.";
        let pin = approve(r, g);
        let token = || combined::freeze(r, pin, roster, &entries[1..], g).unwrap();
        let mut proof = proof_for(pin, g, e.joint);
        let contacts = [
            ALL[0],
            ALL[1],
            ALL[2],
            hit(1, 1, s(4, 8), 1, s(22, 26)),
            ALL[3],
            ALL[4],
            ALL[5],
            ALL[6],
            ALL[7],
        ];
        proof.joint.facts.contacts = &contacts;
        let mut rows = [e.joint.rows[0], e.joint.rows[1]];
        rows[1].indices = &[2, 4, 7, 8];
        proof.joint.rows = &rows;
        assert_eq!(
            token().verify(item, proof).unwrap().joint.facts.contacts,
            [2, 7]
        );
        let swapped = [rows[1], rows[0]];
        proof.joint.rows = &swapped;
        assert_eq!(
            token().verify(item, proof),
            Err(Failure::Joint(rows::Error::Order(1)))
        );
        let wrong = [
            rows[0],
            rows::Row {
                indices: &[3, 4, 7, 8],
                ..rows[1]
            },
        ];
        proof.joint.rows = &wrong;
        assert_eq!(
            token().verify(item, proof),
            Err(Failure::Joint(rows::Error::Address { index: 1, rank: 0 }))
        );
    });
}

// Two lengths of one fact stream, all row breaks, one approved question pair.
// Keep the full unique image fixed. Independently enumerate each possible injection in a row.
#[test]
fn all_partitions_of_repeated_contacts_keep_the_first_complete_injection_per_row() {
    use rows::Coverage::{Covered, Split};
    with_stable_lesson(|entries, original, item, e| {
        let lessons = [entries[1]; 2];
        let pins = lessons.map(|l| equal::pin(l.proof.lessons.pin));
        let roster = registry(&pins);
        let r = roster.pin().unwrap();
        let mut outcomes = [0usize; 3];
        let mut two_complete_rows = 0;
        let sites = [
            s(0, 4), s(5, 8), s(9, 12), s(13, 16),
            s(17, 21), s(22, 25), s(26, 29), s(30, 33),
        ];
        for len in [7usize, 8] {
            for cuts in 0..(1usize << (len - 1)) {
                let mut raw = *b"tags red RED lid tags red RED lid!";
                let row_of = |i: usize| (cuts & ((1usize << i) - 1)).count_ones() as usize;
                let mut events = [s(0, 0); 8];
                for (i, site) in sites[..len].iter().enumerate() {
                    let event = &mut events[row_of(i)];
                    if event.end == 0 {
                        event.start = site.start;
                    }
                    event.end = site.end;
                    if i + 1 == len || row_of(i + 1) != row_of(i) {
                        raw[site.end] = b'.';
                    }
                }
                let mut g = goal(original);
                g.facts.sources[1].facts =
                    std::str::from_utf8(&raw[..=sites[len - 1].end]).unwrap();
                let pin = approve(r, g);
                let freeze = || combined::freeze(r, pin, roster, &lessons, g).unwrap();
                let token = freeze();

                // Contact indices are fixed by the two question positions of
                // red, including all occurrences in rows that will be split.
                let mut records = [ALL[0]; 14];
                records[1] = ALL[1];
                let mut n = 2;
                for (query, ids) in [
                    (ALL[2], &[0, 4][..]),
                    (ALL[3], &[1, 2, 5, 6]),
                    (ALL[5], &[1, 2, 5, 6]),
                    (ALL[7], &[3, 7]),
                ] {
                    for &i in ids.iter().filter(|&&i| i < len) {
                        records[n] = hit(1, query.position, query.query, row_of(i), sites[i]);
                        n += 1;
                    }
                }
                let mut best = [None; 8];
                for a in 2..4 {
                    for b in 4..8 {
                        for c in 8..12 {
                            for d in 12..n {
                                let picks = [a, b, c, d];
                                let row = records[a].row;
                                if picks.iter().all(|&i| records[i].row == row)
                                    && records[b].mention != records[c].mention
                                {
                                    best[row].get_or_insert(picks);
                                }
                            }
                        }
                    }
                }
                let mut rows = [e.joint.rows[0]; 3];
                let mut size = 1;
                for (row, picks) in best.iter().enumerate() {
                    if let Some(indices) = picks {
                        rows[size] = rows::Row {
                            side: 1,
                            row,
                            event: events[row],
                            indices,
                        };
                        size += 1;
                    }
                }
                let mut proof = proof_for(pin, g, e.joint);
                proof.joint.facts.contacts = &records[..n];
                proof.joint.rows = &rows[..size];
                let got = token.verify(item, proof);
                if size == 1 {
                    outcomes[0] += 1;
                    assert_eq!(
                        got,
                        Err(Failure::Split {
                            coverage: [Covered(1), Split],
                            mentions: [1, len - 6],
                        })
                    );
                } else if len == 8 {
                    outcomes[1] += 1;
                    assert_eq!(got, Err(Failure::AmbiguousPivot { mentions: [1, 2] }));
                } else {
                    outcomes[2] += 1;
                    let checked = got.unwrap().joint;
                    assert_eq!(checked.coverage, [Covered(1); 2]);
                    assert_eq!(checked.facts.anchor.pivot.positions, [2, 4]);
                }

                if size == 3 {
                    two_complete_rows += 1;
                    assert_eq!(
                        combined::freeze(r, pin, roster, &lessons[..1], g).err(),
                        Some(Failure::Support(stable::Error::Count))
                    );
                    let open = stable::Registry {
                        closed: false,
                        ..roster
                    };
                    assert_eq!(
                        combined::freeze(r, pin, open, &lessons, g).err(),
                        Some(Failure::Support(stable::Error::Open))
                    );
                    let mut bad = rows;
                    bad[2].indices = rows[1].indices;
                    proof.joint.rows = &bad;
                    assert_eq!(
                        freeze().verify(item, proof),
                        Err(Failure::Joint(rows::Error::Address { index: 2, rank: 0 }))
                    );
                    let mut shifted = bad;
                    shifted[2].event.start += 1;
                    proof.joint.rows = &shifted;
                    assert_eq!(
                        freeze().verify(item, proof),
                        Err(Failure::Joint(rows::Error::Event(2)))
                    );
                }
            }
        }
        // A complete row contains at least four consecutive words. There
        // are 44 + 81 partitions with no such run, across the two lengths.
        assert_eq!(outcomes, [125, 47, 20]);
        assert_eq!(two_complete_rows, 1);
    });
}

#[path = "stable_rule.rs"]
mod stable_rule;
