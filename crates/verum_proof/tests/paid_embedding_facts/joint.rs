use super::{ALL, fixture, hit, proof, s};
use verum_proof::{
    paid_embedding_facts as facts,
    paid_embedding_joint::{
        self as joint,
        Coverage::{Covered, Split},
        Error, Row,
    },
};

const LEFT: Row<'static> = Row {
    side: 0,
    row: 0,
    event: s(0, 10),
    indices: &[0, 1],
};
const RIGHT: Row<'static> = Row {
    side: 1,
    row: 0,
    event: s(0, 18),
    indices: &[2, 3, 6, 7],
};

fn replay(
    prior: facts::Approval<'_>,
    records: &[facts::Contact],
    rows: &[Row<'_>],
) -> Result<joint::Checked, Error> {
    let (_, a, x, item) = fixture();
    let facts = proof(prior, records);
    let pin = joint::pin(facts.pin);
    joint::verify(
        pin,
        prior,
        a,
        x,
        item,
        joint::Evidence {
            pin,
            closed: true,
            facts,
            rows,
        },
    )
}

#[test]
fn a_prepared_matrix_preserves_the_first_refusal_on_every_input_boundary() {
    use super::{Submission, Witness, anchor, ext, path};
    use verum_proof::{
        paid_embedding_relation as rel, paid_embedding_scope as scope,
        paid_embedding_slots::Failure as SlotError,
    };

    let (prior, a, x, original) = fixture();
    let axes = [original.plan.left, original.plan.right];
    let matrix = rel::prepare(axes, original.scopes).unwrap();
    let item = Submission { plan: matrix.plan(), ..original };
    let facts = proof(prior, &ALL);
    let pin = joint::pin(facts.pin);
    let proof = joint::Evidence { pin, closed: true, facts, rows: &[LEFT, RIGHT] };
    let check = |item: Submission<'_>| {
        let slow = joint::verify(pin, prior, a, x, item, proof);
        let fast = joint::verify_with(pin, prior, a, x, item, proof, Some(&matrix));
        assert_eq!(fast, slow);
        fast
    };
    let extension = |err| Error::Facts(facts::Error::Anchor(anchor::Error::Extension(err)));
    let relation = |err| extension(ext::Error::Relation(err));
    let expected = check(item).unwrap();
    assert_eq!(expected.coverage, [Covered(1); 2]);
    assert_eq!(check(original).unwrap(), expected); // equal cells in a separate allocation

    // Prefixes share the first element with the admitted slice. Length is
    // part of borrow identity, even when the header and all pins are intact.
    let mut bad = item;
    bad.scopes[1].counts = &item.scopes[1].counts[..3];
    assert_eq!(check(bad), Err(relation(rel::Error::Scope(scope::Error::Inventory(1)))));
    let mut bad = item;
    bad.scopes[1].mask = &item.scopes[1].mask[..3];
    assert_eq!(
        check(bad),
        Err(relation(rel::Error::Scope(scope::Error::Multiplicity { side: 1, group: 3 })))
    );
    let mut bad = item;
    bad.plan.relation = &item.plan.relation[..14];
    assert_eq!(check(bad), Err(relation(rel::Error::Plan(path::Failure::Incomplete))));

    let mut bad = item;
    bad.scopes[0].mask = &[2];
    bad.scope_bytes = b"foreign";
    assert_eq!(
        check(bad),
        Err(relation(rel::Error::Scope(scope::Error::Multiplicity { side: 0, group: 1 })))
    );
    let mut bad = item;
    bad.plan.right.text = "Who tags red red hat?";
    assert_eq!(check(bad), Err(relation(rel::Error::Scope(scope::Error::Inventory(1)))));
    let mut bad = item;
    bad.plan.left.owner = "foreign";
    assert_eq!(check(bad), Err(relation(rel::Error::Plan(path::Failure::Approval))));
    let mut bad = item;
    bad.scopes[1].closed = false;
    bad.evidence.latest = Witness::Missing;
    assert_eq!(check(bad), Err(relation(rel::Error::Plan(path::Failure::Incomplete))));
    bad.plan.closed = false;
    assert_eq!(check(bad), Err(relation(rel::Error::Plan(path::Failure::Incomplete))));
    let mut bad = item;
    bad.evidence.latest = Witness::Missing;
    assert_eq!(
        check(bad),
        Err(extension(ext::Error::Replay(SlotError::Replay(0, path::Failure::Incomplete))))
    );
    bad.plan_bytes = b"foreign";
    assert_eq!(check(bad), Err(extension(ext::Error::Replay(SlotError::PlanPin(0)))));
}

#[test]
fn matrix_reuse_cannot_promote_reapproved_masks_or_an_unvisited_cell() {
    use super::{A, F, Submission, anchor, ext};
    use verum_proof::paid_embedding_relation as rel;

    let (prior, a, x, original) = fixture();
    let matrix = rel::prepare([original.plan.left, original.plan.right], original.scopes).unwrap();
    let item = Submission { plan: matrix.plan(), ..original };
    let reject = |item: Submission<'_>, x: ext::Approval<'_>, why| {
        let a = anchor::Approval { extension_pin: x.pin().unwrap(), ..a };
        let prior = facts::Approval { anchor_pin: a.pin().unwrap(), ..prior };
        let facts = proof(prior, &ALL);
        let pin = joint::pin(facts.pin);
        let proof = joint::Evidence { pin, closed: true, facts, rows: &[LEFT, RIGHT] };
        let expected = Err(Error::Facts(facts::Error::Anchor(anchor::Error::Extension(
            ext::Error::Relation(why),
        ))));
        assert_eq!(joint::verify(pin, prior, a, x, item, proof), expected);
        assert_eq!(joint::verify_with(pin, prior, a, x, item, proof, Some(&matrix)), expected);
    };

    // Selecting Who on both sides leaves the entire matrix and ROOT unchanged.
    // The submitted scopes, however, still omit Who. Check the slot before files.
    let mut other = x;
    other.slot.masks = [&[0, 1, 2], &[0, 1, 2, 3, 4]];
    other.projected = &[0, 1, 4];
    reject(item, other, rel::Error::Mask(0));

    // Neither greedy walk probes tags -> lid. Rebind the whole approval chain.
    let mut cells = Box::<[_]>::from(item.plan.relation);
    assert_eq!(cells[9], F);
    cells[9] = A;
    let mut changed = item;
    changed.plan.relation = &cells;
    let mut other = x;
    other.slot.root = changed.plan.pin().unwrap();
    changed.evidence.pin = other.slot.root;
    reject(changed, other, rel::Error::Pair { left: 1, right: 4, expected: F });
}

#[test]
fn right_indices_include_the_uncovered_left_tail() {
    let (mut prior, _, _, _) = fixture();
    prior.sources[0].facts = "A tags box. Box!";
    // The second left row adds a contact but no row proof. Right-side
    // facts are unchanged and all their global addresses move by one.
    let mut records = [ALL[0]; 10];
    records[..2].copy_from_slice(&ALL[..2]);
    records[2] = hit(0, 2, s(9, 12), 1, s(12, 15));
    records[3..].copy_from_slice(&ALL[2..]);
    let right = Row { indices: &[3, 4, 7, 8], ..RIGHT };
    let got = replay(prior, &records, &[LEFT, right]).unwrap();
    assert_eq!(got.facts.contacts, [3, 7]);
    assert_eq!(got.coverage, [Covered(1); 2]);

    let local = Row { indices: &[0, 1, 4, 5], ..RIGHT };
    for bad in [local, RIGHT] {
        assert_eq!(
            replay(prior, &records, &[LEFT, bad]),
            Err(Error::Address { index: 1, rank: 0 })
        );
    }
    // Completeness of the entire contact stream precedes row addresses.
    assert_eq!(
        replay(prior, &records[..9], &[LEFT, local]),
        Err(Error::Facts(facts::Error::Missing(9)))
    );
}

#[test]
fn equal_mentions_cannot_be_spent_twice_or_swapped() {
    let (prior, _, _, _) = fixture();
    let check = |right: Row<'_>| replay(prior, &ALL, &[LEFT, right]);
    let got = check(RIGHT).unwrap();
    assert_eq!(got.coverage, [Covered(1), Covered(1)]);
    assert_eq!(got.facts.pivot_mentions, [1, 2]); // the second lid lies in an incomplete row
    for (indices, rank) in [
        (&[2, 3, 5, 7], 2), // second query red, same fact mention
        (&[2, 4, 5, 7], 1), // valid injection but not the canonical address order
        (&[2, 3, 6, 8], 3), // same lid in another row
        (&[2, 3, 6, usize::MAX], 3),
    ] {
        assert_eq!(
            check(Row { indices, ..RIGHT }),
            Err(Error::Address { index: 1, rank })
        );
    }
    assert_eq!(
        check(Row {
            event: s(0, 19),
            ..RIGHT
        }),
        Err(Error::Event(1))
    );
    assert_eq!(
        check(Row {
            indices: &[2, 3, 7],
            ..RIGHT
        }),
        Err(Error::Length(1))
    );
    let mut changed = ALL;
    changed[3].mention = ALL[4].mention;
    assert_eq!(
        replay(prior, &changed, &[LEFT, RIGHT]),
        Err(Error::Facts(facts::Error::Mismatch(3)))
    );
}

#[test]
fn reindexing_cannot_hide_lost_or_reordered_contacts_on_either_side() {
    use super::{A, F, Image, L, Witness, anchor, count};

    const WORDS: &[super::Count<'static>] = &[count("red", 2, 2), count("lid", 1, 1)];
    const RED: &[Image] = &[
        Image { left: s(0, 3), right: s(0, 3) },
        Image { left: s(4, 7), right: s(4, 7) },
    ];
    const PIVOT: &[anchor::Binding] = &[anchor::Binding {
        positions: [1, 1],
        mask_ranks: [1, 1],
        image: RED[1],
    }];
    let (mut prior, mut selection, mut ext, mut item) = fixture();
    item.plan.left.text = "red red?";
    item.plan.right.text = "red red lid?";
    item.plan.relation = &[A, A, F, A, A, F];
    item.plan_bytes = b"red red?\nred red lid?\n";
    item.scope_bytes = b"0 1\n0 1 2\n";
    ext.slot.ppin = blake3::hash(item.plan_bytes).into();
    ext.slot.spin = blake3::hash(item.scope_bytes).into();
    ext.slot.root = item.plan.pin().unwrap();
    ext.slot.masks = [&[0, 1], &[0, 1, 2]];
    for (side, scope) in item.scopes.iter_mut().enumerate() {
        scope.mask = ext.slot.masks[side];
        scope.counts = &WORDS[..=side];
    }
    ext.embedding = &[0, 1];
    ext.projected = &[0, 1];
    ext.pattern = &[L("red"), L("red")];
    ext.expanded = &[L("red"), L("red"), L("lid")];
    selection.slots = &[1];
    selection.extension_pin = ext.pin().unwrap();
    prior.anchor_pin = selection.pin().unwrap();
    prior.sources[0].facts = "RED red.";
    prior.sources[1].facts = "RED red lid.";
    let pin = joint::pin(prior.pin().unwrap());
    item.evidence.pin = ext.slot.root;
    item.evidence.earliest = Witness::Full(RED);
    item.evidence.latest = Witness::Full(RED);

    // Both sides have identical row, query, and mention offsets for red.
    let mut all = [ALL[0]; 9];
    for (i, c) in all[..8].iter_mut().enumerate() {
        let q = (i / 2) % 2;
        *c = hit(i / 4, q, RED[q].left, 0, RED[i % 2].right);
    }
    all[8] = hit(1, 2, s(8, 11), 0, s(8, 11));
    let check = |records: &[facts::Contact], picks: [usize; 5]| {
        // Reindex by the complete tuple, preserving each selected physical contact.
        let indices = picks.map(|old| records.iter().position(|c| *c == all[old]).unwrap());
        let rows = [
            Row { event: s(0, 7), indices: &indices[..2], ..LEFT },
            Row { event: s(0, 11), indices: &indices[2..], ..RIGHT },
        ];
        let mut facts = proof(prior, records);
        facts.anchor.bindings = PIVOT;
        joint::verify(pin, prior, selection, ext, item, joint::Evidence {
            pin, closed: true, facts, rows: &rows,
        })
    };
    let picks = [0, 3, 4, 7, 8];
    let got = check(&all, picks).unwrap();
    assert_eq!(got.coverage, [Covered(1); 2]);
    assert_eq!(got.facts.contacts, [4, 5]);
    assert_eq!(got.facts.pivot_mentions, [2; 2]);
    // An alternative physical pivot needs the opposite contact on the
    // displaced rank. Interchanging raw contact indices would change query.
    let canonical = [
        Row {
            event: s(0, 7),
            indices: &picks[..2],
            ..LEFT
        },
        Row {
            event: s(0, 11),
            indices: &picks[2..],
            ..RIGHT
        },
    ];
    let mut facts = proof(prior, &all);
    facts.anchor.bindings = PIVOT;
    let placements = joint::verify_pivots(
        pin,
        prior,
        selection,
        ext,
        item,
        joint::Evidence {
            pin,
            closed: true,
            facts,
            rows: &canonical,
        },
    )
    .unwrap();
    assert_eq!(placements.sites.len(), 4);
    for (site, (id, want)) in placements.sites.iter().zip([
        (2, &[1, 2][..]),
        (3, &[0, 3][..]),
        (6, &[5, 6, 8][..]),
        (7, &[4, 7, 8][..]),
    ]) {
        assert_eq!(site.index, id);
        assert_eq!(site.contact, all[id]);
        assert!(
            site.placement
                .as_ref()
                .unwrap()
                .indices()
                .eq(want.iter().copied())
        );
    }

    for i in 0..8 {
        for j in i + 1..8 {
            let mut changed = all;
            changed.swap(i, j);
            assert_eq!(check(&changed, picks), Err(Error::Facts(facts::Error::Mismatch(i))));
        }
    }
    for i in [1, 2, 5, 6] {
        let mut changed = all;
        changed.copy_within(i + 1.., i);
        assert_eq!(check(&changed[..8], picks), Err(Error::Facts(facts::Error::Mismatch(i))));
    }
    // An identical address on the other side cannot witness this row.
    for i in 0..4 {
        let mut wrong = picks;
        wrong[i] ^= 4;
        assert_eq!(check(&all, wrong), Err(Error::Address { index: i / 2, rank: i % 2 }));
    }
}

#[test]
fn equal_full_rows_have_separate_obligations() {
    let (mut prior, _, _, _) = fixture();
    prior.sources[1].facts = "B tags RED red lid. B tags RED red lid!";
    let next = |i: usize| {
        let mut c = ALL[i];
        c.row = 1;
        c.mention.start += 20;
        c.mention.end += 20;
        c
    };
    let records = [
        ALL[0],
        ALL[1],
        ALL[2],
        next(2),
        ALL[3],
        ALL[4],
        next(3),
        next(4),
        ALL[5],
        ALL[6],
        next(5),
        next(6),
        ALL[7],
        next(7),
    ];
    let first = Row {
        indices: &[2, 4, 9, 12],
        ..RIGHT
    };
    let last = Row {
        side: 1,
        row: 1,
        event: s(20, 38),
        indices: &[3, 6, 11, 13],
    };
    let check = |rows: &[Row<'_>]| replay(prior, &records, rows);
    assert_eq!(
        check(&[LEFT, first, last]).unwrap().coverage,
        [Covered(1), Covered(2)]
    );
    assert_eq!(
        check(&[LEFT, last]),
        Err(Error::Missing { side: 1, row: 0 })
    );
    assert_eq!(
        check(&[LEFT, first]),
        Err(Error::Missing { side: 1, row: 1 })
    );
    assert_eq!(check(&[LEFT, first, first]), Err(Error::Order(2)));
    assert_eq!(check(&[LEFT, last, first]), Err(Error::Order(2)));
    assert_eq!(
        check(&[
            LEFT,
            first,
            Row {
                indices: first.indices,
                ..last
            }
        ]),
        Err(Error::Address { index: 2, rank: 0 })
    );
}

#[test]
fn split_is_a_checked_negative_and_never_an_incomplete_input() {
    let (mut prior, _, _, _) = fixture();
    prior.sources[0].facts = "C lifts box. K tags crate.";
    prior.sources[1].facts = "C tags RED lid. D lifts red.";
    let records = [
        hit(0, 1, s(4, 8), 1, s(15, 19)),
        hit(0, 2, s(9, 12), 0, s(8, 11)),
        ALL[2],
        ALL[3],
        hit(1, 2, s(9, 12), 1, s(24, 27)),
        ALL[5],
        hit(1, 3, s(13, 16), 1, s(24, 27)),
        hit(1, 4, s(17, 20), 0, s(11, 14)),
    ];
    assert_eq!(
        replay(prior, &records, &[]).unwrap().coverage,
        [Split, Split]
    );
    assert_eq!(replay(prior, &records, &[LEFT]), Err(Error::Extra(0)));
    assert_eq!(
        replay(prior, &records[..7], &[]),
        Err(Error::Facts(facts::Error::Missing(7)))
    );
    // Combining two red occurrences from distinct rows is prohibited.
    prior.sources[0].facts = "A tags box.";
    let mut mixed = records;
    mixed[..2].copy_from_slice(&ALL[..2]);
    assert_eq!(
        replay(prior, &mixed, &[LEFT]).unwrap().coverage,
        [Covered(1), Split]
    );
    assert_eq!(replay(prior, &mixed, &[LEFT, RIGHT]), Err(Error::Extra(1)));
    assert_eq!(
        replay(prior, &mixed, &[]),
        Err(Error::Missing { side: 0, row: 0 })
    );
}

#[test]
fn pin_closure_and_both_size_bounds_precede_the_claim() {
    let (prior, a, x, item) = fixture();
    let facts = proof(prior, &ALL);
    let pin = joint::pin(facts.pin);
    let e = joint::Evidence {
        pin,
        closed: true,
        facts,
        rows: &[LEFT, RIGHT],
    };
    let check = |packet: joint::Evidence<'_>| joint::verify(pin, prior, a, x, item, packet);
    assert_eq!(
        check(joint::Evidence {
            pin: facts.pin,
            ..e
        }),
        Err(Error::Approval)
    );
    assert_eq!(
        check(joint::Evidence { closed: false, ..e }),
        Err(Error::Open)
    );
    assert_eq!(
        check(joint::Evidence {
            rows: &[LEFT; 257],
            ..e
        }),
        Err(Error::Limit)
    );
    assert_eq!(
        check(joint::Evidence {
            rows: &[Row {
                indices: &[0; 129],
                ..LEFT
            }],
            ..e
        }),
        Err(Error::Limit)
    );
    let many = Row {
        indices: &[0; 128],
        ..LEFT
    };
    let rows = [many, Row { row: 1, ..many }, RIGHT];
    assert_eq!(
        check(joint::Evidence { rows: &rows, ..e }),
        Err(Error::Limit)
    );
}

// One question word leaves at most 127 distinct sites on the short side.
// Two words leave 126 on the long side. The global contact with index 128
// is valid even though 128 is the sentinel for a side-local chain.
#[test]
fn full_scene_width_keeps_the_last_row_and_global_contact_128() {
    use super::{A, F, Image, L, Witness, anchor, count};

    const IMAGE: Image = Image { left: s(0, 1), right: s(0, 1) };
    const COUNTS: &[super::Count<'static>] = &[count("A", 1, 1), count("B", 1, 1)];
    let (mut prior, mut selection, mut ext, mut item) = fixture();
    item.plan.left.text = "A?";
    item.plan.right.text = "A B?";
    item.plan.relation = &[A, F];
    item.plan_bytes = b"A?\nA B?\n";
    item.scope_bytes = b"0\n0 1\n";
    ext.slot.ppin = blake3::hash(item.plan_bytes).into();
    ext.slot.spin = blake3::hash(item.scope_bytes).into();
    ext.slot.root = item.plan.pin().unwrap();
    ext.slot.masks = [&[0], &[0, 1]];
    for (i, scope) in item.scopes.iter_mut().enumerate() {
        scope.mask = ext.slot.masks[i];
        scope.counts = &COUNTS[..=i];
    }
    ext.embedding = &[0];
    ext.projected = &[0];
    ext.pattern = &[L("A")];
    ext.expanded = &[L("A"), L("B")];
    selection.extension_pin = ext.pin().unwrap();
    selection.slots = &[0];
    prior.anchor_pin = selection.pin().unwrap();
    let short = "a.".repeat(127);
    let long = "a b.".repeat(63);
    prior.sources[0].facts = &short;
    prior.sources[1].facts = &long;
    let pin = joint::pin(prior.pin().unwrap());

    item.evidence.pin = ext.slot.root;
    item.evidence.earliest = Witness::Full(&[IMAGE]);
    item.evidence.latest = Witness::Full(&[IMAGE]);
    let records = (0..127)
        .map(|i| hit(0, 0, s(0, 1), i, s(2 * i, 2 * i + 1)))
        .chain((0..2).flat_map(|p| (0..63).map(move |i| {
            let start = 4 * i + 2 * p;
            hit(1, p, s(2 * p, 2 * p + 1), i, s(start, start + 1))
        })))
        .collect::<Box<[_]>>();
    let mut facts = proof(prior, &records);
    facts.anchor.bindings = &[anchor::Binding {
        positions: [0, 0],
        mask_ranks: [0, 0],
        image: IMAGE,
    }];
    let check = |rows: &[Row<'_>]| {
        joint::verify(pin, prior, selection, ext, item, joint::Evidence {
            pin, closed: true, facts, rows,
        })
    };
    let left = (0..127).map(|i| [i]).collect::<Box<[_]>>();
    let right = (0..63).map(|i| [127 + i, 190 + i]).collect::<Box<[_]>>();
    let mut rows = left.iter().enumerate().map(|(row, indices)| Row {
        side: 0, row, event: s(2 * row, 2 * row + 1), indices,
    }).chain(right.iter().enumerate().map(|(row, indices)| Row {
        side: 1, row, event: s(4 * row, 4 * row + 3), indices,
    })).collect::<Box<[_]>>();
    let checked = check(&rows).unwrap();
    assert_eq!(checked.coverage, [Covered(127), Covered(63)]);
    assert_eq!(checked.facts.contacts, [127, 126]);
    rows[189].indices = &[189, 251]; // previous row's B instead of contact 252
    assert_eq!(check(&rows), Err(Error::Address { index: 189, rank: 1 }));
    rows[126].indices = &[125];
    assert_eq!(check(&rows), Err(Error::Address { index: 126, rank: 0 }));
}

#[test]
fn all_physical_pivots_survive_a_word_insertion_and_a_row_split() {
    use super::{A, F, Image, L, Witness, anchor, count};

    const IMAGES: &[Image] = &[
        Image {
            left: s(0, 3),
            right: s(0, 3),
        },
        Image {
            left: s(4, 7),
            right: s(10, 13),
        },
    ];
    const BINDING: &[anchor::Binding] = &[anchor::Binding {
        positions: [1, 2],
        mask_ranks: [0, 1],
        image: IMAGES[1],
    }];
    const SHORT: &[super::Count<'static>] = &[count("Who", 1, 0), count("Sol", 1, 1)];
    const LONG: &[super::Count<'static>] =
        &[count("Who", 1, 0), count("ships", 1, 1), count("Sol", 1, 1)];
    let (mut prior, mut a, mut x, mut item) = fixture();
    item.plan.left.text = "Who Sol?";
    item.plan.right.text = "Who ships Sol?";
    item.plan.relation = &[A, F, F, F, F, A];
    item.plan_bytes = b"Who Sol?\nWho ships Sol?\n";
    item.scope_bytes = b"1\n1 2\n";
    x.slot.ppin = blake3::hash(item.plan_bytes).into();
    x.slot.spin = blake3::hash(item.scope_bytes).into();
    x.slot.root = item.plan.pin().unwrap();
    x.slot.masks = [&[1], &[1, 2]];
    for (side, scope) in item.scopes.iter_mut().enumerate() {
        scope.mask = x.slot.masks[side];
        scope.counts = [SHORT, LONG][side];
    }
    x.embedding = &[0, 2];
    x.projected = &[2];
    x.pattern = &[L("Who"), L("Sol")];
    x.expanded = &[L("Who"), L("ships"), L("Sol")];
    item.evidence.pin = x.slot.root;
    item.evidence.earliest = Witness::Full(IMAGES);
    item.evidence.latest = Witness::Full(IMAGES);
    a.slots = &[1];
    a.extension_pin = x.pin().unwrap();
    prior.anchor_pin = a.pin().unwrap();
    prior.sources[0].facts = "Mira Sol.";
    prior.sources[1].facts = "Kira Sol ships. Sol!";
    let mut together = prior;
    // A single byte joins the rows without changing either Sol address.
    together.sources[1].facts = "Kira Sol ships  Sol!";
    let split_pin = joint::pin(prior.pin().unwrap());
    let joined_pin = joint::pin(together.pin().unwrap());
    assert_ne!(split_pin, joined_pin);
    let mut contacts = [
        hit(0, 1, s(4, 7), 0, s(5, 8)),
        hit(1, 1, s(4, 9), 0, s(9, 14)),
        hit(1, 2, s(10, 13), 0, s(5, 8)),
        hit(1, 2, s(10, 13), 1, s(16, 19)),
    ];
    let mut rows = [
        Row {
            event: s(0, 8),
            indices: &[0],
            ..LEFT
        },
        Row {
            event: s(0, 14),
            indices: &[1, 2],
            ..RIGHT
        },
    ];
    let facts = facts::Evidence {
        anchor: anchor::Evidence {
            pin: prior.anchor_pin,
            bindings: BINDING,
        },
        ..proof(prior, &contacts)
    };
    let evidence = joint::Evidence {
        pin: split_pin,
        closed: true,
        facts,
        rows: &rows,
    };
    assert_eq!(
        joint::verify_pivots(
            split_pin,
            prior,
            a,
            x,
            item,
            joint::Evidence {
                closed: false,
                ..evidence
            }
        ),
        Err(Error::Open)
    );
    let result = joint::verify_pivots(split_pin, prior, a, x, item, evidence).unwrap();
    assert_eq!(result.checked.facts.anchor.pivot, BINDING[0]);
    assert_eq!(result.sites.len(), 3);
    for (site, id) in result.sites.iter().zip([0, 2, 3]) {
        assert_eq!(site.index, id);
        assert_eq!(site.contact, contacts[id]);
    }
    assert!(
        result.sites[0]
            .placement
            .as_ref()
            .unwrap()
            .indices()
            .eq([0])
    );
    let first = result.sites[1].placement.as_ref().unwrap();
    assert_eq!(first.event(), s(0, 14));
    assert!(first.indices().eq([1, 2]));
    assert!(result.sites[2].placement.is_none());
    assert_eq!(
        joint::verify_pivots(split_pin, together, a, x, item, evidence),
        Err(Error::Facts(facts::Error::Approval))
    );
    let moved = [
        rows[0],
        Row {
            indices: &[1, 3],
            ..rows[1]
        },
    ];
    assert_eq!(
        joint::verify_pivots(
            split_pin,
            prior,
            a,
            x,
            item,
            joint::Evidence {
                rows: &moved,
                ..evidence
            }
        ),
        Err(Error::Address { index: 1, rank: 1 })
    );
    assert_eq!(
        joint::verify_pivots(
            split_pin,
            prior,
            a,
            x,
            item,
            joint::Evidence {
                facts: facts::Evidence {
                    contacts: &contacts[..3],
                    ..facts
                },
                ..evidence
            }
        ),
        Err(Error::Facts(facts::Error::Missing(3)))
    );

    contacts[3].row = 0;
    rows[1].event = s(0, 19);
    let facts = facts::Evidence {
        anchor: anchor::Evidence {
            pin: together.anchor_pin,
            bindings: BINDING,
        },
        ..proof(together, &contacts)
    };
    let evidence = joint::Evidence {
        pin: joined_pin,
        closed: true,
        facts,
        rows: &rows,
    };
    let result = joint::verify_pivots(joined_pin, together, a, x, item, evidence).unwrap();
    assert_eq!(result.sites.len(), 3);
    let second = result.sites[2].placement.as_ref().unwrap();
    assert_eq!(second.event(), s(0, 19));
    assert!(second.indices().eq([1, 3]));
}
