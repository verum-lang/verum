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
