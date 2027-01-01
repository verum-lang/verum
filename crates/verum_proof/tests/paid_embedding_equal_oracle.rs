//! Independent finite oracle. Two optional fixed contacts, zero to two
//! physical pivot occurrences, all partial permutations of [1, 2, 3].
//! No relation, alignment or replay routine constructs the expected answer.
use verum_proof::{
    paid_embedding::Image,
    paid_embedding_equal::{self as equal, Error, Evidence, Pivot},
    paid_provenance::renaming::{
        self as seed,
        Atom::{Literal as L, Variable as V},
        Failure, Lesson, Pair, Program, Record,
    },
    paid_suffix::Span,
};

const CHOICES: [&[usize]; 16] = [
    &[],
    &[1],
    &[2],
    &[3],
    &[1, 2],
    &[2, 1],
    &[1, 3],
    &[3, 1],
    &[2, 3],
    &[3, 2],
    &[1, 2, 3],
    &[1, 3, 2],
    &[2, 1, 3],
    &[2, 3, 1],
    &[3, 1, 2],
    &[3, 2, 1],
];

fn span(start: usize, size: usize) -> Span {
    Span {
        start,
        end: start + size,
    }
}

fn doc(i: usize, fixed: usize, hits: usize) -> Box<str> {
    let name = ["A", "B"][i];
    let word = ["box", "lid"][i];
    let tags = if fixed & 1 != 0 { " tags" } else { "" };
    let old = if fixed & 2 != 0 { " old" } else { "" };
    let extra = [["", " box", " box BOX"], ["", " lid", " lid LID"]][i][hits];
    format!("{name}{tags}{old}{extra}. Who tags old {word}? {name}.").into_boxed_str()
}

fn mask(bits: usize) -> Box<[usize]> {
    (1usize..=3)
        .filter(|&i| bits & (1usize << (i - 1)) != 0)
        .collect()
}

// The two variable words are always at absolute ordinal 3. Determine
// admissibility directly from the physical presence bits of the two rows.
// Non-comparable sets cannot justify reducing to their intersection.
fn selected(fixed: [usize; 2], hits: [usize; 2], slots: &[usize]) -> bool {
    let overlap = fixed[0] & fixed[1];
    if hits.contains(&0) || fixed[0] == fixed[1] || !fixed.contains(&overlap) {
        return false;
    }
    // These are all smaller masks with the required changed word.
    const MINOR: [&[usize]; 4] = [&[3], &[1, 3], &[2, 3], &[1, 2, 3]];
    slots == MINOR[overlap]
}

#[derive(Default, Debug, PartialEq, Eq)]
struct Counts {
    rejected: usize,
    unique: usize,
    ambiguous: usize,
    alternative: usize,
    omitted: usize,
    reordered: usize,
    shifted: usize,
}

fn scene(fixed: [usize; 2], hits: [usize; 2], counts: &mut Counts) {
    let texts = [0, 1].map(|k| doc(k, fixed[k], hits[k]));
    let masks = [0, 1].map(|k| mask(fixed[k] | if hits[k] == 0 { 0 } else { 4 }));
    let lessons = [0, 1].map(|k| Lesson {
        owner: ["first", "second"][k],
        text: &texts[k],
        mask: &masks[k],
    });
    let starts = texts.each_ref().map(|t| t.find('.').unwrap() + 2);
    let words = [(0, 3), (4, 4), (9, 3), (13, 3)].map(|(offset, n)| Image {
        left: span(starts[0] + offset, n),
        right: span(starts[1] + offset, n),
    });
    // At most a row marker, four contacts and two copies on either side.
    let mut records = [Record::Row {
        window: 0,
        row: 0,
        event: span(0, 0),
    }; 14];
    let mut n = 0;
    let mut anchors = [[span(0, 0); 2]; 2];
    let mut first = [0; 2];
    for k in 0..2 {
        records[n] = Record::Row {
            window: k,
            row: 0,
            event: span(0, starts[k] - 2),
        };
        n += 1;
        let mut offset = 2;
        for (bit, slot, delta, width) in [(1, 1, 4, 4), (2, 2, 9, 3)] {
            if fixed[k] & bit != 0 {
                records[n] = Record::Contact {
                    slot,
                    query: span(starts[k] + delta, width),
                    anchor: span(offset, width),
                };
                offset += width + 1;
                n += 1;
            }
        }
        first[k] = n;
        let query = span(starts[k] + 13, 3);
        for (j, site) in anchors[k][..hits[k]].iter_mut().enumerate() {
            *site = span(offset + 4 * j, 3);
            records[n] = Record::Contact {
                slot: 3,
                query,
                anchor: *site,
            };
            n += 1;
        }
        for &site in &anchors[k][..hits[k]] {
            // edge=0 always selects the first word, even if both anchors exist.
            records[n] = Record::Copy {
                program: "edge",
                slot: 3,
                query,
                anchor: site,
                source: span(0, 1),
                value: ["a", "b"][k],
            };
            n += 1;
        }
    }
    let ledger = &records[..n];
    for slots in CHOICES {
        let rank = slots.iter().position(|&x| x == 3).unwrap_or(0);
        let rule = format!(r#"{{"pivot":{rank},"edge":0,"width":1,"offset":0,"via":null}}"#);
        let programs = [Program {
            id: "edge",
            rule_json: &rule,
        }];
        let pair = Pair {
            lessons,
            slots,
            programs: &programs,
            pattern: &[L("who"), L("tags"), L("old"), V(3)],
        };
        let inner = pair.pin().unwrap();
        let pin = equal::pin(inner);
        let check = |rows: &[Record<'static>], images: &[Image], pivot: Pivot| {
            let proof = Evidence {
                closed: true,
                lessons: seed::Evidence {
                    pin: inner,
                    closed: true,
                    records: rows,
                },
                words: images,
                pivots: std::slice::from_ref(&pivot),
            };
            equal::verify(pin, pair, proof).err()
        };
        let claim = Pivot {
            rank,
            position: 3,
            mask_ranks: fixed.map(|x| x.count_ones() as usize),
            anchors: [anchors[0][0], anchors[1][0]],
            sources: [span(0, 1); 2],
        };
        let observed = check(ledger, &words, claim);
        if !selected(fixed, hits, slots) {
            assert!(
                matches!(
                    &observed,
                    Some(Error::Lessons(
                        Failure::NoReduction | Failure::Mask(_) | Failure::Pattern(_)
                    ))
                ),
                "{fixed:?} {hits:?} {slots:?}: {observed:?}"
            );
            counts.rejected += 1;
            continue;
        }

        // Every missing physical contact must be reported before any
        // ambiguity. In these scenes a copy always follows the last contact.
        for (i, record) in ledger.iter().enumerate() {
            if matches!(record, Record::Contact { .. }) {
                let mut cut = records;
                cut.copy_within(i + 1..n, i);
                assert_eq!(
                    check(&cut[..n - 1], &words, claim),
                    Some(Error::Lessons(Failure::Mismatch(i)))
                );
                counts.omitted += 1;
            }
        }
        for side in 0..2 {
            if hits[side] == 2 {
                let mut swapped = records;
                swapped.swap(first[side], first[side] + 1);
                assert_eq!(
                    check(&swapped[..n], &words, claim),
                    Some(Error::Lessons(Failure::Mismatch(first[side])))
                );
                counts.reordered += 1;
            }
        }
        if let Some(side) = hits.iter().position(|&n| n > 1) {
            let expected = Some(Error::Ambiguous { side, program: 0 });
            assert_eq!(observed, expected);
            let mut other = claim;
            other.anchors[side] = anchors[side][1];
            assert_eq!(check(ledger, &words, other), expected);
            counts.ambiguous += 1;
            counts.alternative += 1;
        } else {
            assert_eq!(observed, None, "{fixed:?} {hits:?} {slots:?}");
            counts.unique += 1;
            for side in 0..2 {
                for position in 0..words.len() {
                    let mut changed = words;
                    let word = &mut changed[position];
                    let x = if side == 0 {
                        &mut word.left
                    } else {
                        &mut word.right
                    };
                    x.start += 1;
                    x.end += 1;
                    assert_eq!(
                        check(ledger, &changed, claim),
                        Some(Error::Word { side, position })
                    );
                    counts.shifted += 1;
                }
                let mut other = claim;
                other.mask_ranks[side] += 1;
                assert_eq!(
                    check(ledger, &words, other),
                    Some(Error::MaskRank { side, program: 0 })
                );
                counts.shifted += 1;
            }
            for other in [
                Pivot {
                    rank: rank + 1,
                    ..claim
                },
                Pivot {
                    position: 2,
                    ..claim
                },
            ] {
                assert_eq!(check(ledger, &words, other), Some(Error::Pivot(0)));
                counts.shifted += 1;
            }
        }
    }
}

#[test]
fn all_three_contact_subsets_and_partial_permutations() {
    let mut counts = Counts::default();
    for a in 0..12 {
        for b in 0..12 {
            scene([a % 4, b % 4], [a / 4, b / 4], &mut counts);
        }
    }
    // 12*12*16 = 2304 base requests. There are ten ordered strict
    // inclusions of the two optional bits, four hit multiplicities per
    // inclusion, and one exact slot sequence per valid reduction.
    // 2304 + 30 + 200 + 40 + 120 = 2694 bounded verify calls.
    assert_eq!(
        counts,
        Counts {
            rejected: 2264,
            unique: 10,
            ambiguous: 30,
            alternative: 30,
            omitted: 200,
            reordered: 40,
            shifted: 120,
        }
    );
}
