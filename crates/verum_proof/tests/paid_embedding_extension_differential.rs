//! Enumerate every increasing map of each relevant slice. No greedy reference.
use verum_proof::{
    paid_embedding::{self as path, Cell, Evidence, Image, Plan, Sequence, Witness},
    paid_embedding_extension::{Approval, Error, verify},
    paid_embedding_relation::{self as relation, derive},
    paid_embedding_scope::{self as scope, Count, Scope},
    paid_embedding_slots::{Slot, Submission},
    paid_provenance::renaming::Atom::{Literal, Variable},
    paid_suffix::Span,
};

// Sorted column subsets encode every monotone injection of rows [begin,end).
fn maps(cells: &[Cell; 12], begin: usize, end: usize) -> Box<[Box<[usize]>]> {
    (0u32..16)
        .filter(|b| b.count_ones() as usize == end - begin)
        .filter_map(|bits| {
            let columns: Box<[_]> = (0usize..4).filter(|&j| bits & (1 << j) != 0).collect();
            columns
                .iter()
                .enumerate()
                .all(|(i, &j)| cells[4 * (begin + i) + j] == Cell::Allowed)
                .then_some(columns)
        })
        .collect()
}

fn span(i: usize) -> Span {
    Span {
        start: 2 * i,
        end: 2 * i + 1,
    }
}

fn extreme(cells: &[Cell; 12], reverse: bool) -> (Box<[Image]>, Option<Span>) {
    for len in (0..=3).rev() {
        let first = if reverse { 3 - len } else { 0 };
        let candidates = maps(cells, first, first + len);
        if candidates.is_empty() {
            continue;
        }
        let path = if reverse {
            candidates.iter().max()
        } else {
            candidates.iter().min()
        }
        .unwrap();
        let images = path
            .iter()
            .enumerate()
            .map(|(i, &j)| Image {
                left: span(first + i),
                right: span(j),
            })
            .collect();
        let blocked = (len < 3).then(|| span(if reverse { first - 1 } else { len }));
        return (images, blocked);
    }
    unreachable!("the empty slice has an embedding")
}

fn witness(pair: &(Box<[Image]>, Option<Span>)) -> Witness<'_> {
    match pair.1 {
        Some(at) => Witness::Blocked { path: &pair.0, at },
        None => Witness::Full(&pair.0),
    }
}

fn inventory<'a>(words: &[&'a str], mask: &[usize]) -> Box<[Count<'a>]> {
    words
        .iter()
        .enumerate()
        .filter(|(i, w)| !words[..*i].contains(w))
        .map(|(_, &word)| Count {
            word,
            total: words.iter().filter(|&&x| x == word).count(),
            selected: mask.iter().filter(|&&i| words[i] == word).count(),
        })
        .collect()
}

#[test]
fn all_physical_orders_of_a_repeated_variable_in_both_renamings() {
    // A B A -> X Y X Z and X Y X -> A B A Z, including all physical
    // permutations on the longer side. Also hold the middle literal fixed.
    let mut totals = [0; 3];
    for (a, b, x, y) in [("A", "B", "X", "Y"), ("X", "Y", "A", "B")] {
        for fixed in [false, true] {
            let left = [a, b, a];
            let small: &[usize] = if fixed { &[0, 2] } else { &[0, 1, 2] };
            let lc = inventory(&left, small);
            let short = left.join(" ");
            // Singletons at ordered positions j and k. Other two words equal x.
            for j in 0..4 {
                for k in 0..4 {
                    if j == k {
                        continue;
                    }
                    let mut right = [x; 4];
                    right[j] = if fixed { b } else { y };
                    right[k] = "Z";
                    let long = right.join(" ");
                    let large: Box<[usize]> = (0..4).filter(|&i| !fixed || i != j).collect();
                    let rc = inventory(&right, &large);
                    let scopes = [
                        Scope {
                            mask: small,
                            counts: &lc,
                            closed: true,
                        },
                        Scope {
                            mask: &large,
                            counts: &rc,
                            closed: true,
                        },
                    ];
                    let axes = [
                        Sequence {
                            owner: "s",
                            text: &short,
                        },
                        Sequence {
                            owner: "t",
                            text: &long,
                        },
                    ];
                    // Independent class oracle: the repeated variable may only
                    // hit x. The singleton may hit j or, when free, k as well.
                    let cells: [Cell; 12] = std::array::from_fn(|p| {
                        let col = p % 4;
                        let possible = if p / 4 == 1 {
                            col == j || (!fixed && col == k)
                        } else {
                            col != j && col != k
                        };
                        if possible {
                            Cell::Allowed
                        } else {
                            Cell::Forbidden
                        }
                    });
                    let r = derive(axes, scopes).unwrap();
                    assert_eq!(r.cells.as_ref(), cells.as_slice());
                    let plan = Plan {
                        left: axes[0],
                        right: axes[1],
                        closed: true,
                        relation: &cells,
                    };
                    let full = maps(&cells, 0, 3);
                    totals[full.len().min(2)] += 1;
                    let lo = extreme(&cells, false);
                    let hi = extreme(&cells, true);
                    let evidence = Evidence {
                        pin: r.root,
                        earliest: witness(&lo),
                        latest: witness(&hi),
                    };
                    let item = Submission {
                        id: 7,
                        plan_bytes: short.as_bytes(),
                        scope_bytes: long.as_bytes(),
                        plan,
                        scopes,
                        evidence,
                    };
                    let slot = Slot {
                        id: 7,
                        root: r.root,
                        budget: 8,
                        masks: [small, &large],
                        ppin: blake3::hash(item.plan_bytes).into(),
                        spin: blake3::hash(item.scope_bytes).into(),
                    };
                    let e = full.first().map_or(&[0, 1, 2][..], |v| v.as_ref());
                    let mut expanded = right.map(Literal);
                    let pattern = [
                        Variable(0),
                        if fixed { Literal(b) } else { Variable(1) },
                        Variable(0),
                    ];
                    expanded[e[0]] = Variable(e[0]);
                    expanded[e[2]] = Variable(e[0]);
                    if !fixed {
                        expanded[e[1]] = Variable(e[1]);
                    }
                    let projected: Box<[_]> = small.iter().map(|&i| e[i]).collect();
                    let claim = Approval {
                        slot,
                        closed: true,
                        embedding: e,
                        pattern: &pattern,
                        expanded: &expanded,
                        projected: &projected,
                    };
                    let pin = claim.pin().unwrap();
                    let got = verify(pin, claim, item);
                    match full.len() {
                        0 => assert_eq!(got, Err(Error::NoEmbedding)),
                        1 => {
                            let ok = got.unwrap();
                            assert_eq!(ok.embedding.outcome, path::Outcome::Unique);
                            let inserted = (0..4).find(|p| !e.contains(p)).unwrap();
                            assert_eq!(ok.inserted.as_ref(), &[inserted]);
                            // Replace the first X address by the last X. No spelling changes.
                            let mut fake = projected.clone();
                            fake[0] = e[2];
                            let altered = Approval {
                                projected: &fake,
                                ..claim
                            };
                            assert_eq!(verify(pin, altered, item), Err(Error::Approval));
                            assert_eq!(
                                verify(altered.pin().unwrap(), altered, item),
                                Err(Error::Projection(0))
                            );
                            // Still strictly increasing, every address selected,
                            // same arity, but one inserted site replaces a retained one.
                            let mut shifted = projected.clone();
                            let rank = shifted
                                .partition_point(|&p| p < inserted)
                                .min(shifted.len() - 1);
                            shifted[rank] = inserted;
                            assert!(shifted.windows(2).all(|w| w[0] < w[1]));
                            assert!(shifted.iter().all(|p| large.contains(p)));
                            let forged = Approval {
                                projected: &shifted,
                                ..claim
                            };
                            assert_eq!(
                                verify(forged.pin().unwrap(), forged, item),
                                Err(Error::Projection(rank))
                            );
                            // Same words, same root, same total, wrong selected count.
                            let mut bad = rc.clone();
                            let group = bad.iter().position(|g| g.word == x).unwrap();
                            bad[group].selected -= 1;
                            let mut wrong = item;
                            wrong.scopes[1].counts = &bad;
                            assert_eq!(
                                verify(pin, claim, wrong),
                                Err(Error::Relation(relation::Error::Scope(
                                    scope::Error::Multiplicity { side: 1, group }
                                )))
                            );
                        }
                        _ => assert_eq!(got, Err(Error::Ambiguous)),
                    }
                }
            }
        }
    }
    assert_eq!(totals, [28, 16, 4]);
}
