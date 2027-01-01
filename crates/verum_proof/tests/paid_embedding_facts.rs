#[path = "paid_embedding_facts/joint.rs"]
mod joint;

use verum_proof::{
    paid_embedding::{
        self as path,
        Cell::{Allowed as A, Forbidden as F},
        Image, Sequence, Witness,
    },
    paid_embedding_anchor as anchor, paid_embedding_extension as ext,
    paid_embedding_facts::{self as facts, Approval, Contact, Error, Source},
    paid_embedding_scope::{Count, Scope},
    paid_embedding_slots::{Slot, Submission},
    paid_provenance::renaming::Atom::{Literal as L, Variable as V},
    paid_suffix::Span,
};

const fn s(start: usize, end: usize) -> Span {
    Span { start, end }
}
const fn count(word: &'static str, total: usize, selected: usize) -> Count<'static> {
    Count {
        word,
        total,
        selected,
    }
}

const PATH: &[Image] = &[
    Image {
        left: s(0, 3),
        right: s(0, 3),
    },
    Image {
        left: s(4, 8),
        right: s(4, 8),
    },
    Image {
        left: s(9, 12),
        right: s(17, 20),
    },
];
const BINDINGS: &[anchor::Binding] = &[anchor::Binding {
    positions: [2, 4],
    mask_ranks: [1, 3],
    image: PATH[2],
}];

fn fixture() -> (
    Approval<'static>,
    anchor::Approval<'static>,
    ext::Approval<'static>,
    Submission<'static>,
) {
    // Independent matrix. No inferred masks, relation generation or answer.
    let plan = path::Plan {
        left: Sequence {
            owner: "short",
            text: "Who tags box?",
        },
        right: Sequence {
            owner: "long",
            text: "Who tags red\tred lid?",
        },
        relation: &[A, F, F, F, F, F, A, F, F, F, F, F, F, F, A],
        closed: true,
    };
    let root = plan.pin().unwrap();
    let masks: [&[usize]; 2] = [&[1, 2], &[1, 2, 3, 4]];
    let slot = Slot {
        id: 7,
        root,
        budget: 10,
        masks,
        ppin: blake3::hash(b"plan").into(),
        spin: blake3::hash(b"scope").into(),
    };
    let ext = ext::Approval {
        slot,
        closed: true,
        embedding: &[0, 1, 4],
        projected: &[1, 4],
        pattern: &[L("Who"), L("tags"), V(2)],
        expanded: &[L("Who"), L("tags"), L("red"), L("red"), V(4)],
    };
    const SHORT: &[Count<'static>] = &[count("Who", 1, 0), count("tags", 1, 1), count("box", 1, 1)];
    const LONG: &[Count<'static>] = &[
        count("Who", 1, 0),
        count("tags", 1, 1),
        count("red", 2, 2),
        count("lid", 1, 1),
    ];
    let item = Submission {
        id: 7,
        plan_bytes: b"plan",
        scope_bytes: b"scope",
        plan,
        scopes: [
            Scope {
                mask: masks[0],
                counts: SHORT,
                closed: true,
            },
            Scope {
                mask: masks[1],
                counts: LONG,
                closed: true,
            },
        ],
        evidence: path::Evidence {
            pin: root,
            earliest: Witness::Full(PATH),
            latest: Witness::Full(PATH),
        },
    };
    let selection = anchor::Approval {
        extension_pin: ext.pin().unwrap(),
        slots: &[2],
        pivot: 0,
    };
    let approval = Approval {
        anchor_pin: selection.pin().unwrap(),
        sources: [
            Source {
                owner: "short",
                facts: "A tags box.",
                closed: true,
            },
            Source {
                owner: "long",
                facts: "B tags RED red lid. C lifts lid!",
                closed: true,
            },
        ],
    };
    (approval, selection, ext, item)
}

const fn hit(side: usize, position: usize, query: Span, row: usize, mention: Span) -> Contact {
    Contact {
        side,
        position,
        query,
        row,
        mention,
    }
}
const ALL: [Contact; 9] = [
    hit(0, 1, s(4, 8), 0, s(2, 6)),
    hit(0, 2, s(9, 12), 0, s(7, 10)),
    hit(1, 1, s(4, 8), 0, s(2, 6)),
    hit(1, 2, s(9, 12), 0, s(7, 10)),
    hit(1, 2, s(9, 12), 0, s(11, 14)),
    hit(1, 3, s(13, 16), 0, s(7, 10)),
    hit(1, 3, s(13, 16), 0, s(11, 14)),
    hit(1, 4, s(17, 20), 0, s(15, 18)),
    hit(1, 4, s(17, 20), 1, s(28, 31)),
];

fn proof<'a>(prior: Approval<'_>, contacts: &'a [Contact]) -> facts::Evidence<'a> {
    facts::Evidence {
        pin: prior.pin().unwrap(),
        closed: true,
        contacts,
        anchor: anchor::Evidence {
            pin: prior.anchor_pin,
            bindings: BINDINGS,
        },
    }
}

#[test]
fn every_equal_pair_and_second_pivot_row_is_retained() {
    let (prior, a, x, item) = fixture();
    let check = |records: &[Contact]| {
        facts::verify(
            prior.pin().unwrap(),
            prior,
            a,
            x,
            item,
            proof(prior, records),
        )
    };
    let result = check(&ALL).unwrap();
    assert_eq!(result.contacts, [2, 7]);
    assert_eq!(result.pivot_mentions, [1, 2]);
    assert_eq!(result.anchor.pivot, BINDINGS[0]);
    assert_eq!(check(&ALL[..8]), Err(Error::Missing(8)));
    let mut extra = [ALL[0]; 10];
    extra[..9].copy_from_slice(&ALL);
    assert_eq!(check(&extra), Err(Error::Extra(9)));
    let mut moved = ALL;
    moved[3].query = ALL[5].query;
    assert_eq!(check(&moved), Err(Error::Mismatch(3)));
    let mut moved = ALL;
    moved[8].mention = ALL[7].mention;
    assert_eq!(check(&moved), Err(Error::Mismatch(8)));
}

#[test]
fn even_newly_approved_facts_must_explain_both_complete_masks() {
    let (prior, a, x, item) = fixture();
    for (side, text, position) in [
        (0, "A sees box.", 1),
        (0, "Who tags box.", 0),
        (1, "B tags set set lid.", 2),
        (1, "B tags RED red tin.", 4),
    ] {
        let mut fresh = prior;
        fresh.sources[side].facts = text;
        let e = proof(fresh, &ALL);
        assert_eq!(
            facts::verify(e.pin, fresh, a, x, item, e),
            Err(Error::Mask { side, position })
        );
    }
    let mut same = prior;
    same.sources[0].facts = "Z tags box.";
    let p = prior.pin().unwrap();
    assert_eq!(
        facts::verify(p, same, a, x, item, proof(prior, &ALL)),
        Err(Error::Approval)
    );
    let mut bad = prior;
    bad.sources[1].owner = "short";
    let e = proof(bad, &ALL);
    assert_eq!(
        facts::verify(e.pin, bad, a, x, item, e),
        Err(Error::Owner(1))
    );
}

#[test]
fn unsupported_open_limited_and_failed_anchor_cannot_certify_contacts() {
    let (prior, a, x, item) = fixture();
    let p = prior.pin().unwrap();
    let mut e = proof(prior, &ALL);
    e.closed = false;
    assert_eq!(
        facts::verify(p, prior, a, x, item, e),
        Err(Error::OpenEvidence)
    );
    let mut open = prior;
    open.sources[1].closed = false;
    assert_eq!(open.pin(), Err(Error::OpenSource(1)));
    for text in ["A tags box?", "A tags box. Who tags box?", "A tags box"] {
        let mut bad = prior;
        bad.sources[0].facts = text;
        let e = proof(bad, &ALL);
        assert_eq!(
            facts::verify(e.pin, bad, a, x, item, e),
            Err(Error::Unsupported)
        );
    }
    let long = "X ".repeat(129) + ".";
    let bad = Approval {
        sources: [
            Source {
                facts: &long,
                ..prior.sources[0]
            },
            prior.sources[1],
        ],
        ..prior
    };
    let e = proof(bad, &ALL);
    assert_eq!(facts::verify(e.pin, bad, a, x, item, e), Err(Error::Limit));
    let mut bindings = [BINDINGS[0]];
    bindings[0].image.right = s(13, 16);
    let mut e = proof(prior, &ALL);
    e.anchor.bindings = &bindings;
    assert_eq!(
        facts::verify(p, prior, a, x, item, e),
        Err(Error::Anchor(anchor::Error::Span { slot: 0, side: 1 }))
    );
}

#[test]
fn question_and_facts_share_the_scene_word_limit_on_each_side() {
    let (prior, a, x, item) = fixture();
    for (side, room) in [(0, 122), (1, 115)] {
        // 3 + 3 + 122 short, 5 + 8 + 115 long.
        for excess in [0, 1] {
            let text = format!(
                "{} {}.",
                prior.sources[side].facts,
                "q ".repeat(room + excess)
            );
            let mut sources = prior.sources;
            sources[side].facts = &text;
            let local = Approval { sources, ..prior };
            let e = proof(local, &ALL);
            let result = facts::verify(e.pin, local, a, x, item, e);
            if excess == 0 {
                assert_eq!(result.unwrap().contacts, [2, 7]);
            } else {
                assert_eq!(result, Err(Error::Limit));
            }
        }
    }
}

#[path = "paid_embedding_facts/cross.rs"]
mod cross_width;

mod cross {
    use super::*;
    use verum_proof::paid_provenance::renaming::{self as old, Record};

    // Byte-level oracle on this ASCII corpus. No production tokenizer,
    // relation builder, row splitter or occurrence addresses are used.
    fn words(text: &str) -> impl Iterator<Item = (usize, Span)> + '_ {
        let bytes = text.as_bytes();
        (0..bytes.len()).filter_map(move |i| {
            if !bytes[i].is_ascii_alphabetic() || (i > 0 && bytes[i - 1].is_ascii_alphabetic()) {
                return None;
            }
            let row = bytes[..i]
                .iter()
                .filter(|&&c| matches!(c, b'.' | b'!' | b';'))
                .count();
            let end = (i..bytes.len())
                .find(|&k| !bytes[k].is_ascii_alphabetic())
                .unwrap_or(bytes.len());
            Some((row, s(i, end)))
        })
    }

    fn pairs<'a>(side: usize, q: &'a str, f: &'a str) -> impl Iterator<Item = Contact> + 'a {
        words(q).enumerate().flat_map(move |(pos, (_, query))| {
            words(f).filter_map(move |(row, m)| {
                q[query.start..query.end]
                    .eq_ignore_ascii_case(&f[m.start..m.end])
                    .then_some(hit(side, pos, query, row, m))
            })
        })
    }

    // Reorder the same physical pairs for the legacy row-major ledger.
    // The independently pinned rule takes word zero when left of the pivot.
    pub(super) fn ledger(
        window: usize,
        facts: &str,
        q: &str,
        offset: usize,
        value: &'static str,
    ) -> impl Iterator<Item = Record<'static>> {
        let shift = |p: Span| s(p.start + offset, p.end + offset);
        let last = words(q).count() - 1;
        let mut log = [Record::Row {
            window,
            row: 0,
            event: s(0, 0),
        }; 16];
        let mut k = 0;
        for row in 0..=words(facts).last().unwrap().0 {
            let sites = || words(facts).filter(move |x| x.0 == row).map(|x| x.1);
            let source = sites().next().unwrap();
            log[k] = Record::Row {
                window,
                row,
                event: s(source.start, sites().last().unwrap().end),
            };
            k += 1;
            for c in pairs(0, q, facts).filter(|c| c.row == row) {
                log[k] = Record::Contact {
                    slot: c.position,
                    query: shift(c.query),
                    anchor: c.mention,
                };
                k += 1;
            }
            for c in pairs(0, q, facts).filter(|c| c.row == row && c.position == last) {
                log[k] = Record::Copy {
                    program: "first",
                    slot: last,
                    query: shift(c.query),
                    anchor: c.mention,
                    source,
                    value,
                };
                k += 1;
            }
        }
        log.into_iter().take(k)
    }

    fn compare_legacy(side: usize, facts: &str, q: &str, expected: &[usize], joint: bool) {
        use old::{
            Failure::{Mask, Split},
            Lesson, Pair, Program, Scene, Trial,
        };
        let (first, second, control, cq, large, small, pattern, rule): (
            _,
            _,
            _,
            _,
            &[usize],
            &[usize],
            &[_],
            _,
        ) = if side == 0 {
            (
                "A tags box.",
                "B lifts mug.",
                "D lifts mug.",
                "Who tags mug?",
                &[1, 2],
                &[2],
                &[L("who"), L("tags"), V(2)],
                r#"{"pivot":0,"width":1,"offset":0,"edge":0,"via":null}"#,
            )
        } else {
            (
                "A tags red red lid.",
                "B lifts red red mug.",
                "D lifts red red mug.",
                "Who tags red red mug?",
                &[1, 2, 3, 4],
                &[2, 3, 4],
                &[L("who"), L("tags"), L("red"), L("red"), V(4)],
                r#"{"pivot":2,"width":1,"offset":0,"edge":0,"via":null}"#,
            )
        };
        let one = format!("{first} {q} A.");
        let two = format!("{second} {cq} B.");
        let pair = Pair {
            lessons: [
                Lesson {
                    owner: "a",
                    text: &one,
                    mask: large,
                },
                Lesson {
                    owner: "b",
                    text: &two,
                    mask: small,
                },
            ],
            slots: small,
            pattern,
            programs: &[Program {
                id: "first",
                rule_json: rule,
            }],
        };
        let pin = pair.pin().unwrap();
        let seeds = ledger(0, first, q, first.len() + 1, "a")
            .chain(ledger(1, second, cq, second.len() + 1, "b"))
            .collect::<Box<[_]>>();
        let frozen = old::freeze(
            pair,
            pin,
            old::Evidence {
                pin,
                closed: true,
                records: &seeds,
            },
        )
        .unwrap();
        let events = ledger(2, facts, q, 0, "c")
            .chain(ledger(3, control, cq, 0, "d"))
            .collect::<Box<[_]>>();
        let n = words(q).count();
        for bits in 0..(1usize << n) {
            let mask = (0..n)
                .filter(|&i| bits & (1usize << i) != 0)
                .collect::<Box<[_]>>();
            let trial = Trial {
                target: Scene {
                    owner: if side == 0 { "short" } else { "long" },
                    facts,
                    question: q,
                    mask: &mask,
                },
                control: Scene {
                    owner: "c",
                    facts: control,
                    question: cq,
                    mask: small,
                },
            };
            let pin = trial.pin(pin).unwrap();
            let result = old::verify(
                &frozen,
                trial,
                pin,
                old::Evidence {
                    pin,
                    closed: true,
                    records: &events,
                },
            )
            .map(|_| ());
            let want = if mask.as_ref() != expected {
                Err(Mask(2))
            } else if joint {
                Ok(())
            } else {
                Err(Split(2))
            };
            assert_eq!(result, want, "side={side} mask={mask:?}");
        }
    }

    #[test]
    fn mask_membership_and_joint_row_coverage_are_independent() {
        for (side, text, joint) in [
            (0, "C tags box.", true),
            (0, "C lifts box. K tags crate.", false),
            (1, "C tags RED red lid.", true),
            (1, "C tags red lid.", false),
            (1, "C tags red lid. E lifts RED.", false),
        ] {
            let (mut prior, a, x, item) = fixture();
            prior.sources[side].facts = text;
            let axis = [item.plan.left, item.plan.right];
            let records = (0..2)
                .flat_map(|k| pairs(k, axis[k].text, prior.sources[k].facts))
                .collect::<Box<[_]>>();
            let check = |r: &[Contact]| {
                facts::verify(prior.pin().unwrap(), prior, a, x, item, proof(prior, r))
            };
            let got = check(&records).unwrap();
            assert_eq!(got.contacts.iter().sum::<usize>(), records.len());
            let expected = (0..words(axis[side].text).count())
                .filter(|&k| records.iter().any(|r| r.side == side && r.position == k))
                .collect::<Box<[_]>>();
            assert_eq!(&*expected, x.slot.masks[side]);
            compare_legacy(side, text, axis[side].text, &expected, joint);
            for i in 0..records.len() {
                for field in 0..7 {
                    let mut wrong = records.clone();
                    let c = &mut wrong[i];
                    match field {
                        0 => c.side ^= 1,
                        1 => c.position += 1,
                        2 => c.row += 1,
                        3 => c.query.start += 1,
                        4 => c.query.end -= 1,
                        5 => c.mention.start += 1,
                        _ => c.mention.end -= 1,
                    }
                    assert_eq!(check(&wrong), Err(Error::Mismatch(i)));
                }
            }
        }
    }
}

#[path = "paid_embedding_facts/cross_control.rs"]
mod cross_control;

#[path = "paid_embedding_facts/cross_continuation.rs"]
mod cross_continuation;

#[path = "paid_embedding_facts/cross_active.rs"]
mod cross_active;
