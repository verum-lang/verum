//! Stress preflight via typed inputs. No path evidence is consumed here.
//! The wire byte cap is independent of the record budget of this API.
use super::*;
use verum_proof::{
    paid_embedding_anchor as anchor, paid_embedding_extension as ext,
    paid_embedding_slots::Slot,
    paid_embedding_support::{self as support, Error as E, Lessons},
};

fn preflight(entries: &[Lessons<'_>]) -> Result<(), E> {
    with_goal(entries, |approved, selection, x| {
        support::freeze(approved, entries, selection, x).map(|_| ())
    })
}

fn with_goal<T>(
    entries: &[Lessons<'_>],
    check: impl FnOnce(support::Approval<'_>, anchor::Approval<'_>, ext::Approval<'_>) -> T,
) -> T {
    let pins: Box<[_]> = entries
        .iter()
        .map(|e| equal::pin(e.proof.lessons.pin))
        .collect();
    let first = entries[0];
    let slots = first.pair.slots;
    let pattern = first.pair.pattern;
    let n = pattern.len();
    let image: Box<[_]> = (0..n).collect();
    let large: Box<[_]> = slots.iter().copied().chain([n, n + 1]).collect();
    let expanded: Box<[_]> = pattern
        .iter()
        .copied()
        .chain([L("sun"), L("sun")])
        .collect();
    let x = ext::Approval {
        slot: Slot {
            id: 1,
            ppin: [1; 32],
            spin: [2; 32],
            root: [3; 32],
            masks: [slots, &large],
            budget: 2 * (n + 2),
        },
        closed: true,
        embedding: &image,
        pattern,
        expanded: &expanded,
        projected: slots,
    };
    let selection = anchor::Approval {
        extension_pin: x.pin().unwrap(),
        slots,
        pivot: first.proof.pivots[0].rank,
    };
    let approved = support::Approval {
        closed: true,
        lesson_pins: &pins,
        pair: 0,
        program: 0,
        anchor_pin: selection.pin().unwrap(),
    };
    check(approved, selection, x)
}

// 29 distinct question addresses share a literal. Their Cartesian product
// with all fact occurrences must precede the single variable's copy.
struct Dense {
    text: [Box<str>; 2],
    mask: [usize; 31],
    pattern: [r::Atom<'static>; 31],
    words: [Image; 31],
    pivots: [Pivot; 1],
    records: Box<[Record<'static>]>,
}

impl Dense {
    fn new(a: usize, b: usize, extra: usize) -> Self {
        let reds = "red ".repeat(29);
        let text = [
            format!("A who {}box. Who {reds}box? A.", "red ".repeat(a)).into_boxed_str(),
            format!(
                "B {}lid. {}Who {reds}lid? B.",
                "red ".repeat(b),
                "Z. ".repeat(extra)
            )
            .into_boxed_str(),
        ];
        let p = [6 + 4 * a, 2 + 4 * b];
        let q = [p[0] + 5, p[1] + 5 + 3 * extra];
        let records: Box<[_]> = (0..2)
            .flat_map(|side| {
                let first = [6, 2][side];
                let count = [a, b][side];
                let start = q[side];
                let target = p[side];
                let suffix = if side == 1 { extra } else { 0 };
                std::iter::once(row(side, target + 3))
                    .chain((side == 0).then(|| contact(0, start, 2, 3)))
                    .chain((1..=29).flat_map(move |k| {
                        (0..count).map(move |j| contact(k, start + 4 * k, first + j * 4, 3))
                    }))
                    .chain([
                        contact(30, start + 120, target, 3),
                        copy("edge", 30, start + 120, target, ["a", "b"][side]),
                    ])
                    .chain((0..suffix).map(move |i| Record::Row {
                        window: 1,
                        row: i + 1,
                        event: s(target + 5 + 3 * i, target + 6 + 3 * i),
                    }))
            })
            .collect();
        assert_eq!(records.len(), 7 + 29 * (a + b) + extra);
        Self {
            text,
            records,
            mask: std::array::from_fn(|i| i),
            pattern: std::array::from_fn(|i| match i {
                0 => L("who"),
                30 => V(30),
                _ => L("red"),
            }),
            words: std::array::from_fn(|i| image(q[0] + 4 * i, q[1] + 4 * i, 3)),
            pivots: [Pivot {
                rank: 29,
                position: 30,
                mask_ranks: [30, 29],
                anchors: p.map(|x| s(x, x + 3)),
                sources: [s(0, 1); 2],
            }],
        }
    }

    fn entry(&self) -> Lessons<'_> {
        let pair = Pair {
            lessons: [
                Lesson {
                    owner: "a",
                    text: &self.text[0],
                    mask: &self.mask,
                },
                Lesson {
                    owner: "b",
                    text: &self.text[1],
                    mask: &self.mask[1..],
                },
            ],
            slots: &self.mask[1..],
            pattern: &self.pattern,
            programs: &[Program {
                id: "edge",
                rule_json: r#"{"pivot":29,"width":1,"offset":0,"edge":0,"via":null}"#,
            }],
        };
        Lessons {
            pair,
            proof: Evidence {
                closed: true,
                lessons: seeds(pair, &self.records),
                words: &self.words,
                pivots: &self.pivots,
            },
        }
    }
}

#[test]
fn repeated_literal_cannot_hide_an_address_or_clip_a_required_row() {
    let full = Dense::new(70, 71, 0);
    let over = Dense::new(70, 71, 1);
    let mut duplicate = full.records.clone();
    duplicate[3] = duplicate[2];
    let mut entry = full.entry();
    let failed = |why| Err(E::Lessons(0, Error::Lessons(why)));
    assert_eq!(preflight(&[entry]), Ok(()));
    entry.proof.lessons.records = &duplicate;
    assert_eq!(preflight(&[entry]), failed(r::Failure::Mismatch(3)));
    entry.proof.lessons.records = &full.records[..4095];
    assert_eq!(preflight(&[entry]), failed(r::Failure::Missing(4095)));

    let mut last = over.entry();
    assert_eq!(preflight(&[last]), failed(r::Failure::Limit));
    // Even a claimed closed ledger cut exactly at the cap still needs row 4097.
    last.proof.lessons.records = &over.records[..4096];
    assert_eq!(preflight(&[last]), failed(r::Failure::Limit));
}

#[test]
fn account_for_every_registered_occurrence_even_if_the_mask_and_pin_repeat() {
    let full = Dense::new(70, 71, 0);
    let half = Dense::new(35, 35, 11);
    let plus = Dense::new(35, 35, 12);
    let mut entries = [full.entry(); 17];
    entries[15] = half.entry();
    entries[16] = half.entry();
    // 15 * 4096 + 2 * 2048 = 65536. Selecting entry zero cannot skip the last.
    assert_eq!(preflight(&entries), Ok(()));
    entries[16] = plus.entry();
    assert_eq!(preflight(&entries), Err(E::Limit));

    let small = Lessons {
        pair: P,
        proof: Evidence {
            closed: true,
            lessons: seeds(P, LEDGER),
            words: &WORDS,
            pivots: &PIVOTS,
        },
    };
    assert_eq!(preflight(&[small; 128]), Ok(()));
    assert_eq!(preflight(&[small; 129]), Err(E::Limit));
}

#[test]
fn retained_pair_charge_preserves_the_rule_limit_and_refusal_order() {
    use verum_proof::{
        paid_embedding_facts as facts, paid_embedding_joint as joint,
        paid_embedding_stable as stable, paid_embedding_stable_joint as link,
        paid_embedding_stable_rule as rule,
    };
    let check = |entries: &[Lessons<'_>], pair, owner: &str| {
        with_goal(entries, |a, selection, extension| {
            let registry = stable::Registry {
                lesson_pins: a.lesson_pins,
                closed: true,
                pair,
                program: 0,
            };
            let root = registry.pin().unwrap();
            let facts = facts::Approval {
                anchor_pin: a.anchor_pin,
                sources: [owner, "long"].map(|owner| facts::Source {
                    owner,
                    facts: "A.",
                    closed: true,
                }),
            };
            let goal = link::Goal { selection, extension, facts };
            let gp = stable::pin(root, a.anchor_pin);
            let pin = rule::pin(link::pin(gp, joint::pin(facts.pin().unwrap())));
            rule::freeze(root, pin, registry, entries, goal).err()
        })
    };
    let full = Dense::new(70, 71, 0);
    let half = Dense::new(35, 35, 11);
    let plus = Dense::new(35, 35, 12);
    let mut entries = [full.entry(); 17];
    entries[14] = half.entry();
    entries[15] = half.entry();
    // 14 * 4096 + 2 * 2048 + 4096 for pair zero. Admission is inclusive.
    assert_eq!(check(&entries[..16], 0, "short"), None);
    entries[15] = plus.entry();
    assert_eq!(check(&entries[..16], 0, "short"), Some(rule::Error::Limit));
    assert_eq!(check(&entries[..16], 15, "short"), None);
    // The extra charge is rule-only, after the owner check.
    let linked = |e| Some(rule::Error::Link(e));
    assert_eq!(check(&entries[..16], 0, "a"), linked(link::Error::Owner(0)));
    // The roster itself now has 65,537 records. Its cap takes precedence
    // over the invalid tail and owner. No selected token may escape.
    entries[16].proof.closed = false;
    assert_eq!(check(&entries, 0, "a"), linked(link::Error::Support(E::Limit)));
}
