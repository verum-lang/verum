//! Moving a separator can leave every retained image and the whole mask
//! unchanged. Confirm each inserted contact and the original byte approval.
use verum_proof::{
    paid_embedding::{
        self as path,
        Cell::{Allowed as A, Forbidden as F},
        Image, Sequence, Witness,
    },
    paid_embedding_anchor as anchor, paid_embedding_extension as ext,
    paid_embedding_facts::{self as facts, Contact, Source},
    paid_embedding_joint::{self as joint, Coverage, Row},
    paid_embedding_scope::{Count, Scope},
    paid_embedding_slots::{Slot, Submission},
    paid_provenance::renaming::Atom::{Literal as L, Variable as V},
    paid_suffix::Span,
};

const fn span(start: usize, end: usize) -> Span {
    Span { start, end }
}

// Independent byte tables. In the final pair even the inserted spans agree.
const QUESTIONS: [(&str, [usize; 2]); 4] = [
    ("Who tags  red red lid?", [10, 14]),
    ("Who tags red  red lid?", [9, 14]),
    ("Who tags red red  lid?", [9, 13]),
    ("Who tags red red\t lid?", [9, 13]),
];
const SCENES: [(&str, [usize; 2]); 4] = [
    ("B tags  red red lid.", [8, 12]),
    ("B tags red  red lid.", [7, 12]),
    ("B tags red red  lid.", [7, 11]),
    ("B tags red red\t lid.", [7, 11]),
];

fn contacts(q: [usize; 2], f: [usize; 2]) -> [Contact; 8] {
    let pair = |side, position, query, mention| Contact { side, position, query, row: 0, mention };
    let red = |i: usize, j: usize| pair(1, 2 + i, span(q[i], q[i] + 3), span(f[j], f[j] + 3));
    [
        pair(0, 1, span(4, 8), span(2, 6)),
        pair(0, 2, span(9, 12), span(7, 10)),
        pair(1, 1, span(4, 8), span(2, 6)),
        red(0, 0),
        red(0, 1),
        red(1, 0),
        red(1, 1),
        pair(1, 4, span(18, 21), span(16, 19)),
    ]
}

#[test]
fn fixed_extrema_do_not_reauthorize_displaced_insertions_or_unused_contacts() {
    let count = |word, total, selected| Count { word, total, selected };
    let short = [count("Who", 1, 0), count("tags", 1, 1), count("box", 1, 1)];
    let long = [short[0], short[1], count("red", 2, 2), count("lid", 1, 1)];
    let masks: [&[usize]; 2] = [&[1, 2], &[1, 2, 3, 4]];
    let mut approvals = [[0u8; 32]; 16];
    let mut totals = [0usize; 3];
    for (qi, (question, q)) in QUESTIONS.into_iter().enumerate() {
        let plan = path::Plan {
            left: Sequence { owner: "short", text: "Who tags box?" },
            right: Sequence { owner: "long", text: question },
            relation: &[A, F, F, F, F, F, A, F, F, F, F, F, F, F, A],
            closed: true,
        };
        // The typed registrar commits to these local files before evidence.
        let raw = format!("{}\n{}\n", plan.left.text, question);
        let ppin = blake3::hash(raw.as_bytes());
        let scopes = format!("{}\n1,2\n1,2,3,4\n", ppin.to_hex());
        let root = plan.pin().unwrap();
        let extension = ext::Approval {
            slot: Slot {
                id: 7,
                root,
                masks,
                budget: 10,
                ppin: ppin.into(),
                spin: blake3::hash(scopes.as_bytes()).into(),
            },
            closed: true,
            embedding: &[0, 1, 4],
            projected: &[1, 4],
            pattern: &[L("Who"), L("tags"), V(2)],
            expanded: &[L("Who"), L("tags"), L("red"), L("red"), V(4)],
        };
        let selection =
            anchor::Approval { extension_pin: extension.pin().unwrap(), slots: &[2], pivot: 0 };
        for (fi, (text, f)) in SCENES.into_iter().enumerate() {
            let prior = facts::Approval {
                anchor_pin: selection.pin().unwrap(),
                sources: [
                    Source { owner: "short", facts: "A tags box.", closed: true },
                    Source { owner: "long", facts: text, closed: true },
                ],
            };
            let fp = prior.pin().unwrap();
            let approved = joint::pin(fp);
            let index = 4 * qi + fi;
            approvals[index] = fp;

            let images = [
                Image { left: span(0, 3), right: span(0, 3) },
                Image { left: span(4, 8), right: span(4, 8) },
                Image { left: span(9, 12), right: span(18, 21) },
            ];
            let item = Submission {
                id: 7,
                plan,
                plan_bytes: raw.as_bytes(),
                scope_bytes: scopes.as_bytes(),
                scopes: [
                    Scope { mask: masks[0], counts: &short, closed: true },
                    Scope { mask: masks[1], counts: &long, closed: true },
                ],
                evidence: path::Evidence {
                    pin: root,
                    earliest: Witness::Full(&images),
                    latest: Witness::Full(&images),
                },
            };
            let bindings =
                [anchor::Binding { positions: [2, 4], mask_ranks: [1, 3], image: images[2] }];
            let rows = [
                Row { side: 0, row: 0, event: span(0, 10), indices: &[0, 1] },
                Row { side: 1, row: 0, event: span(0, 19), indices: &[2, 3, 6, 7] },
            ];
            let replay = |pin, records: &[Contact]| {
                let jp = joint::pin(pin);
                joint::verify(
                    jp,
                    prior,
                    selection,
                    extension,
                    item,
                    joint::Evidence {
                        pin: jp,
                        closed: true,
                        rows: &rows,
                        facts: facts::Evidence {
                            pin,
                            closed: true,
                            contacts: records,
                            anchor: anchor::Evidence { pin: prior.anchor_pin, bindings: &bindings },
                        },
                    },
                )
            };
            let expected = contacts(q, f);
            for &other in &approvals[..index] {
                // Even a coherent older pair of approvals cannot be transferred.
                assert_eq!(
                    replay(other, &expected),
                    Err(joint::Error::Facts(facts::Error::Approval))
                );
                totals[2] += 1;
            }
            for (_, other_q) in QUESTIONS {
                for (_, other_f) in SCENES {
                    let records = contacts(other_q, other_f);
                    let result = replay(fp, &records);
                    if let Some(i) = records.iter().zip(expected).position(|(a, b)| *a != b) {
                        assert_eq!(result, Err(joint::Error::Facts(facts::Error::Mismatch(i))));
                        totals[1] += 1;
                    } else {
                        let got = result.unwrap();
                        assert_eq!(got.pin, approved);
                        assert_eq!(got.facts.anchor.pivot, bindings[0]);
                        assert_eq!(got.facts.contacts, [2, 6]);
                        assert_eq!(got.coverage, [Coverage::Covered(1); 2]);
                        totals[0] += 1;
                    }
                }
            }
            // The canonical injection ignores records 4 and 5. Both are still
            // obligatory. Keep the selected indices and every other pair intact.
            for (i, j) in [(4, 3), (5, 6)] {
                let mut duplicate = expected;
                duplicate[i].mention = expected[j].mention;
                assert_eq!(
                    replay(fp, &duplicate),
                    Err(joint::Error::Facts(facts::Error::Mismatch(i)))
                );
            }
        }
    }
    assert_eq!(totals, [36, 220, 120]);
}
