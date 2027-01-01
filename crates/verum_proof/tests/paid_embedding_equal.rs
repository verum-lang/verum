use verum_proof::{
    paid_embedding::Image,
    paid_embedding_equal::{self as equal, Error, Evidence, Pivot},
    paid_provenance::renaming::{
        self as r,
        Atom::{Literal as L, Variable as V},
        Lesson, Pair, Program, Record,
    },
    paid_suffix::Span,
};

const fn s(start: usize, end: usize) -> Span {
    Span { start, end }
}
const fn image(l: usize, r: usize, n: usize) -> Image {
    Image {
        left: s(l, l + n),
        right: s(r, r + n),
    }
}
const fn row(window: usize, end: usize) -> Record<'static> {
    Record::Row {
        window,
        row: 0,
        event: s(0, end),
    }
}
const fn contact(slot: usize, q: usize, a: usize, n: usize) -> Record<'static> {
    Record::Contact {
        slot,
        query: s(q, q + n),
        anchor: s(a, a + n),
    }
}
const fn copy(
    program: &'static str,
    slot: usize,
    q: usize,
    a: usize,
    value: &'static str,
) -> Record<'static> {
    Record::Copy {
        program,
        slot,
        query: s(q, q + 3),
        anchor: s(a, a + 3),
        source: s(0, 1),
        value,
    }
}

const P: Pair<'static> = Pair {
    lessons: [
        Lesson {
            owner: "a",
            text: "A tags old box. Who tags old box? A.",
            mask: &[1, 2, 3],
        },
        Lesson {
            owner: "b",
            text: "B lifts new lid. Who tags new lid? B.",
            mask: &[2, 3],
        },
    ],
    slots: &[2, 3],
    pattern: &[L("who"), L("tags"), V(2), V(3)],
    programs: &[
        Program {
            id: "near",
            rule_json: r#"{"pivot":0,"width":1,"offset":-2,"via":null}"#,
        },
        Program {
            id: "far",
            rule_json: r#"{"pivot":1,"width":1,"offset":-3,"via":null}"#,
        },
    ],
};

const LEDGER: &[Record<'static>] = &[
    row(0, 14),
    contact(1, 20, 2, 4),
    contact(2, 25, 7, 3),
    contact(3, 29, 11, 3),
    copy("near", 2, 25, 7, "a"),
    copy("far", 3, 29, 11, "a"),
    row(1, 15),
    contact(2, 26, 8, 3),
    contact(3, 30, 12, 3),
    copy("near", 2, 26, 8, "b"),
    copy("far", 3, 30, 12, "b"),
];
const WORDS: [Image; 4] = [
    image(16, 17, 3),
    image(20, 21, 4),
    image(25, 26, 3),
    image(29, 30, 3),
];
const PIVOTS: [Pivot; 2] = [
    Pivot {
        rank: 0,
        position: 2,
        mask_ranks: [1, 0],
        anchors: [s(7, 10), s(8, 11)],
        sources: [s(0, 1); 2],
    },
    Pivot {
        rank: 1,
        position: 3,
        mask_ranks: [2, 1],
        anchors: [s(11, 14), s(12, 15)],
        sources: [s(0, 1); 2],
    },
];

fn seeds<'a>(pair: Pair<'_>, records: &'a [Record<'a>]) -> r::Evidence<'a> {
    r::Evidence {
        pin: pair.pin().unwrap(),
        closed: true,
        records,
    }
}

#[test]
fn every_word_and_both_program_ranks_are_required_before_a_trial() {
    let lessons = seeds(P, LEDGER);
    let pin = equal::pin(lessons.pin);
    let proof = Evidence {
        closed: true,
        lessons,
        words: &WORDS,
        pivots: &PIVOTS,
    };
    let check = |e: Evidence<'_>| equal::verify(pin, P, e).map(|_| ());
    assert_eq!(check(proof), Ok(()));
    assert_eq!(
        check(Evidence {
            closed: false,
            ..proof
        }),
        Err(Error::Open)
    );
    assert_eq!(
        equal::verify(lessons.pin, P, proof).err(),
        Some(Error::Approval)
    );
    assert_eq!(
        check(Evidence {
            words: &WORDS[1..],
            ..proof
        }),
        Err(Error::WordCount)
    );
    assert_eq!(
        check(Evidence {
            pivots: &PIVOTS[..1],
            ..proof
        }),
        Err(Error::ProgramCount)
    );
    assert_eq!(
        check(Evidence {
            lessons: seeds(P, &LEDGER[..10]),
            ..proof
        }),
        Err(Error::Lessons(r::Failure::Missing(10)))
    );
    let mut words = WORDS;
    words[0].right = s(0, 1); // Who has no contact, but remains mandatory.
    assert_eq!(
        check(Evidence {
            words: &words,
            ..proof
        }),
        Err(Error::Word {
            side: 1,
            position: 0
        })
    );
    let verify = |pivots: &[Pivot]| check(Evidence { pivots, ..proof });
    let mut p = PIVOTS;
    p.swap(0, 1); // same physical sources and values under both programs
    assert_eq!(verify(&p), Err(Error::Pivot(0)));
    let mut p = PIVOTS;
    p[1].rank = usize::MAX;
    assert_eq!(verify(&p), Err(Error::Pivot(1)));
    let mut p = PIVOTS;
    p[1].mask_ranks.swap(0, 1);
    assert_eq!(
        verify(&p),
        Err(Error::MaskRank {
            side: 0,
            program: 1
        })
    );
    let mut p = PIVOTS;
    p[1].anchors[1] = PIVOTS[0].anchors[1];
    assert_eq!(
        verify(&p),
        Err(Error::Address {
            side: 1,
            program: 1
        })
    );
    let mut p = PIVOTS;
    p[0].sources[0] = s(34, 35); // same A in the answer
    assert_eq!(
        verify(&p),
        Err(Error::Address {
            side: 0,
            program: 0
        })
    );
    let mut bad = P;
    bad.lessons[0].mask = &[2, 3];
    let lessons = seeds(bad, LEDGER);
    assert_eq!(
        equal::verify(equal::pin(lessons.pin), bad, Evidence { lessons, ..proof }).err(),
        Some(Error::Lessons(r::Failure::NoReduction))
    );
}

#[test]
fn a_common_edge_source_does_not_identify_the_anchor() {
    let pair = Pair {
        lessons: [
            Lesson {
                owner: "a",
                text: "A tags box BOX. Who tags box? A.",
                mask: &[1, 2],
            },
            Lesson {
                owner: "b",
                text: "B lifts lid. Who tags lid? B.",
                mask: &[2],
            },
        ],
        slots: &[2],
        pattern: &[L("who"), L("tags"), V(2)],
        programs: &[Program {
            id: "edge",
            rule_json: r#"{"pivot":0,"edge":0,"width":1,"offset":0,"via":null}"#,
        }],
    };
    let records = [
        row(0, 14),
        contact(1, 20, 2, 4),
        contact(2, 25, 7, 3),
        contact(2, 25, 11, 3),
        copy("edge", 2, 25, 7, "a"),
        copy("edge", 2, 25, 11, "a"),
        row(1, 11),
        contact(2, 22, 8, 3),
        copy("edge", 2, 22, 8, "b"),
    ];
    let lessons = seeds(pair, &records);
    let pin = equal::pin(lessons.pin);
    assert!(r::freeze(pair, lessons.pin, lessons).is_ok());
    let words = [image(16, 13, 3), image(20, 17, 4), image(25, 22, 3)];
    for site in [s(7, 10), s(11, 14)] {
        let pivots = [Pivot {
            anchors: [site, s(8, 11)],
            ..PIVOTS[0]
        }];
        let proof = Evidence {
            closed: true,
            lessons,
            words: &words,
            pivots: &pivots,
        };
        assert_eq!(
            equal::verify(pin, pair, proof).err(),
            Some(Error::Ambiguous {
                side: 0,
                program: 0
            })
        );
        let incomplete = Evidence {
            lessons: seeds(pair, &records[..5]),
            ..proof
        };
        assert_eq!(
            equal::verify(pin, pair, incomplete).err(),
            Some(Error::Lessons(r::Failure::Missing(5)))
        );
    }
}

#[test]
fn the_small_mask_may_belong_to_either_lesson() {
    let full = Lesson {
        owner: "a",
        text: "A tags box. Who tags box? A.",
        mask: &[1, 2],
    };
    let small = Lesson {
        owner: "b",
        text: "B lifts lid. Who tags lid? B.",
        mask: &[2],
    };
    let two = |i| {
        [
            row(i, 10),
            contact(1, 16, 2, 4),
            contact(2, 21, 7, 3),
            copy("near", 2, 21, 7, "a"),
        ]
    };
    let one = |i| {
        [
            row(i, 11),
            contact(2, 22, 8, 3),
            copy("near", 2, 22, 8, "b"),
        ]
    };
    for reverse in [false, true] {
        let pair = Pair {
            lessons: if reverse {
                [small, full]
            } else {
                [full, small]
            },
            slots: &[2],
            pattern: &[L("who"), L("tags"), V(2)],
            programs: &P.programs[..1],
        };
        let mut records = [row(0, 0); 7];
        if reverse {
            records[..3].copy_from_slice(&one(0));
            records[3..].copy_from_slice(&two(1));
        } else {
            records[..4].copy_from_slice(&two(0));
            records[4..].copy_from_slice(&one(1));
        }
        let lessons = seeds(pair, &records);
        let mut words = [image(12, 13, 3), image(16, 17, 4), image(21, 22, 3)];
        let mut pivots = [PIVOTS[0]];
        if reverse {
            for word in &mut words {
                std::mem::swap(&mut word.left, &mut word.right);
            }
            pivots[0].anchors.swap(0, 1);
            pivots[0].mask_ranks.swap(0, 1);
        }
        let evidence = Evidence {
            closed: true,
            lessons,
            words: &words,
            pivots: &pivots,
        };
        assert!(equal::verify(equal::pin(lessons.pin), pair, evidence).is_ok());
    }
}

#[path = "paid_embedding_support/classes.rs"]
mod classes;

#[path = "paid_embedding_support/limits.rs"]
mod limits;
