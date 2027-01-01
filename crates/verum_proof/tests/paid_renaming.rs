use verum_proof::{
    paid_provenance::renaming::{
        Atom::{Literal as L, Variable as V},
        Confirmed, Evidence, Failure,
        Failure::*,
        Lesson, Pair, Program, Record,
        Record::{Contact, Copy, Row},
        Scene, Trial, freeze, verify,
    },
    paid_suffix::Span,
};

const fn s(start: usize, end: usize) -> Span {
    Span { start, end }
}
const fn row(window: usize, row: usize, start: usize, end: usize) -> Record<'static> {
    Row {
        window,
        row,
        event: s(start, end),
    }
}
const fn hit(slot: usize, query: usize, anchor: usize, n: usize) -> Record<'static> {
    Contact {
        slot,
        query: s(query, query + n),
        anchor: s(anchor, anchor + n),
    }
}
const fn word(q: usize, a: usize, start: usize, value: &'static str) -> Record<'static> {
    Copy {
        program: "relative",
        slot: 2,
        query: s(q, q + 3),
        anchor: s(a, a + 3),
        source: s(start, start + 1),
        value,
    }
}
const PROGRAMS: &[Program<'static>] = &[Program {
    id: "relative",
    rule_json: r#"{"pivot":0,"width":1,"offset":-2,"via":null}"#,
}];
const PAIR: Pair<'static> = Pair {
    lessons: [
        Lesson {
            owner: "a",
            text: "A tags box. Who tags box? A.",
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
    programs: PROGRAMS,
};
const TRIAL: Trial<'static> = Trial {
    target: Scene {
        owner: "g",
        facts: "C tags bag.",
        question: "Who tags bag?",
        mask: &[1, 2],
    },
    control: Scene {
        owner: "c",
        facts: "D lifts mug.",
        question: "Who tags mug?",
        mask: &[2],
    },
};
const SEEDS: [Record<'static>; 7] = [
    row(0, 0, 0, 10),
    hit(1, 16, 2, 4),
    hit(2, 21, 7, 3),
    word(21, 7, 0, "a"),
    row(1, 0, 0, 11),
    hit(2, 22, 8, 3),
    word(22, 8, 0, "b"),
];
const SCENES: [Record<'static>; 7] = [
    row(2, 0, 0, 10),
    hit(1, 4, 2, 4),
    hit(2, 9, 7, 3),
    word(9, 7, 0, "c"),
    row(3, 0, 0, 11),
    hit(2, 9, 8, 3),
    word(9, 8, 0, "d"),
];

fn packet<'a>(pin: [u8; 32], records: &'a [Record<'a>]) -> Evidence<'a> {
    Evidence {
        pin,
        closed: true,
        records,
    }
}
fn attempt<'a>(
    pair: Pair<'_>,
    seeds: &[Record<'_>],
    trial: Trial<'a>,
    uses: &[Record<'_>],
) -> Result<Confirmed<'a>, Failure> {
    let pin = pair.pin()?;
    let frozen = freeze(pair, pin, packet(pin, seeds))?;
    let after = trial.pin(pin)?;
    verify(&frozen, trial, after, packet(after, uses))?.observe("c", " D.")
}

#[test]
fn seed_registration_is_independent_of_the_scene_and_control() {
    let expected = Ok(Confirmed {
        source: s(0, 1),
        word: "C",
    });
    assert_eq!(attempt(PAIR, &SEEDS, TRIAL, &SCENES), expected);
    let reversed = Pair {
        lessons: [PAIR.lessons[1], PAIR.lessons[0]],
        ..PAIR
    };
    let flipped = [
        row(0, 0, 0, 11),
        SEEDS[5],
        SEEDS[6],
        row(1, 0, 0, 10),
        SEEDS[1],
        SEEDS[2],
        SEEDS[3],
    ];
    assert_eq!(attempt(reversed, &flipped, TRIAL, &SCENES), expected);
    let pin = PAIR.pin().unwrap();
    let after = TRIAL.pin(pin).unwrap();
    let learned = freeze(PAIR, pin, packet(pin, &SEEDS)).unwrap();
    assert!(matches!(
        freeze(reversed, pin, packet(pin, &flipped)),
        Err(Approval)
    ));
    let changed = Trial {
        target: Scene {
            facts: "c tags bag.",
            ..TRIAL.target
        },
        ..TRIAL
    };
    assert!(matches!(
        verify(&learned, changed, after, packet(after, &SCENES)),
        Err(Approval)
    ));
    assert!(matches!(
        verify(
            &learned,
            TRIAL,
            after,
            Evidence {
                closed: false,
                ..packet(after, &SCENES)
            }
        ),
        Err(Open)
    ));
    for (owner, reply) in [("c", " X."), ("g", " D.")] {
        let ready = verify(&learned, TRIAL, after, packet(after, &SCENES)).unwrap();
        assert_eq!(ready.observe(owner, reply), Err(ControlMismatch));
    }
    assert_eq!(attempt(PAIR, &SEEDS, TRIAL, &SCENES[..6]), Err(Missing(6)));
    let mut bad = SCENES;
    bad[2] = hit(2, 9, 6, 3);
    assert_eq!(attempt(PAIR, &SEEDS, TRIAL, &bad), Err(Mismatch(2)));
}

#[test]
fn projection_cannot_remove_a_second_row_or_merge_equal_answers() {
    for (facts, key, reason) in [
        ("C tags bag. D lifts bag.", "d", ConflictingText(2)),
        ("C tags bag. C lifts bag.", "c", CompetingAddresses(2)),
    ] {
        let trial = Trial {
            target: Scene {
                facts,
                ..TRIAL.target
            },
            ..TRIAL
        };
        let mut all = [
            SCENES[0],
            SCENES[1],
            SCENES[2],
            SCENES[3],
            row(2, 1, 12, 23),
            hit(2, 9, 20, 3),
            word(9, 20, 12, key),
            SCENES[4],
            SCENES[5],
            SCENES[6],
        ];
        assert_eq!(attempt(PAIR, &SEEDS, trial, &all), Err(reason));
        assert_eq!(attempt(PAIR, &SEEDS, trial, &SCENES), Err(Mismatch(4)));
        assert_eq!(attempt(PAIR, &SEEDS, trial, &all[..7]), Err(Missing(7)));
        all[6] = word(9, 20, 0, key);
        assert_eq!(attempt(PAIR, &SEEDS, trial, &all), Err(Mismatch(6)));
    }
    let split = Trial {
        target: Scene {
            facts: "C lifts bag. K tags crate.",
            ..TRIAL.target
        },
        ..TRIAL
    };
    let all = [
        row(2, 0, 0, 11),
        hit(2, 9, 8, 3),
        word(9, 8, 0, "c"),
        row(2, 1, 13, 25),
        hit(1, 4, 15, 4),
        SCENES[4],
        SCENES[5],
        SCENES[6],
    ];
    assert_eq!(attempt(PAIR, &SEEDS, split, &all), Err(Split(2)));
}

#[test]
fn a_fully_pinned_but_false_pattern_or_contact_mask_is_not_evidence() {
    let wrong = Pair {
        pattern: &[L("who"), V(1), V(2)],
        ..PAIR
    };
    assert_eq!(attempt(wrong, &SEEDS, TRIAL, &SCENES), Err(Pattern(1)));
    let mut false_mask = TRIAL;
    false_mask.target.mask = &[2];
    assert_eq!(attempt(PAIR, &SEEDS, false_mask, &SCENES), Err(Mask(2)));
    let changed = Trial {
        target: Scene {
            question: "Who goes bag?",
            mask: &[2],
            ..TRIAL.target
        },
        ..TRIAL
    };
    assert_eq!(attempt(PAIR, &SEEDS, changed, &SCENES), Err(Pattern(1)));
    let mut competing = PAIR;
    competing.lessons[0].text = "A tags box. K lifts box. Who tags box? A.";
    let all = [
        row(0, 0, 0, 10),
        hit(1, 29, 2, 4),
        hit(2, 34, 7, 3),
        word(34, 7, 0, "a"),
        row(0, 1, 12, 23),
        hit(2, 34, 20, 3),
        word(34, 20, 12, "k"),
        SEEDS[4],
        SEEDS[5],
        SEEDS[6],
    ];
    assert_eq!(
        attempt(competing, &all, TRIAL, &SCENES),
        Err(AmbiguousLesson(0))
    );
}

#[test]
fn constant_contact_cannot_conceal_a_row_or_be_declared_as_changed() {
    let p = Pair {
        lessons: [
            Lesson {
                owner: "a",
                text: "old A tags pen box. Who tags pen box? A.",
                mask: &[1, 2, 3],
            },
            Lesson {
                owner: "b",
                text: "old B lifts toy box. Who tags toy box? B.",
                mask: &[2, 3],
            },
        ],
        slots: &[2, 3],
        pattern: &[L("who"), L("tags"), V(2), L("box")],
        programs: PROGRAMS,
    };
    let seeds = [
        row(0, 0, 0, 18),
        hit(1, 24, 6, 4),
        hit(2, 29, 11, 3),
        hit(3, 33, 15, 3),
        word(29, 11, 4, "a"),
        row(1, 0, 0, 19),
        hit(2, 30, 12, 3),
        hit(3, 34, 16, 3),
        word(30, 12, 4, "b"),
    ];
    let trial = Trial {
        target: Scene {
            owner: "g",
            facts: "old C tags sky box. old D tags sky rope.",
            question: "Who tags sky box?",
            mask: &[1, 2, 3],
        },
        control: Scene {
            owner: "c",
            facts: "old D lifts mug box.",
            question: "Who tags mug box?",
            mask: &[2, 3],
        },
    };
    let all = [
        row(2, 0, 0, 18),
        hit(1, 4, 6, 4),
        hit(2, 9, 11, 3),
        hit(3, 13, 15, 3),
        word(9, 11, 4, "c"),
        row(2, 1, 20, 39),
        hit(1, 4, 26, 4),
        hit(2, 9, 31, 3),
        word(9, 31, 24, "d"),
        row(3, 0, 0, 19),
        hit(2, 9, 12, 3),
        hit(3, 13, 16, 3),
        word(9, 12, 4, "d"),
    ];
    assert_eq!(
        attempt(p, &seeds, trial, &all),
        Err(UnverifiedContact {
            window: 2,
            row: 1,
            omitted: s(13, 16),
            seeds: [s(33, 36), s(34, 37)],
            query: s(9, 12),
            anchor: s(31, 34),
            source: s(24, 25)
        })
    );
    assert_eq!(attempt(p, &seeds, trial, &all[..5]), Err(Missing(5)));
    let forged = Pair {
        pattern: &[L("who"), L("tags"), V(2), V(3)],
        ..p
    };
    assert_eq!(attempt(forged, &seeds, trial, &all), Err(Pattern(3)));
    let bad = Trial {
        target: Scene {
            facts: "old C tags sky rope.",
            question: "Who tags sky rope?",
            ..trial.target
        },
        ..trial
    };
    assert_eq!(attempt(p, &seeds, bad, &all), Err(Pattern(3)));
    let okay = Trial {
        target: Scene {
            facts: "old C tags sky box. old D tags sea box.",
            ..trial.target
        },
        ..trial
    };
    let good = [
        all[0],
        all[1],
        all[2],
        all[3],
        all[4],
        row(2, 1, 20, 38),
        all[6],
        hit(3, 13, 35, 3),
        all[9],
        all[10],
        all[11],
        all[12],
    ];
    assert_eq!(
        attempt(p, &seeds, okay, &good),
        Ok(Confirmed {
            source: s(4, 5),
            word: "C"
        })
    );
}

#[test]
fn equalizing_two_distinct_variables_is_not_a_rename() {
    let pair = Pair {
        lessons: [
            Lesson {
                owner: "a",
                text: "A tags one two. Who tags one two? A.",
                mask: &[1, 2, 3],
            },
            Lesson {
                owner: "b",
                text: "B lifts red six. Who tags red six? B.",
                mask: &[2, 3],
            },
        ],
        slots: &[2, 3],
        pattern: &[L("who"), L("tags"), V(2), V(3)],
        programs: PROGRAMS,
    };
    let lessons = [
        row(0, 0, 0, 14),
        hit(1, 20, 2, 4),
        hit(2, 25, 7, 3),
        hit(3, 29, 11, 3),
        word(25, 7, 0, "a"),
        row(1, 0, 0, 15),
        hit(2, 26, 8, 3),
        hit(3, 30, 12, 3),
        word(26, 8, 0, "b"),
    ];
    let trial = Trial {
        target: Scene {
            owner: "g",
            facts: "C tags sun sun.",
            question: "Who tags sun sun?",
            mask: &[1, 2, 3],
        },
        control: Scene {
            owner: "c",
            facts: "D lifts mug sky.",
            question: "Who tags mug sky?",
            mask: &[2, 3],
        },
    };
    assert_eq!(attempt(pair, &lessons, trial, &[]), Err(Equality(3)));
}

#[test]
fn repeated_literal_reports_the_first_unsatisfied_occurrence() {
    let p = Pair {
        lessons: [
            Lesson {
                owner: "a",
                text: "A tags pen box box. Who tags pen box box? A.",
                mask: &[1, 2, 3, 4],
            },
            Lesson {
                owner: "b",
                text: "B lifts toy box box. Who tags toy box box? B.",
                mask: &[2, 3, 4],
            },
        ],
        slots: &[2, 3, 4],
        pattern: &[L("who"), L("tags"), V(2), L("box"), L("box")],
        programs: PROGRAMS,
    };
    let seeds = [
        row(0, 0, 0, 18),
        hit(1, 24, 2, 4),
        hit(2, 29, 7, 3),
        hit(3, 33, 11, 3),
        hit(3, 33, 15, 3),
        hit(4, 37, 11, 3),
        hit(4, 37, 15, 3),
        word(29, 7, 0, "a"),
        row(1, 0, 0, 19),
        hit(2, 30, 8, 3),
        hit(3, 34, 12, 3),
        hit(3, 34, 16, 3),
        hit(4, 38, 12, 3),
        hit(4, 38, 16, 3),
        word(30, 8, 0, "b"),
    ];
    let trial = Trial {
        target: Scene {
            owner: "g",
            facts: "C tags sky box box. D tags sky box.",
            question: "Who tags sky box box?",
            mask: &[1, 2, 3, 4],
        },
        control: Scene {
            owner: "c",
            facts: "D lifts mug box box.",
            question: "Who tags mug box box?",
            mask: &[2, 3, 4],
        },
    };
    let records = [
        row(2, 0, 0, 18),
        hit(1, 4, 2, 4),
        hit(2, 9, 7, 3),
        hit(3, 13, 11, 3),
        hit(3, 13, 15, 3),
        hit(4, 17, 11, 3),
        hit(4, 17, 15, 3),
        word(9, 7, 0, "c"),
        row(2, 1, 20, 34),
        hit(1, 4, 22, 4),
        hit(2, 9, 27, 3),
        hit(3, 13, 31, 3),
        hit(4, 17, 31, 3),
        word(9, 27, 20, "d"),
        row(3, 0, 0, 19),
        hit(2, 9, 8, 3),
        hit(3, 13, 12, 3),
        hit(3, 13, 16, 3),
        hit(4, 17, 12, 3),
        hit(4, 17, 16, 3),
        word(9, 8, 0, "d"),
    ];
    assert_eq!(
        attempt(p, &seeds, trial, &records),
        Err(UnverifiedContact {
            window: 2,
            row: 1,
            omitted: s(17, 20),
            seeds: [s(37, 40), s(38, 41)],
            query: s(9, 12),
            anchor: s(27, 30),
            source: s(20, 21)
        })
    );
}

#[test]
fn two_anchors_in_a_row_retain_both_physical_copies() {
    let trial = Trial {
        target: Scene {
            facts: "C tags bag C lifts bag.",
            ..TRIAL.target
        },
        ..TRIAL
    };
    let mut all = [
        row(2, 0, 0, 22),
        SCENES[1],
        SCENES[2],
        hit(2, 9, 19, 3),
        SCENES[3],
        word(9, 19, 11, "c"),
        SCENES[4],
        SCENES[5],
        SCENES[6],
    ];
    assert_eq!(
        attempt(PAIR, &SEEDS, trial, &all),
        Err(CompetingAddresses(2))
    );
    assert_eq!(attempt(PAIR, &SEEDS, trial, &all[..5]), Err(Missing(5)));
    all[5] = word(9, 19, 0, "c");
    assert_eq!(attempt(PAIR, &SEEDS, trial, &all), Err(Mismatch(5)));
}

#[test]
fn externally_framed_pair_and_trial_pins() {
    let check = |p: Pair<'_>, t: Trial<'_>, expected_pair: &str, expected_trial: &str| {
        let root = p.pin().unwrap();
        assert_eq!(blake3::Hash::from(root).to_hex().as_str(), expected_pair);
        assert_eq!(
            blake3::Hash::from(t.pin(root).unwrap()).to_hex().as_str(),
            expected_trial
        );
    };

    check(
        PAIR,
        TRIAL,
        "52747b050f18c76328cfe249c61eb7289e79cd1a01320e3d07e6767cbeb3aa18",
        "f38cb5be09ce75e03bda65995f15a037d9218f73a80a00248433eb572c452dd7",
    );
    let mut p = PAIR;
    p.lessons[0].owner = "x";
    check(
        p,
        TRIAL,
        "32c1033bfdb8d78ae11389f2bab3e27059e3400ff262fc36daacebf2c1735fc8",
        "553d36653735af3d7d667be82bc8f3018d8e7dee2bfc1f2fd6cda32c198a5bca",
    );
    let mut p = PAIR;
    p.lessons[0].mask = &[2];
    check(
        p,
        TRIAL,
        "b8b3e9b457845d4cc1ee016465dd3f809e2f639876c01252535743650fcf8a62",
        "623f6f1a0b1392c0499eeb58635826b8038d5fd68a456057ff74fce79678a50d",
    );
    let mut p = PAIR;
    p.pattern = &[L("who"), L("goes"), V(2)];
    check(
        p,
        TRIAL,
        "5f0213a80a8f66ff3898754abecbf2af322634e70e984bd799878c7c8358f905",
        "7fa96879547b7a6b1d4e313c6eb1f9e35e5e6da69d56386309ad4c74e886a6fa",
    );
    let mut t = TRIAL;
    t.target.owner = "x";
    check(
        PAIR,
        t,
        "52747b050f18c76328cfe249c61eb7289e79cd1a01320e3d07e6767cbeb3aa18",
        "db325697fce3439e77836ea641b6cb50e7e96d1c36bc596d6afe04341a681367",
    );
    let mut t = TRIAL;
    t.target.question = "Who goes bag?";
    check(
        PAIR,
        t,
        "52747b050f18c76328cfe249c61eb7289e79cd1a01320e3d07e6767cbeb3aa18",
        "025b618ceb82318a1e4ab1c703d11e9849ae2bc0789cbb3e2d48c8c60ae90aba",
    );
    let mut t = TRIAL;
    t.target.mask = &[2];
    check(
        PAIR,
        t,
        "52747b050f18c76328cfe249c61eb7289e79cd1a01320e3d07e6767cbeb3aa18",
        "45552eb4f310f5e6b6744d452f2ce9bd397cfffdf01976063d91a3e06c5daeb6",
    );
}
