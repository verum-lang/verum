use verum_proof::admission::MAX_NODES;
use verum_proof::offset_proof::*;

const SEED: Row<'static> = Row {
    owner: "a",
    tokens: &["x", "p", "y", "q", "u", "v"],
    legal: &[0, 2],
};
const MOVED: Row<'static> = Row {
    owner: "b",
    tokens: &["x", "p", "y", "u", "v", "q"],
    legal: &[0, 2],
};
const INPUT: Input<'static> = Input {
    scope: "fixed-replies",
    revision: "1",
    projection: "exact-words/1",
    rows: &[SEED, MOVED],
    width: 1,
    rules: [
        Rule {
            anchor: Anchor::Token("p"),
            offset: -1,
        },
        Rule {
            anchor: Anchor::Token("q"),
            offset: -3,
        },
    ],
};
const MOVED_CLAIM: Outcome = Outcome::Different {
    row: 1,
    starts: [0, 2],
};
const WITNESS: Evidence<'static> = Evidence {
    input: INPUT,
    sites: &[[0, 0], [0, 2]],
    claim: MOVED_CLAIM,
};

fn check(input: Input<'_>, sites: &[[usize; 2]], claim: Outcome) -> Result<Outcome, Failure> {
    let evidence = Evidence {
        input,
        sites,
        claim,
    };
    replay(Goal::Finite(input), &evidence).map(|c| c.outcome())
}

#[test]
fn two_owners_and_unchanged_gap() {
    let original = Input {
        rows: &[SEED, Row { owner: "b", ..SEED }],
        ..INPUT
    };
    assert_eq!(
        check(original, &[[0, 0], [0, 0]], Outcome::Same),
        Ok(Outcome::Same)
    );
    let checked = replay(Goal::Finite(INPUT), &WITNESS).unwrap();
    assert_eq!(checked.input(), INPUT);
    assert_eq!(checked.outcome(), MOVED_CLAIM);
    // Shifting both landmarks preserves a nonzero signed gap.
    let shifted = Row {
        owner: "a",
        tokens: &["z", "x", "p", "y", "q"],
        legal: &[1],
    };
    let rows = [SEED, shifted, SEED];
    let input = Input {
        rows: &rows,
        ..INPUT
    };
    assert_eq!(
        check(input, &[[0, 0], [1, 1], [0, 0]], Outcome::Same),
        Ok(Outcome::Same)
    );
    let reversed = Input {
        rules: [INPUT.rules[1], INPUT.rules[0]],
        ..input
    };
    assert_eq!(
        check(reversed, &[[0, 0], [1, 1], [0, 0]], Outcome::Same),
        Ok(Outcome::Same)
    );
}

#[test]
fn repeated_words_have_distinct_addresses_even_if_both_miss_the_answer() {
    let input = Input {
        rows: &[Row {
            owner: "one",
            tokens: &["Mat", "says", "Moe", "called", "Mat", "at", "noon"],
            legal: &[0, 2, 4],
        }],
        rules: [
            Rule {
                anchor: Anchor::Start,
                offset: 0,
            },
            Rule {
                anchor: Anchor::End,
                offset: -3,
            },
        ],
        ..INPUT
    };
    let claim = Outcome::Different {
        row: 0,
        starts: [0, 4],
    };
    assert_eq!(check(input, &[[0, 4]], claim), Ok(claim));
    assert_eq!(
        check(input, &[[0, 4]], Outcome::Same),
        Err(Failure::WrongOutcome)
    );
    assert_eq!(
        check(input, &[[0, 0]], Outcome::Same),
        Err(Failure::InvalidSites)
    );
    let evidence = Evidence {
        input,
        sites: &[[0, 4]],
        claim,
    };
    for goal in [Goal::ExternalAnswer, Goal::AllRows, Goal::SourceProjection] {
        assert_eq!(replay(goal, &evidence), Err(Failure::Unsupported));
    }
}

#[test]
fn exact_goal_includes_scope_projection_order_and_even_unused_sites() {
    let goal = Goal::Finite(INPUT);
    let changes = [
        Input {
            scope: "other",
            ..INPUT
        },
        Input {
            revision: "2",
            ..INPUT
        },
        Input {
            projection: "case-folded",
            ..INPUT
        },
        Input { width: 2, ..INPUT },
        Input {
            rows: &[MOVED, SEED],
            ..INPUT
        },
        Input {
            rows: &[SEED],
            ..INPUT
        },
        Input {
            rows: &[Row { owner: "b", ..SEED }, MOVED],
            ..INPUT
        },
        Input {
            rows: &[
                Row {
                    legal: &[0],
                    ..SEED
                },
                MOVED,
            ],
            ..INPUT
        },
        Input {
            rows: &[
                Row {
                    tokens: &["x", "p", "y", "q"],
                    ..SEED
                },
                MOVED,
            ],
            ..INPUT
        },
        Input {
            rules: [
                Rule {
                    offset: 1,
                    ..INPUT.rules[0]
                },
                INPUT.rules[1],
            ],
            ..INPUT
        },
    ];
    for input in changes {
        assert_eq!(
            replay(goal, &Evidence { input, ..WITNESS }),
            Err(Failure::InputMismatch)
        );
    }
}

#[test]
fn each_execution_is_bound_to_its_row_and_rule() {
    for sites in [
        &[[0, 0]][..],
        &[[0, 0], [0, 2], [0, 2]],
        &[[0, 2], [0, 0]],
        &[[0, 0], [2, 0]],
        &[[2, 2], [0, 2]],
    ] {
        assert_eq!(check(INPUT, sites, MOVED_CLAIM), Err(Failure::InvalidSites));
    }
    let wrong = Outcome::Different {
        row: 0,
        starts: [0, 2],
    };
    assert_eq!(
        check(INPUT, WITNESS.sites, wrong),
        Err(Failure::WrongOutcome)
    );
    let both = Input {
        rows: &[MOVED, MOVED],
        ..INPUT
    };
    assert_eq!(
        check(both, &[[0, 2], [0, 2]], MOVED_CLAIM),
        Err(Failure::WrongOutcome)
    );
}

#[test]
fn no_counterexample_from_partial_execution_or_cross_row_landmarks() {
    let missing_q = Row {
        tokens: &["x", "p", "y", "u"],
        ..SEED
    };
    let missing_p = Row {
        tokens: &["x", "u", "y", "q"],
        ..SEED
    };
    let duplicate = Row {
        tokens: &["x", "p", "y", "q", "q"],
        ..SEED
    };
    let claim = Outcome::Different {
        row: 0,
        starts: [0, 2],
    };
    for bad in [
        missing_q,
        missing_p,
        duplicate,
        Row {
            legal: &[0],
            ..MOVED
        },
    ] {
        let rows = [MOVED, bad];
        let input = Input {
            rows: &rows,
            ..INPUT
        };
        assert_eq!(
            check(input, &[[0, 2], [0, 0]], claim),
            Err(Failure::Unsupported)
        );
    }
    let rows = [missing_p, missing_q];
    let input = Input {
        rows: &rows,
        ..INPUT
    };
    assert_eq!(
        check(input, &[[0, 0], [0, 0]], Outcome::Same),
        Err(Failure::Unsupported)
    );
}

#[test]
fn bounds_legality_and_no_vacuous_success() {
    let unsupported = [
        Input { rows: &[], ..INPUT },
        Input { width: 0, ..INPUT },
        Input {
            width: usize::MAX,
            ..INPUT
        },
        Input { width: 5, ..INPUT },
        Input {
            rows: &[Row {
                legal: &[2],
                ..SEED
            }],
            ..INPUT
        },
        Input {
            rows: &[Row {
                legal: &[0, 6],
                ..SEED
            }],
            ..INPUT
        },
        Input {
            rows: &[Row {
                legal: &[0, 0],
                ..SEED
            }],
            ..INPUT
        },
        Input {
            rules: [
                Rule {
                    offset: i64::MAX,
                    ..INPUT.rules[0]
                },
                Rule {
                    offset: i64::MIN,
                    ..INPUT.rules[1]
                },
            ],
            ..INPUT
        },
        // The signed gap is still correct, but both starts equal -1.
        Input {
            rows: &[SEED],
            rules: [
                Rule {
                    offset: -2,
                    ..INPUT.rules[0]
                },
                Rule {
                    offset: -4,
                    ..INPUT.rules[1]
                },
            ],
            ..INPUT
        },
    ];
    for input in unsupported {
        assert_eq!(check(input, &[], Outcome::Same), Err(Failure::Unsupported));
    }
    let wide = Input { width: 4, ..INPUT };
    assert_eq!(check(wide, WITNESS.sites, MOVED_CLAIM), Ok(MOVED_CLAIM));
}

#[test]
fn admission_limits_apply_to_both_tables_and_all_sites() {
    static TOKENS: [&str; MAX_NODES] = ["x"; MAX_NODES];
    let big = Input {
        rows: &[Row {
            tokens: &TOKENS,
            ..SEED
        }],
        ..INPUT
    };
    assert_eq!(
        replay(Goal::Finite(big), &WITNESS),
        Err(Failure::ResourceExhausted)
    );
    assert_eq!(
        replay(
            Goal::Finite(INPUT),
            &Evidence {
                input: big,
                ..WITNESS
            }
        ),
        Err(Failure::ResourceExhausted)
    );
    static SITES: [[usize; 2]; MAX_NODES] = [[0, 0]; MAX_NODES];
    assert_eq!(
        check(INPUT, &SITES, MOVED_CLAIM),
        Err(Failure::ResourceExhausted)
    );
}
