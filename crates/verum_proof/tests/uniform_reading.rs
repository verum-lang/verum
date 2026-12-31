use Failure::*;
use Obstruction::*;
use verum_proof::uniform_reading::*;

fn row(id: u64, read: &[u128], ok: u128) -> Row<'_> {
    Row {
        source: (id, 0),
        form: 0,
        allowed: u128::MAX
            .checked_shr((128 - read.len()) as u32)
            .unwrap_or(0),
        read,
        ok,
    }
}

fn input<'a>(rows: &'a [Row<'a>]) -> Input<'a> {
    Input {
        scope: "review/one-step/complete-pairs",
        forms: &[10],
        selectors: &[7],
        outcomes: &[0, 1, 2, 3],
        commands: &[(9, 100), (9, 200)],
        rows,
    }
}

fn check(input: Input<'_>, proof: Proof<'_>) -> Result<Outcome, Failure> {
    replay(Goal::Finite(input), &Evidence { input, proof }).map(|c| {
        assert_eq!(c.input(), input);
        c.outcome()
    })
}

const BLOCKED: Result<Outcome, Failure> = Ok(Outcome::Blocked { form: 0 });

#[test]
fn swapped_has_local_decoders_but_no_common_reader() {
    // Rows (address, hidden variant) in Lean's cases4 order. The codes
    // 00, 01, 10, 11 occupy bits 0, 1, 2, 3. An observed 00 has mask 1.
    let rows = [
        row(0, &[4, 1], 1),
        row(1, &[1, 4], 1),
        row(2, &[8, 1], 2),
        row(3, &[1, 8], 2),
    ];
    let task = Input {
        selectors: &[0, 1],
        ..input(&rows)
    };
    for (i, w) in rows.iter().enumerate() {
        let local = i % 2;
        assert!(
            rows.iter()
                .filter(|u| u.read[local] == w.read[local])
                .all(|u| u.ok == w.ok)
        );
    }
    let failures = [
        NoCommand {
            outcome: 0,
            live: 1,
            against: &[3, 1],
        },
        NoCommand {
            outcome: 0,
            live: 0,
            against: &[2, 0],
        },
    ];
    assert_eq!(
        check(
            task,
            Proof::Blocked {
                form: 0,
                reasons: &failures
            }
        ),
        BLOCKED
    );
    for reasons in [
        &failures[..1],
        &[failures[0], failures[0]],
        &[Unavailable(1), failures[1]],
    ] {
        assert_eq!(
            check(task, Proof::Blocked { form: 0, reasons }),
            Err(InvalidObstruction)
        );
    }
    for selector in 0..2 {
        for missing in [None, Some(0), Some(1)] {
            let issue = [missing, None, Some(0), Some(1)];
            let table = [Some(Choice {
                selector,
                issue: &issue,
            })];
            assert_eq!(check(task, Proof::Table(&table)), Err(InvalidTable));
        }
    }
}

#[test]
fn complete_joint_outcomes_and_first_physical_command_are_binding() {
    // The marginals coincide, but parity determines the physical address.
    let rows = [row(0, &[9], 1), row(1, &[6], 2)];
    let task = Input {
        forms: &[10, 20],
        ..input(&rows)
    };
    let chooser = Some(Choice {
        selector: 0,
        issue: &[Some(0), Some(1), Some(1), Some(0)],
    });
    let table = [chooser, None];
    let proof = Proof::Table(&table);
    assert_eq!(check(task, proof), Ok(Outcome::Uniform));
    assert_eq!(
        check(task, Proof::Table(&[chooser, chooser])),
        Err(InvalidTable)
    );
    let mut changed = rows;
    changed[0].source.1 = 1;
    let reversed = [rows[1], rows[0]];
    for offered in [
        Input {
            scope: "different",
            ..task
        },
        Input {
            forms: &[20, 10],
            ..task
        },
        Input {
            outcomes: &[3, 2, 1, 0],
            ..task
        },
        Input {
            commands: &[(9, 100), (9, 201)],
            ..task
        },
        Input {
            commands: &[(9, 200), (9, 100)],
            ..task
        },
        Input {
            rows: &changed,
            ..task
        },
        Input {
            rows: &reversed,
            ..task
        },
        Input {
            rows: &rows[..1],
            ..task
        },
    ] {
        assert_eq!(
            replay(
                Goal::Finite(task),
                &Evidence {
                    input: offered,
                    proof
                }
            )
            .unwrap_err(),
            InputMismatch
        );
    }
    assert_eq!(
        replay(Goal::Universal, &Evidence { input: task, proof }).unwrap_err(),
        Unsupported
    );

    let both = [row(0, &[1], 3)];
    for (issue, expected) in [
        ([Some(0), None, None, None], Ok(Outcome::Uniform)),
        ([Some(1), None, None, None], Err(InvalidTable)),
        ([Some(0), Some(0), None, None], Err(InvalidTable)),
    ] {
        assert_eq!(
            check(
                input(&both),
                Proof::Table(&[Some(Choice {
                    selector: 0,
                    issue: &issue
                })])
            ),
            expected
        );
    }
}

#[test]
fn intersection_of_every_pair_is_not_a_joint_command() {
    let rows = [row(0, &[1], 6), row(1, &[1], 5), row(2, &[1], 3)];
    let task = Input {
        commands: &[(9, 100), (9, 200), (9, 300)],
        ..input(&rows)
    };
    for (i, w) in rows.iter().enumerate() {
        assert!(rows[..i].iter().all(|v| w.ok & v.ok != 0));
    }
    let blocked = |against: &[usize]| {
        check(
            task,
            Proof::Blocked {
                form: 0,
                reasons: &[NoCommand {
                    outcome: 0,
                    live: 0,
                    against,
                }],
            },
        )
    };
    assert_eq!(blocked(&[0, 1, 2]), BLOCKED);
    assert_eq!(blocked(&[0, 1]), Err(InvalidObstruction));
    assert_eq!(blocked(&[0, 2, 1]), Err(InvalidObstruction));
    assert_eq!(blocked(&[0, 1, usize::MAX]), Err(InvalidObstruction));
}

#[test]
fn legality_availability_and_empty_cells_have_different_witnesses() {
    let rows = [
        Row {
            allowed: 1,
            ..row(0, &[1, 1], 1)
        },
        row(1, &[0, 1], 1),
    ];
    let task = Input {
        selectors: &[7, 8],
        ..input(&rows)
    };
    assert_eq!(
        check(
            task,
            Proof::Blocked {
                form: 0,
                reasons: &[Unavailable(1), Forbidden(0)]
            }
        ),
        BLOCKED
    );
    assert_eq!(
        check(
            task,
            Proof::Blocked {
                form: 0,
                reasons: &[Forbidden(1), Unavailable(0)]
            }
        ),
        Err(InvalidObstruction)
    );
    let no_command = [row(0, &[1], 0)];
    let missing = Input {
        commands: &[],
        ..input(&no_command)
    };
    for (outcome, expected) in [(0, BLOCKED), (1, Err(InvalidObstruction))] {
        assert_eq!(
            check(
                missing,
                Proof::Blocked {
                    form: 0,
                    reasons: &[NoCommand {
                        outcome,
                        live: 0,
                        against: &[]
                    }],
                }
            ),
            expected
        );
    }
    assert_eq!(
        check(input(&[]), Proof::Table(&[None])),
        Ok(Outcome::Uniform)
    );
    assert_eq!(
        check(
            input(&[]),
            Proof::Blocked {
                form: 0,
                reasons: &[Forbidden(0)]
            }
        ),
        Err(InvalidObstruction)
    );
}

#[test]
fn checked_indices_and_width() {
    let rows = [row(0, &[16], 1)];
    assert_eq!(
        check(input(&rows), Proof::Table(&[None])),
        Err(InvalidScope)
    );
    let forms = [0; 129];
    assert_eq!(
        check(
            Input {
                forms: &forms,
                ..input(&[])
            },
            Proof::Table(&[])
        ),
        Err(ResourceExhausted)
    );
    let high = [row(0, &[1 << 127], 1)];
    let names: [u64; 128] = std::array::from_fn(|i| i as u64);
    let mut issue = [None; 128];
    issue[127] = Some(0);
    let task = Input {
        outcomes: &names,
        ..input(&high)
    };
    let table = [Some(Choice {
        selector: 0,
        issue: &issue,
    })];
    assert_eq!(check(task, Proof::Table(&table)), Ok(Outcome::Uniform));
    let bad = [Some(Choice {
        selector: usize::MAX,
        issue: &issue,
    })];
    assert_eq!(check(task, Proof::Table(&bad)), Err(InvalidTable));
}

#[test]
fn exact_commands_on_two_rows_agree_with_enumerating_physical_choices() {
    // Two command values coincide but their physical addresses differ.
    // Check all allowed outcomes and admissible commands for both rows.
    let choices = [None, Some(0), Some(1)];
    let mut checked = 0;
    for bits in 0u128..256 {
        let left = [bits & 3];
        let right = [(bits >> 2) & 3];
        let rows = [
            row(0, &left, (bits >> 4) & 3),
            row(1, &right, (bits >> 6) & 3),
        ];
        let task = Input {
            outcomes: &[0, 1],
            ..input(&rows)
        };
        for a in choices {
            for b in choices {
                let issue = [a, b];
                let expected = rows.iter().all(|r| r.read[0] != 0)
                    && issue.iter().enumerate().all(|(o, answer)| {
                        let covers = |r: &Row<'_>| r.read[0] & (1 << o) != 0;
                        if !rows.iter().any(covers) {
                            return answer.is_none();
                        }
                        let first = (0usize..2)
                            .find(|&c| rows.iter().all(|r| !covers(r) || r.ok & (1 << c) != 0));
                        first.is_some() && *answer == first
                    });
                let claims = [Some(Choice {
                    selector: 0,
                    issue: &issue,
                })];
                let got = check(task, Proof::Table(&claims));
                let want = if expected {
                    Ok(Outcome::Uniform)
                } else {
                    Err(InvalidTable)
                };
                assert_eq!(got, want, "bits {bits} and answers {issue:?}");
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 2304);
}
