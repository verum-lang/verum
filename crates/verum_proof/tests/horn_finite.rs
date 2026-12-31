//! The two support rows require both M and N. Only the three control
//! rows forbid conflict. A reached conflict on a support row is intentional.
use verum_proof::{
    admission::{MAX_BYTES, MAX_NODES},
    horn_finite::{Failure::*, Outcome::*, *},
};

const A: usize = 0;
const B: usize = 1;
const C: usize = 2;
const X: usize = 3;
const W: usize = 4;
const M: usize = 5;
const N: usize = 6;
const BAD: usize = 7;
const RULES: [Rule<'static>; 3] = [
    Rule {
        label: "left",
        body: &[A, B],
        head: M,
    },
    Rule {
        label: "right",
        body: &[C],
        head: N,
    },
    Rule {
        label: "alarm",
        body: &[M, N],
        head: BAD,
    },
];
const BASE: Input<'static> = Input {
    source_manifest_sha256: [41; 32],
    revision: "review-1",
    atoms: &["a", "b", "c", "x", "w", "M", "N", "conflict"],
    roots: &[A, C],
    rules: &RULES,
    target: BAD,
};

const fn root(atom: usize) -> Step {
    Step { atom, rule: None }
}
const fn via(atom: usize, rule: usize) -> Step {
    Step {
        atom,
        rule: Some(rule),
    }
}
const POS: [Option<usize>; 3] = [None; 3];
const SECOND_MISSING: [Option<usize>; 3] = [Some(1), None, Some(0)];
const FIRST_MISSING: [Option<usize>; 3] = [Some(0), None, Some(0)];
const NO_C: [Option<usize>; 3] = [None, Some(0), Some(1)];
const AC: Evidence<'static> = Evidence {
    input: BASE,
    trace: &[root(A), root(C), via(N, 1)],
    blocked: &SECOND_MISSING,
};

#[test]
fn both_supports_and_three_controls_under_each_reviewed_guard() {
    for (left, ac, bc) in [
        (&[A, B][..], SECOND_MISSING, FIRST_MISSING),
        (&[A][..], POS, FIRST_MISSING),
        (&[B][..], FIRST_MISSING, POS),
    ] {
        let rules = [
            Rule {
                body: left,
                ..RULES[0]
            },
            RULES[1],
            RULES[2],
        ];
        for (roots, blocked) in [
            (&[A, B][..], NO_C),
            (&[A, C][..], ac),
            (&[B, C][..], bc),
            (&[A, B, C, X][..], POS),
            (&[A, B, C, W][..], POS),
        ] {
            let input = Input {
                rules: &rules,
                roots,
                ..BASE
            };
            let fixed = approve(input).unwrap();
            let mut trace: Vec<_> = roots.iter().copied().map(root).collect();
            for (rule, atom) in [M, N, BAD].into_iter().enumerate() {
                if blocked[rule].is_none() {
                    trace.push(via(atom, rule));
                }
            }
            let receipt = fixed
                .replay(&Evidence {
                    input,
                    trace: &trace,
                    blocked: &blocked,
                })
                .unwrap();
            assert_eq!(receipt.input(), input);
            assert_eq!(
                receipt.outcome(),
                if blocked == POS { Reached } else { Absent }
            );
            assert_eq!(receipt.contains(M), Some(blocked[0].is_none()));
            assert_eq!(receipt.contains(N), Some(blocked[1].is_none()));
            assert_eq!(receipt.contains(X), Some(roots.contains(&X)));
            assert_eq!(receipt.contains(W), Some(roots.contains(&W)));
            assert_eq!(receipt.contains(usize::MAX), None);
        }
    }
}

#[test]
fn reheader_cannot_supply_a_missing_premise_or_hide_an_enabled_rule() {
    let left = [
        Rule {
            body: &[A],
            ..RULES[0]
        },
        RULES[1],
        RULES[2],
    ];
    let weak = Input {
        rules: &left,
        ..BASE
    };
    let alarm = Evidence {
        input: weak,
        trace: &[root(A), root(C), via(M, 0), via(N, 1), via(BAD, 2)],
        blocked: &POS,
    };
    let full = approve(BASE).unwrap();
    let relaxed = approve(weak).unwrap();
    assert_eq!(relaxed.replay(&alarm).unwrap().outcome(), Reached);
    assert_eq!(full.replay(&AC).unwrap().outcome(), Absent);
    assert_eq!(full.replay(&alarm), Err(InputMismatch));
    assert_eq!(
        full.replay(&Evidence {
            input: BASE,
            ..alarm
        }),
        Err(MissingSupport {
            step: 2,
            premise: 1
        })
    );
    assert_eq!(
        relaxed.replay(&Evidence { input: weak, ..AC }),
        Err(InvalidBlocker { rule: 0 })
    );
    assert_eq!(
        full.replay(&Evidence {
            blocked: &FIRST_MISSING,
            ..AC
        }),
        Err(InvalidBlocker { rule: 0 })
    );
    assert_eq!(
        full.replay(&Evidence {
            blocked: &SECOND_MISSING[..2],
            ..AC
        }),
        Err(WrongCoverage)
    );
    // Same closures, inputs and names but a different order of premise slots.
    let swapped = [
        Rule {
            body: &[B, A],
            ..RULES[0]
        },
        RULES[1],
        RULES[2],
    ];
    for input in [
        Input {
            rules: &swapped,
            ..BASE
        },
        Input {
            revision: "review-2",
            ..BASE
        },
        Input {
            source_manifest_sha256: [42; 32],
            ..BASE
        },
        Input { target: N, ..BASE },
        Input {
            roots: &[C, A],
            ..BASE
        },
    ] {
        assert_eq!(full.replay(&Evidence { input, ..AC }), Err(InputMismatch));
    }
}

#[test]
fn equal_conclusions_do_not_transfer_root_authority() {
    for (first, second, witness) in [
        (&[A, C][..], &[B, C][..], AC),
        (
            &[A, B, C, X][..],
            &[A, B, C, W][..],
            Evidence {
                input: BASE,
                trace: &[
                    root(A),
                    root(B),
                    root(C),
                    root(X),
                    via(N, 1),
                    via(M, 0),
                    via(BAD, 2),
                ],
                blocked: &POS,
            },
        ),
    ] {
        let old = Evidence {
            input: Input {
                roots: first,
                ..BASE
            },
            ..witness
        };
        approve(old.input).unwrap().replay(&old).unwrap();
        let input = Input {
            roots: second,
            ..BASE
        };
        let current = approve(input).unwrap();
        assert_eq!(current.replay(&old), Err(InputMismatch));
        assert!(matches!(
            current.replay(&Evidence { input, ..old }),
            Err(InvalidStep { .. })
        ));
    }
    assert_eq!(
        approve(BASE).unwrap().replay(&Evidence {
            trace: &AC.trace[1..],
            ..AC
        }),
        Err(MissingRoot { atom: A })
    );
}

#[test]
fn closure_is_universal_over_alternatives_and_cycles_cannot_start_themselves() {
    let rules = [
        Rule {
            label: "m",
            body: &[N],
            head: M,
        },
        Rule {
            label: "n",
            body: &[M],
            head: N,
        },
        Rule {
            label: "also_m",
            body: &[A],
            head: M,
        },
    ];
    let input = Input {
        roots: &[],
        rules: &rules,
        target: N,
        ..BASE
    };
    let empty = Evidence {
        input,
        trace: &[],
        blocked: &[Some(0); 3],
    };
    let cycle = approve(input).unwrap();
    assert_eq!(cycle.replay(&empty).unwrap().outcome(), Absent);
    assert_eq!(
        cycle.replay(&Evidence {
            trace: &[via(M, 0), via(N, 1)],
            blocked: &POS,
            ..empty
        }),
        Err(MissingSupport {
            step: 0,
            premise: 0
        })
    );
    let seeded = Input {
        roots: &[A],
        ..input
    };
    let fixed = approve(seeded).unwrap();
    assert_eq!(
        fixed.replay(&Evidence {
            input: seeded,
            trace: &[root(A)],
            ..empty
        }),
        Err(InvalidBlocker { rule: 2 })
    );
    let supported = Evidence {
        input: seeded,
        trace: &[root(A), via(M, 2), via(N, 1)],
        blocked: &POS,
    };
    assert_eq!(fixed.replay(&supported).unwrap().outcome(), Reached);
    let fact = [Rule {
        label: "fact",
        body: &[],
        head: N,
    }];
    let unconditional = Input {
        rules: &fact,
        ..input
    };
    let approved = approve(unconditional).unwrap();
    assert_eq!(
        approved.replay(&Evidence {
            input: unconditional,
            trace: &[],
            blocked: &[Some(0)]
        }),
        Err(InvalidBlocker { rule: 0 })
    );
    assert_eq!(
        approved
            .replay(&Evidence {
                input: unconditional,
                trace: &[via(N, 0)],
                blocked: &[None]
            })
            .unwrap()
            .outcome(),
        Reached
    );
}

#[test]
fn bounded_inventory_before_equality_and_exact_structural_budget() {
    let fixed = approve(BASE).unwrap();
    // Query + atoms + roots + rules + all body slots + trace + blockers.
    let cost = 1 + 8 + 2 + 3 + 5 + 3 + 3;
    assert!(fixed.replay_with_limit(&AC, cost).is_ok());
    assert_eq!(
        fixed.replay_with_limit(&AC, cost - 1),
        Err(ResourceExhausted)
    );
    let long = "x".repeat(MAX_BYTES);
    let many = vec![A; MAX_NODES];
    let huge = [Rule {
        body: &many,
        ..RULES[0]
    }];
    for input in [
        Input {
            rules: &huge,
            ..BASE
        },
        Input {
            revision: &long,
            ..BASE
        },
    ] {
        assert_eq!(approve(input).unwrap_err(), ResourceExhausted);
        assert_eq!(
            fixed.replay(&Evidence { input, ..AC }),
            Err(ResourceExhausted)
        );
    }
    let dup = [Rule {
        body: &[A, A],
        ..RULES[0]
    }];
    let duplicated = [RULES[0], RULES[0]];
    let dangling = [Rule {
        head: usize::MAX,
        ..RULES[0]
    }];
    for input in [
        Input {
            rules: &dup,
            ..BASE
        },
        Input {
            rules: &duplicated,
            ..BASE
        },
        Input {
            rules: &dangling,
            ..BASE
        },
        Input {
            roots: &[A, A],
            ..BASE
        },
        Input {
            roots: &[usize::MAX],
            ..BASE
        },
        Input {
            atoms: &["a", "a"],
            target: A,
            roots: &[],
            rules: &[],
            ..BASE
        },
    ] {
        assert_eq!(approve(input).unwrap_err(), InvalidScope);
    }
    assert_eq!(
        fixed.replay(&Evidence {
            trace: &[root(A), root(A)],
            ..AC
        }),
        Err(InvalidStep { step: 1 })
    );
    assert_eq!(
        fixed.replay(&Evidence {
            trace: &[root(A), via(N, usize::MAX)],
            ..AC
        }),
        Err(InvalidStep { step: 1 })
    );
}
