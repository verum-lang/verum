//! T6831. The fixture author owns the formula and supplies every certificate.
#[path = "difference_branch/grants.rs"]
mod grants;
#[path = "difference_branch/limits.rs"]
mod limits;

use verum_proof::clause_intent::Sort;
use verum_proof::difference::{
    self,
    Conclusion::{Sat, Unsat},
    Evidence::{self, Cycle, Model},
    Failure,
    Role::{self, Disabled, Enabled, Fixed},
    Step::{Forward as F, Reverse as R},
};
use verum_proof::difference_branch::{
    self,
    Atom::{self, Eq, Le, Lt, Ne},
    Case, Error, Request, Row,
    Term::{Difference, Int, Shift, Var},
    replay,
};

// Slots t, r, d. t = 30 and r = 0 are fixed, so min(t,r) = 0.
// The grant body is not among the hypotheses.
fn row(label: &'static str, role: Role, any: &'static [Atom]) -> Row<'static> {
    Row { label, role, any }
}

fn inventory(mask: usize, floor: Role, deny: bool) -> [Row<'static>; 8] {
    let pick = |bit: usize| if mask & bit != 0 { Enabled } else { Disabled };
    [
        row("t", Fixed, &[Eq(Var(0), Int(30))]),
        row("r", Fixed, &[Eq(Var(1), Int(0))]),
        row("positive", Fixed, &[Le(Int(1), Var(0))]),
        row("A", pick(1), &[Le(Var(2), Var(0))]),
        row("B", pick(2), &[Le(Var(2), Var(1))]),
        row("C", pick(4), &[Eq(Var(2), Var(0)), Eq(Var(2), Var(1))]),
        row(
            "denial",
            if deny { Fixed } else { Disabled },
            &[Ne(Var(2), Int(0))],
        ),
        row("N", floor, &[Le(Int(0), Var(2))]),
    ]
}

fn request<'a>(rows: &'a [Row<'a>]) -> Request<'a> {
    Request {
        source_manifest_sha256: [0; 32],
        variables: &[
            ("ttl", Sort::Int),
            ("remaining", Sort::Int),
            ("d", Sort::Int),
        ],
        rows,
    }
}

// Sender-supplied certificates. Bits in row order: first C when enabled,
// then denial. C arms are t then r, denial arms are d < 0 then d > 0.
const NEG: Evidence<'static> = Model(&[30, 0, -1]);
const POS: Evidence<'static> = Model(&[30, 0, 1]);
const END: Evidence<'static> = Model(&[30, 0, 30]);
const FLOOR: Evidence<'static> = Cycle(&[F(6), F(7)]);
const CAP: Evidence<'static> = Cycle(&[F(1), F(4), F(6)]);
const T_NEG: Evidence<'static> = Cycle(&[F(6), R(5), R(0)]);
const R_NEG: Evidence<'static> = Cycle(&[F(6), R(5), R(1)]);
const T_CAP: Evidence<'static> = Cycle(&[F(1), F(4), R(5), R(0)]);
const R_POS: Evidence<'static> = Cycle(&[F(1), F(5), F(6)]);
const BOTH: &[Case<'static>] = &[
    Case {
        index: 0,
        evidence: T_NEG,
    },
    Case {
        index: 1,
        evidence: R_NEG,
    },
    Case {
        index: 2,
        evidence: T_CAP,
    },
    Case {
        index: 3,
        evidence: R_POS,
    },
];

fn certificates(mask: usize, nonnegative: bool) -> &'static [Case<'static>] {
    match (mask & 6, nonnegative) {
        (6, _) => BOTH,
        (4, _) => &[
            Case {
                index: 0,
                evidence: T_NEG,
            },
            Case {
                index: 1,
                evidence: R_NEG,
            },
            Case {
                index: 2,
                evidence: END,
            },
            Case {
                index: 3,
                evidence: R_POS,
            },
        ],
        (2, true) => &[
            Case {
                index: 0,
                evidence: FLOOR,
            },
            Case {
                index: 1,
                evidence: CAP,
            },
        ],
        (2, false) => &[
            Case {
                index: 0,
                evidence: NEG,
            },
            Case {
                index: 1,
                evidence: CAP,
            },
        ],
        (_, true) => &[
            Case {
                index: 0,
                evidence: FLOOR,
            },
            Case {
                index: 1,
                evidence: POS,
            },
        ],
        (_, false) => &[
            Case {
                index: 0,
                evidence: NEG,
            },
            Case {
                index: 1,
                evidence: POS,
            },
        ],
    }
}

#[test]
fn t6831_signed_selections_include_both_halves_and_every_endpoint() {
    // Absent N, fixed N, or removable N. Derive cores on original masks,
    // never from a single arm's conjunction or its minimum.
    for (mode, expected) in [
        (None, &[6usize][..]),
        (Some(Fixed), &[2]),
        (Some(Enabled), &[6, 10]),
    ] {
        let full = if mode == Some(Enabled) { 15 } else { 7 };
        let len = if mode.is_none() { 7 } else { 8 };
        let mut conflict = [false; 16];
        for mask in 0..=full {
            let floor = match mode {
                Some(Fixed) => Fixed,
                Some(Enabled) if mask & 8 != 0 => Enabled,
                _ => Disabled,
            };
            let rows = inventory(mask, floor, true);
            let query = request(&rows[..len]);
            let proof = certificates(mask, floor != Disabled);
            let result = replay(query, query, proof).unwrap();
            conflict[mask] = result == Unsat;
            assert_eq!(
                conflict[mask],
                expected.iter().any(|&core| mask & core == core)
            );
            if mask == 2 {
                assert_eq!(result, if floor == Fixed { Unsat } else { Sat });
            }
        }
        let cores: Box<[_]> = (0..=full)
            .filter(|&m| conflict[m] && (0..m).all(|s| s & m != s || !conflict[s]))
            .collect();
        assert_eq!(&*cores, expected);
        // Full positive premises with the denial switched off. Both endpoint
        // cases are checked. The r arm has the genuine witness d=0.
        let positive = inventory(full, mode.unwrap_or(Disabled), false);
        let query = request(&positive[..len]);
        assert_eq!(
            replay(
                query,
                query,
                &[
                    Case {
                        index: 0,
                        evidence: T_CAP
                    },
                    Case {
                        index: 1,
                        evidence: Model(&[30, 0, 0])
                    }
                ]
            ),
            Ok(Sat)
        );
    }
}

#[test]
fn t6831_missing_or_reassigned_branch_cannot_erase_an_integer_witness() {
    let rows = inventory(2, Disabled, true);
    let query = request(&rows[..7]);
    let mut broken = rows;
    broken[5].any = &[Eq(Var(2), Var(0)), Eq(Var(2), Var(3))];
    let invalid = request(&broken[..7]);
    assert_eq!(
        replay(invalid, invalid, certificates(2, false)),
        Err(Error::MissingVariable(5))
    );
    // The positive half is contradictory but the negative half is satisfiable.
    assert_eq!(
        replay(
            query,
            query,
            &[Case {
                index: 1,
                evidence: CAP
            }]
        ),
        Err(Error::Coverage)
    );
    assert_eq!(
        replay(
            query,
            query,
            &[
                Case {
                    index: 0,
                    evidence: CAP
                },
                Case {
                    index: 1,
                    evidence: CAP
                }
            ]
        ),
        Err(Error::Branch(0, Failure::BrokenCycle))
    );
    assert_eq!(
        replay(
            query,
            query,
            &[
                Case {
                    index: 0,
                    evidence: NEG
                },
                Case {
                    index: 1,
                    evidence: FLOOR
                }
            ]
        ),
        Err(Error::Branch(1, Failure::InactiveRow(7)))
    );
    let strengthened = inventory(2, Fixed, true);
    assert_eq!(
        replay(query, request(&strengthened), certificates(2, true)),
        Err(Error::WrongInput)
    );

    let mut altered = inventory(6, Disabled, true);
    let exact = altered;
    let goal = request(&exact[..7]);
    assert_eq!(replay(goal, goal, &BOTH[..3]), Err(Error::Coverage));
    let duplicate = [BOTH[0], BOTH[1], BOTH[2], BOTH[2]];
    assert_eq!(replay(goal, goal, &duplicate), Err(Error::Coverage));
    let mut switched = [BOTH[0], BOTH[1], BOTH[2], BOTH[3]];
    switched[2].evidence = R_POS;
    assert!(matches!(
        replay(goal, goal, &switched),
        Err(Error::Branch(2, _))
    ));
    altered[5].any = &[Eq(Var(2), Var(1))];
    assert_eq!(
        replay(goal, request(&altered[..7]), BOTH),
        Err(Error::WrongInput)
    );
    altered = exact;
    altered[6].any = &[Le(Var(2), Int(-1))];
    assert_eq!(
        replay(goal, request(&altered[..7]), BOTH),
        Err(Error::WrongInput)
    );
}

#[test]
fn equal_and_unequal_differences_cancel_only_shared_variables() {
    // (x - z + 1) = (y - z + 3) fixes x-y = 2, for every z.
    let rows = [
        row(
            "offset",
            Fixed,
            &[Eq(Difference(0, 2, 1), Difference(1, 2, 3))],
        ),
        row(
            "distinct",
            Enabled,
            &[Ne(Difference(0, 2, 1), Difference(1, 2, 3))],
        ),
    ];
    let goal = request(&rows);
    let less = Case {
        index: 0,
        evidence: Cycle(&[F(1), R(0)]),
    };
    let greater = Case {
        index: 1,
        evidence: Cycle(&[F(0), F(1)]),
    };
    assert_eq!(replay(goal, goal, &[less, greater]), Ok(Unsat));
    // Keep the same gap but change the original terms.
    let changed = [row("offset", Fixed, &[Eq(Var(0), Shift(1, 2))]), rows[1]];
    assert_eq!(
        replay(goal, request(&changed), &[less, greater]),
        Err(Error::WrongInput)
    );

    let expanded = [
        rows[0],
        row(
            "distinct",
            Enabled,
            &[
                Ne(Difference(0, 2, 1), Difference(1, 2, 3)),
                Lt(Shift(1, 1), Var(0)),
            ],
        ),
    ];
    let with_third = request(&expanded);
    let third = Case {
        index: 2,
        evidence: Model(&[2, 0, i64::MIN]),
    };
    assert_eq!(
        replay(with_third, with_third, &[less, greater]),
        Err(Error::Coverage)
    );
    assert_eq!(
        replay(with_third, with_third, &[less, greater, third]),
        Ok(Sat)
    );

    let unsupported = [row(
        "two",
        Fixed,
        &[Eq(Difference(0, 1, 0), Difference(1, 0, 0))],
    )];
    let two = request(&unsupported);
    assert_eq!(replay(two, two, &[less]), Err(Error::NotDifference(0)));
    let invalid = [row("shift", Fixed, &[Lt(Var(0), Int(i64::MIN))])];
    let unrepresentable = request(&invalid);
    assert_eq!(
        replay(unrepresentable, unrepresentable, &[less]),
        Err(Error::ArithmeticRange(0))
    );
}

#[test]
fn identity_and_expansion_budgets_precede_any_branch() {
    use verum_proof::admission::{MAX_BYTES, MAX_NODES};
    assert_ne!(difference_branch::PROFILE, difference::PROFILE);
    assert_ne!(
        difference_branch::checker_identity(),
        difference::checker_identity()
    );
    let empty = [row("none", Fixed, &[])];
    let none = request(&empty);
    assert_eq!(replay(none, none, &[]), Err(Error::EmptyRow(0)));

    let names: [Box<str>; 65] = std::array::from_fn(|i| format!("g{i}").into_boxed_str());
    let many: Box<[_]> = names
        .iter()
        .map(|name| Row {
            label: name,
            role: Enabled,
            any: &[Ne(Var(0), Int(0))],
        })
        .collect();
    let product = request(&many);
    assert_eq!(replay(product, product, &[]), Err(Error::ResourceExhausted));

    let label = "x".repeat(MAX_BYTES / 2);
    let named = [Row {
        label: &label,
        role: Fixed,
        any: &[Ne(Var(0), Int(0))],
    }];
    let large = request(&named);
    let small = [row("plain", Fixed, &[Ne(Var(0), Int(0))])];
    let goal = request(&small);
    assert_eq!(replay(goal, large, &[]), Err(Error::ResourceExhausted));

    // Both slices are individually small enough but charge both occurrences
    // before a malformed first model can reach base replay.
    let values: Box<[_]> = std::iter::repeat_n(0_i64, MAX_NODES / 2).collect();
    let evidence = Model(&values);
    assert_eq!(
        replay(
            goal,
            goal,
            &[Case { index: 0, evidence }, Case { index: 1, evidence }]
        ),
        Err(Error::ResourceExhausted)
    );
}
