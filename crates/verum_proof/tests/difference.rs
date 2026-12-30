//! T6831. Signed assignments for deletion questions are not observed runs.
#[path = "difference/groups.rs"]
mod groups;
#[path = "difference/lease_core.rs"]
mod lease_core;
#[path = "difference/minimum.rs"]
mod minimum;

use verum_proof::clause_intent::{Sort, Token, Token::*};
use verum_proof::difference::{
    Conclusion::{Sat, Unsat},
    Evidence::{Cycle, Model},
    Failure::*,
    Request, Role, Row,
    Step::{self, Forward as F, Reverse as R},
    replay,
};

// This fixture uses a synthetic manifest, not an authenticated source map.
const VARIABLES: [(&str, Sort); 5] = [
    ("k0", Sort::Int),
    ("k1", Sort::Int),
    ("k2", Sort::Int),
    ("k3", Sort::Int),
    ("k4", Sort::Int),
];

fn request<'a>(rows: &'a [Row<'a>]) -> Request<'a> {
    Request {
        source_manifest_sha256: [17; 32],
        variables: &VARIABLES,
        rows,
    }
}

fn fixed(label: &'static str, formula: &'static [Token]) -> Row<'static> {
    Row {
        label,
        formula,
        role: Role::Fixed,
    }
}

fn rows(mask: u8) -> [Row<'static>; 9] {
    let mut rows = [
        fixed("B0", &[Var(0), Int(0), Eq]),
        fixed("B1", &[Var(1), Int(1), Le]),
        fixed("B2", &[Var(2), Int(1), Le]),
        fixed("B3", &[Var(3), Int(1), Le]),
        fixed("B4", &[Var(4), Int(1), Le]),
        fixed("E1", &[Var(1), Var(0), Int(2), Add, Int(1), Sub, Eq]),
        fixed("E2", &[Var(2), Var(1), Int(2), Add, Int(1), Sub, Eq]),
        fixed("E3", &[Var(3), Var(2), Int(3), Add, Int(1), Sub, Eq]),
        fixed("E4", &[Var(4), Var(3), Int(0), Add, Int(20), Sub, Eq]),
    ];
    for (i, row) in rows[5..].iter_mut().enumerate() {
        row.role = if mask & (1 << i) == 0 {
            Role::Disabled
        } else {
            Role::Enabled
        };
    }
    rows
}

// B2 - E2 - E1 - B0 yields 0 <= -1. The last step closes k0 -> constant zero.
const CONFLICT: [Step; 4] = [F(2), R(6), R(5), R(0)];

#[test]
fn all_selections_have_exact_models_or_closed_negative_walks() {
    let mut conflicts = 0_u16;
    for mask in 0..16 {
        let inventory = rows(mask);
        let goal = request(&inventory);
        if mask & 3 == 3 {
            assert_eq!(replay(goal, goal, Cycle(&CONFLICT)), Ok(Unsat));
            conflicts |= 1_u16 << mask;
        } else {
            let k1 = if mask & 1 == 0 { -2 } else { 1 };
            let witness = [0, k1, -1, 1, -19];
            assert_eq!(replay(goal, goal, Model(&witness)), Ok(Sat));
            assert!(matches!(
                replay(goal, goal, Cycle(&CONFLICT)),
                Err(InactiveRow(_))
            ));
        }
    }
    // Every smaller subset (including the empty set) has a checked model.
    assert_eq!(conflicts, (1 << 3) | (1 << 7) | (1 << 11) | (1 << 15));
    let full = rows(15);
    let goal = request(&full);
    assert_eq!(
        replay(goal, goal, Model(&[0, 1, -1, 1, -19])),
        Err(FalseRow(6))
    );
    assert_eq!(
        replay(goal, goal, Model(&[0, 1, 2, 4, -16])),
        Err(FalseRow(2))
    );
    let positive = [full[0], full[5], full[6], full[7], full[8]];
    let premises = request(&positive);
    assert_eq!(
        replay(premises, premises, Model(&[0, 1, 2, 4, -16])),
        Ok(Sat)
    );
}

#[test]
fn bind_every_occurrence_even_when_the_cycle_does_not_use_it() {
    let original = rows(15);
    let goal = request(&original);
    fn reject(goal: Request<'_>, candidate: Request<'_>) {
        assert_eq!(replay(goal, candidate, Cycle(&CONFLICT)), Err(WrongInput));
    }
    reject(goal, request(&original[..8]));
    reject(
        goal,
        Request {
            source_manifest_sha256: [18; 32],
            ..goal
        },
    );
    let mut changed = original;
    changed[8].formula = &[Var(4), Var(3), Int(0), Add, Int(19), Sub, Eq];
    reject(goal, request(&changed)); // same verdict, wrong shift
    changed[8].formula = &[Var(4), Var(3), Int(1), Add, Int(21), Sub, Eq];
    reject(goal, request(&changed)); // same shift, different input costs
    changed = original;
    changed[8].role = Role::Fixed;
    reject(goal, request(&changed));
    changed[8].role = Role::Disabled;
    reject(goal, request(&changed));
    changed = original;
    changed.swap(7, 8);
    reject(goal, request(&changed));
    let mut extra = [fixed("floor", &[Int(0), Var(2), Le]); 10];
    extra[..9].copy_from_slice(&original);
    reject(goal, request(&extra));

    let e3 = rows(4);
    let isolated = request(&e3);
    assert_eq!(
        replay(isolated, isolated, Model(&[0, 0, -1, 1, 0])),
        Ok(Sat)
    );
    extra[..9].copy_from_slice(&e3);
    let stronger = request(&extra);
    assert_eq!(
        replay(stronger, stronger, Cycle(&[F(3), R(7), F(9)])),
        Ok(Unsat)
    );
    assert_eq!(
        replay(isolated, stronger, Cycle(&[F(3), R(7), F(9)])),
        Err(WrongInput)
    );
}

#[test]
fn no_proof_from_missing_links_reversed_bounds_or_partial_models() {
    let input = rows(3);
    let goal = request(&input);
    for bad in [&[][..], &CONFLICT[..3], &[F(2), R(5), R(6), R(0)]] {
        assert_eq!(replay(goal, goal, Cycle(bad)), Err(BrokenCycle));
    }
    assert_eq!(replay(goal, goal, Cycle(&[R(2)])), Err(IllegalReverse(2)));
    assert_eq!(
        replay(goal, goal, Cycle(&[F(0), R(0)])),
        Err(NonnegativeCycle)
    );
    assert_eq!(replay(goal, goal, Cycle(&[F(19)])), Err(InactiveRow(19)));
    assert_eq!(replay(goal, goal, Model(&[0, 1])), Err(IncompleteModel));
    let mut vars = VARIABLES;
    vars[2].1 = Sort::Nat;
    let wrong = Request {
        variables: &vars,
        ..goal
    };
    assert_eq!(replay(wrong, wrong, Cycle(&CONFLICT)), Err(UnsupportedSort));
    let mut invalid = input;
    invalid[8].formula = &[Var(5), Int(0), Le];
    let wrong = request(&invalid);
    assert_eq!(
        replay(wrong, wrong, Cycle(&CONFLICT)),
        Err(MissingVariable(8))
    );
    invalid[8] = input[7];
    let wrong = request(&invalid);
    assert_eq!(replay(wrong, wrong, Cycle(&CONFLICT)), Err(InvalidLabel));
}

#[test]
fn overflow_never_yields_a_negative_cycle_or_wrapped_model() {
    let input = [
        fixed("upper", &[Var(0), Int(i64::MAX), Le]),
        fixed("lower", &[Var(0), Int(-1), Eq]),
    ];
    let goal = request(&input);
    assert_eq!(
        replay(goal, goal, Cycle(&[F(0), R(1)])),
        Err(ArithmeticRange)
    );
    assert_eq!(replay(goal, goal, Model(&[-1, 0, 0, 0, 0])), Ok(Sat));
    let gap = [fixed("gap", &[Var(0), Var(1), Sub, Int(-1), Eq])];
    let g = request(&gap);
    assert_eq!(
        replay(g, g, Model(&[i64::MAX, i64::MIN, 0, 0, 0])),
        Err(FalseRow(0))
    );
    let wide = [fixed(
        "wide",
        &[Var(0), Var(1), Int(i64::MIN), Add, Int(1), Sub, Eq],
    )];
    let g = request(&wide);
    assert_eq!(replay(g, g, Cycle(&[F(0)])), Err(ArithmeticRange));
}

#[test]
fn budgets_charge_shared_slices_before_sorting_or_replay() {
    use verum_proof::admission::{MAX_BYTES, MAX_NODES};
    let input = rows(3);
    let goal = request(&input);
    let label = "v".repeat(MAX_BYTES / 64);
    let vars = [(label.as_str(), Sort::Int); 64];
    // The variables use the whole byte budget. Row labels consume more.
    let large = Request {
        variables: &vars,
        ..goal
    };
    assert_eq!(
        replay(goal, large, Cycle(&CONFLICT)),
        Err(ResourceExhausted)
    );
    assert_eq!(
        replay(large, goal, Cycle(&CONFLICT)),
        Err(ResourceExhausted)
    );
    let formula = [Int(0); MAX_NODES / 64];
    let repeated = [Row {
        label: "r",
        role: Role::Fixed,
        formula: &formula,
    }; 64];
    let large = request(&repeated);
    assert_eq!(
        replay(large, large, Cycle(&CONFLICT)),
        Err(ResourceExhausted)
    );
}

#[test]
fn identities_and_binder_names_are_not_interchangeable() {
    use verum_proof::{admission, difference};
    assert_ne!(difference::PROFILE, admission::PROFILE);
    assert_ne!(
        difference::checker_identity().to_hex().as_str(),
        admission::checker_identity().as_str()
    );
    let input = rows(3);
    let goal = request(&input);
    let mut vars = VARIABLES;
    vars.swap(0, 1);
    let renamed = Request {
        variables: &vars,
        ..goal
    };
    assert_eq!(replay(goal, renamed, Cycle(&CONFLICT)), Err(WrongInput));
    vars[2] = vars[0];
    let duplicate = Request {
        variables: &vars,
        ..goal
    };
    assert_eq!(
        replay(duplicate, duplicate, Cycle(&CONFLICT)),
        Err(InvalidLabel)
    );
    let mut mixed = input;
    mixed[3].label = "longer label";
    mixed[7].label = input[2].label;
    let duplicate = request(&mixed);
    assert_eq!(
        replay(duplicate, duplicate, Cycle(&CONFLICT)),
        Err(InvalidLabel)
    );
}
