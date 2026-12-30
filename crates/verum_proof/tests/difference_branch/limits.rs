//! Boundary of the two /1 profiles. An unsupported weight proves nothing.
//! Constants on opposite sides of an equality exchange F and R.
use verum_proof::clause_intent::{
    Sort,
    Token::{Eq, Int, Le, Var},
};
use verum_proof::difference::{
    self as base,
    Conclusion::{self, Sat, Unsat},
    Evidence::{self, Cycle, Model},
    Failure::{self, ArithmeticRange, BrokenCycle, NonnegativeCycle},
    Role::{self, Disabled, Fixed},
    Step::{Forward as F, Reverse as R},
};
use verum_proof::difference_branch::{self as branch, Atom, Case, Error, Term as T};

const MIN: i64 = i64::MIN;
const X: &[(&str, Sort)] = &[("x", Sort::Int)];

// Optional contradiction k+1 <= x. The same steps must refer to the same
// source occurrences and orientation in both input languages.
fn check(
    k: i64,
    constant_first: bool,
    floor: Role,
    evidence: Evidence<'_>,
    expected: Result<Conclusion, Failure>,
) {
    let next = k.checked_add(1).unwrap();
    let eq = if constant_first {
        [Int(k), Var(0), Eq]
    } else {
        [Var(0), Int(k), Eq]
    };
    let base_goal = base::Request {
        source_manifest_sha256: [0; 32],
        variables: X,
        rows: &[
            base::Row {
                label: "equal",
                role: Fixed,
                formula: &eq,
            },
            base::Row {
                label: "lower",
                role: floor,
                formula: &[Int(next), Var(0), Le],
            },
        ],
    };
    assert_eq!(base::replay(base_goal, base_goal, evidence), expected);

    let atom = if constant_first {
        Atom::Eq(T::Int(k), T::Var(0))
    } else {
        Atom::Eq(T::Var(0), T::Int(k))
    };
    let goal = branch::Request {
        source_manifest_sha256: [0; 32],
        variables: X,
        rows: &[
            branch::Row {
                label: "equal",
                role: Fixed,
                any: &[atom],
            },
            branch::Row {
                label: "lower",
                role: floor,
                any: &[Atom::Le(T::Int(next), T::Var(0))],
            },
        ],
    };
    // Constant-first MIN fails while lowering. Other errors are from the
    // base checker replaying branch zero, including the reverse of x=MIN.
    let result = if constant_first && k == MIN {
        Err(Error::ArithmeticRange(0))
    } else {
        expected.map_err(|e| Error::Branch(0, e))
    };
    assert_eq!(
        branch::replay(goal, goal, &[Case { index: 0, evidence }]),
        result
    );
}

#[test]
fn minimum_literal_asymmetric_admission_does_not_prove_unsat() {
    check(MIN, false, Disabled, Model(&[MIN]), Ok(Sat));
    check(MIN, true, Disabled, Model(&[MIN]), Err(ArithmeticRange));
    // The exact closed walk weighs zero, never a refutation.
    check(
        MIN,
        false,
        Disabled,
        Cycle(&[F(0), R(0)]),
        Err(ArithmeticRange),
    );
    // MIN + -(MIN+1) = -1. Reversing the first equality is mandatory only
    // for constant-first notation, which /1 cannot admit here.
    check(MIN, false, Fixed, Cycle(&[F(0), F(1)]), Ok(Unsat));
    check(MIN, true, Fixed, Cycle(&[R(0), F(1)]), Err(ArithmeticRange));
}

#[test]
fn adjacent_literal_preserves_the_original_equality_direction() {
    let k = MIN + 1;
    for left in [false, true] {
        let (toward_x, away_from_x) = if left { (R(0), F(0)) } else { (F(0), R(0)) };
        check(k, left, Disabled, Model(&[k]), Ok(Sat));
        check(
            k,
            left,
            Disabled,
            Cycle(&[F(0), R(0)]),
            Err(NonnegativeCycle),
        );
        check(k, left, Fixed, Cycle(&[toward_x, F(1)]), Ok(Unsat));
        check(
            k,
            left,
            Fixed,
            Cycle(&[away_from_x, F(1)]),
            Err(BrokenCycle),
        );
    }
}

#[test]
fn an_unrepresentable_strict_arm_cannot_be_silently_dropped() {
    // x=MIN+1, x!=MIN. The first arm requires x<=MIN-1 (out of range).
    // Its exact contradiction weighs -2. The second arm has a witness.
    let goal = branch::Request {
        source_manifest_sha256: [0; 32],
        variables: X,
        rows: &[
            branch::Row {
                label: "equal",
                role: Fixed,
                any: &[Atom::Eq(T::Var(0), T::Int(MIN + 1))],
            },
            branch::Row {
                label: "distinct",
                role: Fixed,
                any: &[Atom::Ne(T::Var(0), T::Int(MIN))],
            },
        ],
    };
    let cases = [
        Case {
            index: 0,
            evidence: Cycle(&[F(1), R(0)]),
        },
        Case {
            index: 1,
            evidence: Model(&[MIN + 1]),
        },
    ];
    assert_eq!(
        branch::replay(goal, goal, &cases),
        Err(Error::ArithmeticRange(1))
    );
    assert_eq!(
        branch::replay(goal, goal, &cases[..1]),
        Err(Error::Coverage)
    );
}
