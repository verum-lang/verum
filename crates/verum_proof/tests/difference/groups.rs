//! T6831. Distinct violated rows need not mean distinct violated groups.
use verum_proof::clause_intent::{
    Sort,
    Token::{Eq, Int, Var},
};
use verum_proof::difference::{
    Failure, Request,
    Role::{Disabled, Enabled, Fixed},
    Row,
    Step::{Forward as F, Reverse as R},
    minimum::{Bound, Error, Scope, replay},
};

fn scope<'a>(rows: &'a [Row<'a>], groups: &'a [Option<usize>]) -> Scope<'a> {
    Scope {
        statement: Request {
            source_manifest_sha256: [0; 32], // synthetic, no source attestation
            variables: &[("x", Sort::Int)],
            rows,
        },
        groups,
    }
}

const ZERO: Row<'static> = Row {
    label: "z",
    role: Enabled,
    formula: &[Var(0), Int(0), Eq],
};
const ONE: Row<'static> = Row {
    label: "o",
    role: Enabled,
    formula: &[Var(0), Int(1), Eq],
};

#[test]
fn different_violations_can_overlap_only_in_one_disabled_group() {
    let mut rows = [
        ZERO,
        ONE,
        Row {
            label: "alt_z",
            role: Disabled,
            ..ZERO
        },
        Row {
            label: "alt_o",
            role: Disabled,
            ..ONE
        },
    ];
    let groups = [Some(0), Some(1), Some(2), Some(2)];
    let two = scope(&rows, &groups);
    let pair = [F(0), R(1)];
    // x=0 fails rows {1,3}, x=1 fails {0,2}. The row sets are disjoint.
    // Their group sets {1,2} and {0,2} both contain group 2.
    assert_eq!(
        replay(two, two, &pair, &[&[0], &[1]]),
        Err(Error::Overlap {
            first: 0,
            second: 1,
            group: 2
        })
    );
    assert_eq!(
        replay(two, two, &pair, &[]),
        Ok(Bound::Unknown { lower: 0, upper: 2 })
    );
    assert_eq!(
        replay(two, two, &pair, &[&[0]]),
        Ok(Bound::Unknown { lower: 1, upper: 2 })
    );
    // A separate approved selection actually has cardinality one.
    rows[0].role = Disabled;
    rows[1].role = Disabled;
    rows[2].role = Enabled;
    rows[3].role = Enabled;
    let one = scope(&rows, &groups);
    assert_eq!(
        replay(one, one, &[F(2), R(3)], &[&[0]]),
        Ok(Bound::Minimum { size: 1 })
    );
}

#[test]
fn zero_models_require_a_fixed_conflict_for_minimum_zero() {
    let rows = [
        Row {
            role: Fixed,
            ..ZERO
        },
        Row { role: Fixed, ..ONE },
    ];
    let fixed = scope(&rows, &[None, None]);
    assert_eq!(
        replay(fixed, fixed, &[], &[]),
        Err(Error::Replay(Failure::BrokenCycle))
    );
    assert_eq!(
        replay(fixed, fixed, &[F(0), R(0)], &[]),
        Err(Error::Replay(Failure::NonnegativeCycle))
    );
    // The background itself is inconsistent. This certifies no positive premises.
    let contradiction = [F(0), R(1)];
    assert_eq!(
        replay(fixed, fixed, &contradiction, &[]),
        Ok(Bound::Minimum { size: 0 })
    );
    assert_eq!(
        replay(fixed, fixed, &contradiction, &[&[0]]),
        Err(Error::FalseBackground { model: 0, row: 1 })
    );
    let duplicate = [
        rows[0],
        Row {
            label: rows[0].label,
            ..rows[1]
        },
    ];
    let bad = scope(&duplicate, &[None, None]);
    assert_eq!(
        replay(bad, bad, &contradiction, &[]),
        Err(Error::Replay(Failure::InvalidLabel))
    );
}
