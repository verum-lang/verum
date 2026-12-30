//! T6831. Exact cores for signed Int, with no lower bound or body equation
//! for d. The row inventory is approved here, independently of the issuer.
//! This exercises formula replay only. There is no source manifest.
use verum_proof::clause_intent::Sort;
use verum_proof::difference::{
    Conclusion::{Sat, Unsat},
    Evidence::{Cycle, Model},
    Role::{Disabled, Enabled, Fixed},
    Step::{self, Forward as F, Reverse as R},
};
use verum_proof::difference_branch::{
    Atom::{Eq, Le, Ne},
    Case, Error, Request, Row,
    Term::{Int, Var},
    replay,
};
use verum_proof::difference_branch_load as wire;

const A: usize = 1;
const B: usize = 2;
const C: usize = 4;
const ALL: usize = A | B | C;

enum Certificate {
    Point([i64; 3]),
    Walk(Box<[Step]>),
}

// Intersect the constraints on d in one branch. Each upper bound carries
// a path from the constant origin to d, each lower bound one back to it.
// Inconsistent bounds yield a closed walk of weight upper - lower < 0.
fn issue([t, r]: [i64; 2], mask: usize, arm: usize, above: Option<bool>) -> Certificate {
    let end = [t, r];
    let mut upper: Option<(i64, &[Step])> = None;
    let mut lower: Option<(i64, &[Step])> = None;
    let caps = [[F(0), F(3)], [F(1), F(4)]];
    for i in 0..2 {
        if mask & (1 << i) != 0 && upper.is_none_or(|(x, _)| end[i] < x) {
            upper = Some((end[i], &caps[i]));
        }
    }
    let up = [F(arm), F(5)];
    let down = [R(5), R(arm)];
    if mask & C != 0 {
        if upper.is_none_or(|(x, _)| end[arm] < x) {
            upper = Some((end[arm], &up));
        }
        lower = Some((end[arm], &down));
    }
    let m = t.min(r);
    match above {
        Some(true) if lower.is_none_or(|(x, _)| x <= m) => {
            lower = Some((m.checked_add(1).unwrap(), &[F(6)]))
        }
        Some(false) if upper.is_none_or(|(x, _)| x >= m) => {
            upper = Some((m.checked_sub(1).unwrap(), &[F(6)]))
        }
        _ => {}
    }
    if let (Some((hi, up)), Some((lo, down))) = (upper, lower)
        && hi < lo
    {
        return Certificate::Walk(up.iter().chain(down).copied().collect());
    }
    Certificate::Point([t, r, lower.or(upper).map_or(0, |(x, _)| x)])
}

fn satisfies([t, r]: [i64; 2], mask: usize, denied: bool, d: i64) -> bool {
    t > 0
        && (mask & A == 0 || d <= t)
        && (mask & B == 0 || d <= r)
        && (mask & C == 0 || d == t || d == r)
        && (!denied || d != t.min(r))
}

fn check([t, r]: [i64; 2], mask: usize, denied: bool) -> Option<i64> {
    let pick = |bit: usize| if mask & bit != 0 { Enabled } else { Disabled };
    let rows = [
        Row {
            label: "t",
            role: Fixed,
            any: &[Eq(Var(0), Int(t))],
        },
        Row {
            label: "r",
            role: Fixed,
            any: &[Eq(Var(1), Int(r))],
        },
        Row {
            label: "positive",
            role: Fixed,
            any: &[Le(Int(1), Var(0))],
        },
        Row {
            label: "A",
            role: pick(A),
            any: &[Le(Var(2), Var(0))],
        },
        Row {
            label: "B",
            role: pick(B),
            any: &[Le(Var(2), Var(1))],
        },
        Row {
            label: "C",
            role: pick(C),
            any: &[Eq(Var(2), Var(0)), Eq(Var(2), Var(1))],
        },
        Row {
            label: "denial",
            role: if denied { Fixed } else { Disabled },
            any: &[Ne(Var(2), Int(t.min(r)))],
        },
        Row {
            label: "nonnegative",
            role: Disabled,
            any: &[Le(Int(0), Var(2))],
        },
    ];
    let approved = Request {
        source_manifest_sha256: [0; 32],
        variables: &[
            ("ttl", Sort::Int),
            ("remaining", Sort::Int),
            ("d", Sort::Int),
        ],
        rows: &rows,
    };

    // C varies first. Keep both endpoint alternatives even for t == r.
    let arms = if mask & C != 0 { 2 } else { 1 };
    let count = arms * if denied { 2 } else { 1 };
    let proofs: Box<[_]> = (0..count)
        .map(|i| issue([t, r], mask, i % arms, denied.then_some(i >= arms)))
        .collect();
    let cases: Box<[_]> = proofs
        .iter()
        .enumerate()
        .map(|(index, p)| Case {
            index,
            evidence: match p {
                Certificate::Point(m) => Model(m),
                Certificate::Walk(w) => Cycle(w),
            },
        })
        .collect();

    // The positive path has exact input identity. Only the certificates
    // come from the issuer. Mutation controls send a different request.
    let request = approved;
    let result = replay(approved, request, &cases).unwrap();
    let saved = serde_json::to_vec(&wire::packet(request, &cases)).unwrap();
    assert_eq!(wire::replay(approved, &saved), Ok(result));
    let mut witness = None;
    for case in &cases {
        if let Model(m) = case.evidence {
            assert_eq!(&m[..2], &[t, r]);
            assert!(satisfies([t, r], mask, denied, m[2]));
            witness.get_or_insert(m[2]);
        }
    }
    assert_eq!(result, if witness.is_some() { Sat } else { Unsat });
    // Missing coverage fails even after a valid SAT point. Adding d >= 0
    // changes the domain even when it would preserve the conclusion.
    assert_eq!(
        replay(approved, request, &cases[..count - 1]),
        Err(Error::Coverage)
    );
    let mut changed = rows;
    changed[7].role = Fixed;
    let restricted = Request {
        rows: &changed,
        ..request
    };
    assert_eq!(replay(approved, restricted, &cases), Err(Error::WrongInput));
    assert_eq!(
        wire::replay(restricted, &saved),
        Err(wire::Error::WrongInputOrEncoding)
    );
    // With --nocapture these records can also be audited without this crate.
    println!(
        "{}",
        serde_json::json!({
            "approved": approved, "cases": cases, "result": result,
            "mask": mask, "denied": denied
        })
    );
    witness
}

#[test]
fn signed_cores_from_complete_branch_replay() {
    for (ends, expected) in [
        ([30, 2], B | C),
        ([2, 30], A | C),
        ([30, 30], C),
        ([30, 0], B | C),
    ] {
        let [t, r] = ends;
        assert_eq!(check(ends, ALL, false), Some(t.min(r)));
        let models: [Option<i64>; 8] = std::array::from_fn(|m| check(ends, m, true));
        // Compute all inclusion-minimal cores from checked results. Replaying
        // all masks also excludes any smaller core elsewhere in the lattice.
        let cores: Box<[_]> = (0..=ALL)
            .filter(|&m| models[m].is_none() && (0..m).all(|s| s & m != s || models[s].is_some()))
            .collect();
        assert_eq!(&*cores, &[expected]);
        let core = cores[0];
        assert_eq!(check(ends, core, false), Some(t.min(r)));
        for bit in [A, B, C] {
            if core & bit == 0 {
                continue;
            }
            let smaller = core ^ bit;
            let d = models[smaller].expect("model after deleting from the core");
            assert!(satisfies(ends, smaller, true, d));
            assert!(!satisfies(ends, core, true, d));
            if r == 0 && bit == C {
                assert_eq!(d, -1);
            }
        }
    }
}
