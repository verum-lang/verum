//! Check one conjunction over mathematical Int. The consumer fixes occurrence
//! labels, variable order, exact postfix formulas and selection before replay.
//! Source extraction and solver provenance are outside this checker.
//! The minimum module also checks grouped cardinality certificates.
//! Independent of the native proof-term checker and its identity.
use crate::admission::{MAX_BYTES, MAX_NODES};
use crate::clause_intent::{Sort, Token};
use serde::Serialize;

pub mod minimum;

pub const PROFILE: &str = "verum-int-difference/1";

/// Reproducibility metadata for this profile, independent of verum-native/1.
/// Pin the actual executable and dependency build separately.
pub fn checker_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum Int difference replay v1");
    for part in [
        PROFILE,
        env!("CARGO_PKG_VERSION"),
        include_str!("clause_intent.rs"), // ordered token and sort vocabulary
        include_str!("difference.rs"),
        include_str!("difference/minimum.rs"),
    ] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part.as_bytes());
    }
    h.update(&(MAX_BYTES as u64).to_le_bytes());
    h.update(&(MAX_NODES as u64).to_le_bytes());
    h.finalize()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Role {
    Fixed,
    Enabled,
    Disabled,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Row<'a> {
    pub label: &'a str,
    pub role: Role,
    pub formula: &'a [Token],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Request<'a> {
    /// Supplied independently by the reviewer. Equality of this field cannot
    /// establish the derivation of the formulas from source bytes.
    pub source_manifest_sha256: [u8; 32],
    /// Variable and occurrence names are separate namespaces. Within each,
    /// identifiers must be unique, nonempty, exact UTF-8 byte strings.
    pub variables: &'a [(&'a str, Sort)],
    /// Retain all occurrences, including disabled ones, in source order.
    pub rows: &'a [Row<'a>],
}

#[derive(Clone, Copy, Debug, Serialize)]
pub enum Step {
    Forward(usize),
    Reverse(usize),
}

#[derive(Clone, Copy, Debug, Serialize)]
pub enum Evidence<'a> {
    /// An exact assignment in declaration order, including unused slots.
    Model(&'a [i64]),
    /// Zero-based positions in the full ordered row inventory, not weights.
    Cycle(&'a [Step]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Conclusion {
    Sat,
    Unsat,
}

/// No error, including a failed model or arithmetic limit, is a conclusion.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Failure {
    WrongInput,
    InvalidLabel,
    UnsupportedSort,
    UnsupportedRow(usize),
    MissingVariable(usize),
    IncompleteModel,
    FalseRow(usize),
    InactiveRow(usize),
    IllegalReverse(usize),
    BrokenCycle,
    NonnegativeCycle,
    ArithmeticRange,
    ResourceExhausted,
}

// x_to - x_from <= bound (or equality). None is the constant zero,
// distinct from every variable, including the variable at slot zero.
#[derive(Clone, Copy)]
struct Edge {
    from: Option<u16>,
    to: Option<u16>,
    bound: i64,
    equality: bool,
}

fn edge(i: usize, row: &Row<'_>, arity: usize) -> Result<Edge, Failure> {
    use Token::{Add, Eq, Int, Le, Sub, Var};
    let Some((&relation, terms)) = row.formula.split_last() else {
        return Err(Failure::UnsupportedRow(i));
    };
    let equality = match relation {
        Eq => true,
        Le => false,
        _ => return Err(Failure::UnsupportedRow(i)),
    };
    // Keep both original costs in the reviewed input, even when their
    // difference coincides with another pair's. No algebraic rewriting.
    let (to, from, bound) = match terms {
        [Var(x), Int(c)] => (Some(*x), None, *c),
        [Int(c), Var(y)] => (
            None,
            Some(*y),
            c.checked_neg().ok_or(Failure::ArithmeticRange)?,
        ),
        [Var(x), Var(y)] => (Some(*x), Some(*y), 0),
        [Var(x), Var(y), Int(c), Add] | [Var(x), Var(y), Sub, Int(c)] => (Some(*x), Some(*y), *c),
        [Var(x), Var(y), Int(a), Add, Int(b), Sub] => (
            Some(*x),
            Some(*y),
            a.checked_sub(*b).ok_or(Failure::ArithmeticRange)?,
        ),
        _ => return Err(Failure::UnsupportedRow(i)),
    };
    if [from, to]
        .into_iter()
        .flatten()
        .any(|x| usize::from(x) >= arity)
    {
        return Err(Failure::MissingVariable(i));
    }
    Ok(Edge {
        from,
        to,
        bound,
        equality,
    })
}

// Charge every occurrence, even if many rows share one borrowed slice.
// These are structural and label budgets, not a wire decoder's byte limit.
fn budget(request: Request<'_>, evidence_nodes: usize) -> Result<(), Failure> {
    let n = request.variables.len();
    let nodes = n
        .saturating_add(request.rows.len())
        .saturating_add(evidence_nodes);
    if nodes > MAX_NODES || n > usize::from(u16::MAX).saturating_add(1) {
        return Err(Failure::ResourceExhausted);
    }
    let mut remaining = MAX_NODES - nodes;
    for row in request.rows {
        remaining = remaining
            .checked_sub(row.formula.len())
            .ok_or(Failure::ResourceExhausted)?;
    }
    let mut bytes = MAX_BYTES;
    let variables = request.variables.iter().map(|v| v.0);
    for name in variables.chain(request.rows.iter().map(|r| r.label)) {
        bytes = bytes
            .checked_sub(name.len())
            .ok_or(Failure::ResourceExhausted)?;
    }
    Ok(())
}

fn unique<'a>(names: impl Iterator<Item = &'a str>) -> Result<(), Failure> {
    let mut names: Box<[_]> = names.collect();
    // Compare bytes only within a length class. With n labels and B total
    // bytes this bounds comparison work by O((n + B) log(n + 1)).
    names.sort_unstable_by_key(|name| name.len());
    for group in names.chunk_by_mut(|a, b| a.len() == b.len()) {
        group.sort_unstable();
        if group[0].is_empty() || group.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(Failure::InvalidLabel);
        }
    }
    Ok(())
}

// Immutable, exact inventory shared by ordinary replay and the grouped bound.
struct Checked<'a> {
    rows: &'a [Row<'a>],
    arity: usize,
    edges: Box<[Edge]>,
}

fn checked<'a>(
    approved: Request<'a>,
    submitted: Request<'_>,
    count: usize,
) -> Result<Checked<'a>, Failure> {
    let n = approved.variables.len();
    budget(approved, count)?;
    budget(submitted, count)?;
    if approved != submitted {
        return Err(Failure::WrongInput);
    }
    unique(approved.variables.iter().map(|v| v.0))?;
    unique(approved.rows.iter().map(|r| r.label))?;
    if approved.variables.iter().any(|v| v.1 != Sort::Int) {
        return Err(Failure::UnsupportedSort);
    }
    let edges = approved
        .rows
        .iter()
        .enumerate()
        .map(|(i, row)| edge(i, row, n))
        .collect::<Result<Box<[_]>, _>>()?;
    Ok(Checked {
        rows: approved.rows,
        arity: n,
        edges,
    })
}

impl Checked<'_> {
    // The caller chooses the active set. The bound must also inspect disabled rows.
    fn violations<'a>(&'a self, m: &'a [i64]) -> Result<impl Iterator<Item = usize> + 'a, Failure> {
        if m.len() != self.arity {
            return Err(Failure::IncompleteModel);
        }
        let value = move |x: Option<u16>| x.map_or(0, |j| i128::from(m[usize::from(j)]));
        Ok(self.edges.iter().enumerate().filter_map(move |(i, e)| {
            // A difference between two i64 witnesses is exact in i128.
            let d = value(e.to) - value(e.from);
            let bound = i128::from(e.bound);
            (d > bound || (e.equality && d != bound)).then_some(i)
        }))
    }

    fn cycle(&self, cycle: &[Step]) -> Result<(), Failure> {
        let (mut first, mut last, mut sum) = (None, None, 0_i64);
        for (j, step) in cycle.iter().enumerate() {
            let &idx = match step {
                Step::Forward(i) | Step::Reverse(i) => i,
            };
            let row = self.rows.get(idx).ok_or(Failure::InactiveRow(idx))?;
            if row.role == Role::Disabled {
                return Err(Failure::InactiveRow(idx));
            }
            let mut e = self.edges[idx];
            if matches!(step, Step::Reverse(_)) {
                if !e.equality {
                    return Err(Failure::IllegalReverse(idx));
                }
                std::mem::swap(&mut e.from, &mut e.to);
                e.bound = e.bound.checked_neg().ok_or(Failure::ArithmeticRange)?;
            }
            if j == 0 {
                first = e.from;
            } else if last != e.from {
                return Err(Failure::BrokenCycle);
            }
            last = e.to;
            sum = sum.checked_add(e.bound).ok_or(Failure::ArithmeticRange)?;
        }
        if cycle.is_empty() || first != last {
            return Err(Failure::BrokenCycle);
        }
        // Telescoping along the closed walk gives 0 <= sum.
        if sum >= 0 {
            return Err(Failure::NonnegativeCycle);
        }
        Ok(())
    }
}

/// The submitted request must include the complete formula inventory.
/// An accepted result applies to the selected conjunction in this call only.
pub fn replay(
    approved: Request<'_>,
    submitted: Request<'_>,
    evidence: Evidence<'_>,
) -> Result<Conclusion, Failure> {
    match evidence {
        Evidence::Model(m) => {
            let input = checked(approved, submitted, m.len())?;
            for i in input.violations(m)? {
                if input.rows[i].role != Role::Disabled {
                    return Err(Failure::FalseRow(i));
                }
            }
            Ok(Conclusion::Sat)
        }
        Evidence::Cycle(c) => {
            checked(approved, submitted, c.len())?.cycle(c)?;
            Ok(Conclusion::Unsat)
        }
    }
}
