//! Complete case analysis over signed integer differences.
//!
//! Each active row is a disjunction. Rows are conjoined. An enabled row is
//! selected on every branch, a disabled row on none. The consumer must pin
//! the original typed rows and manifest before accepting any evidence.
//! Compare the exact original terms before cancellation. The remainder must
//! be a signed difference bound representable by the base checker. A pure
//! constant comparison requires a declared slot for its zero self-edge.
//! This profile checks neither source elaboration nor core minimality.
use crate::admission::{MAX_BYTES, MAX_NODES};
use crate::clause_intent::{Sort, Token};
use crate::difference::{self, Conclusion, Evidence, Failure, Role};
use serde::Serialize;

pub const PROFILE: &str = "verum-int-difference-branch/1";

/// Includes the base replay implementation. Pin the executable separately.
pub fn checker_identity() -> blake3::Hash {
    let mut hash = blake3::Hasher::new_derive_key("Verum signed difference branches v1");
    hash.update(difference::checker_identity().as_bytes());
    for text in [PROFILE, include_str!("difference_branch.rs")] {
        hash.update(&(text.len() as u64).to_le_bytes());
        hash.update(text.as_bytes());
    }
    hash.finalize()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Term {
    Int(i64),
    Var(u16),
    /// x + c
    Shift(u16, i64),
    /// x - y + c
    Difference(u16, u16, i64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Atom {
    Eq(Term, Term),
    Ne(Term, Term),
    Le(Term, Term),
    Lt(Term, Term),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Row<'a> {
    pub label: &'a str,
    pub role: Role,
    /// Nonempty ordered alternatives. Each Ne contributes two successive
    /// cases, left < right followed by right < left.
    pub any: &'a [Atom],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Request<'a> {
    pub source_manifest_sha256: [u8; 32],
    pub variables: &'a [(&'a str, Sort)],
    pub rows: &'a [Row<'a>],
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Case<'a> {
    /// Zero-based, first active row varies fastest. Steps use positions in
    /// the original rows, including disabled positions.
    pub index: usize,
    pub evidence: Evidence<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Error {
    WrongInput,
    ResourceExhausted,
    UnsupportedSort,
    EmptyRow(usize),
    MissingVariable(usize),
    NotDifference(usize),
    ArithmeticRange(usize),
    Coverage,
    Branch(usize, Failure),
    WrongModel(usize),
}

impl Term {
    fn parts(self) -> (Option<u16>, Option<u16>, i64) {
        match self {
            Self::Int(c) => (None, None, c),
            Self::Var(x) => (Some(x), None, 0),
            Self::Shift(x, c) => (Some(x), None, c),
            Self::Difference(x, y, c) => (Some(x), Some(y), c),
        }
    }

    // Re-evaluate the unsplit formula independently of lowering. Each value
    // is the sum of at most three signed i64 quantities.
    fn value(self, m: &[i64]) -> i128 {
        let v = |i: u16| i128::from(m[usize::from(i)]);
        match self {
            Self::Int(c) => i128::from(c),
            Self::Var(x) => v(x),
            Self::Shift(x, c) => v(x) + i128::from(c),
            Self::Difference(x, y, c) => v(x) - v(y) + i128::from(c),
        }
    }
}

impl Atom {
    fn holds(self, m: &[i64]) -> bool {
        match self {
            Self::Eq(x, y) => x.value(m) == y.value(m),
            Self::Ne(x, y) => x.value(m) != y.value(m),
            Self::Le(x, y) => x.value(m) <= y.value(m),
            Self::Lt(x, y) => x.value(m) < y.value(m),
        }
    }
}

struct Budget {
    count: usize,
    remaining: usize,
}

// Reject large Cartesian products before constructing a single alternative.
// Charge source occurrences, expanded row work (at most five postfix tokens
// per row), the full variable list and all label bytes on every replay.
fn budget(input: Request<'_>) -> Result<Budget, Error> {
    let variables = input.variables.len();
    let rows = input.rows.len();
    let mut nodes = variables.saturating_add(rows);
    if nodes > MAX_NODES {
        return Err(Error::ResourceExhausted);
    }
    let mut bytes = 0usize;
    for (name, sort) in input.variables {
        if *sort != Sort::Int {
            return Err(Error::UnsupportedSort);
        }
        bytes = bytes.saturating_add(name.len());
    }
    let mut count = 1usize;
    let mut reevaluate = 0usize;
    for (i, row) in input.rows.iter().enumerate() {
        bytes = bytes.saturating_add(row.label.len());
        if row.any.is_empty() {
            return Err(Error::EmptyRow(i));
        }
        // Two terms, the comparison and at most two five-token alternatives.
        nodes = nodes.saturating_add(row.any.len().saturating_mul(13));
        if nodes > MAX_NODES {
            return Err(Error::ResourceExhausted);
        }
        if row.role != Role::Disabled {
            reevaluate += row.any.len();
            let width =
                row.any.len() + row.any.iter().filter(|a| matches!(a, Atom::Ne(..))).count();
            count = count.saturating_mul(width);
        }
    }
    let branch_nodes = variables + 6 * rows + reevaluate + 1;
    nodes = nodes.saturating_add(count.saturating_mul(branch_nodes));
    if nodes > MAX_NODES || bytes.saturating_mul(count.saturating_add(1)) > MAX_BYTES {
        return Err(Error::ResourceExhausted);
    }
    Ok(Budget {
        count,
        remaining: MAX_NODES - nodes,
    })
}

// Store each arm inline. The number of allocated slices is proportional to
// the number of rows, independent of the Cartesian product.
enum Formula {
    Unary([Token; 3]),
    Binary([Token; 5]),
}
impl Formula {
    fn tokens(&self) -> &[Token] {
        match self {
            Self::Unary(ts) => ts,
            Self::Binary(ts) => ts,
        }
    }
}
#[derive(Clone, Copy)]
enum Relation {
    Equal,
    AtMost,
    Strict,
}

// Emit x-y <= c (or equality), cancelling like variables *after* checking
// every original slot. At most two positive and two negative occurrences.
fn lower(
    row: usize,
    arity: usize,
    lhs: Term,
    rhs: Term,
    relation: Relation,
) -> Result<Formula, Error> {
    use Token::{Eq, Int, Le, Sub, Var};
    let (a, b, l) = lhs.parts();
    let (c, d, r) = rhs.parts();
    let mut plus = [a, d];
    let mut minus = [b, c];
    if plus
        .iter()
        .chain(&minus)
        .flatten()
        .any(|i| usize::from(*i) >= arity)
    {
        return Err(Error::MissingVariable(row));
    }
    for p in &mut plus {
        if p.is_some() {
            if let Some(n) = minus.iter_mut().find(|n| **n == *p) {
                *p = None;
                *n = None;
            }
        }
    }
    let mut positive = plus.into_iter().flatten();
    let mut negative = minus.into_iter().flatten();
    let (x, y) = (positive.next(), negative.next());
    if positive.next().is_some() || negative.next().is_some() {
        return Err(Error::NotDifference(row));
    }
    // Strict inequality over mathematical Int reduces the bound by one.
    let limit = i128::from(r)
        - i128::from(l)
        - if matches!(relation, Relation::Strict) {
            1
        } else {
            0
        };
    let narrow = |n: i128| {
        i64::try_from(n)
            .map(Int)
            .map_err(|_| Error::ArithmeticRange(row))
    };
    let op = if matches!(relation, Relation::Equal) {
        Eq
    } else {
        Le
    };
    let bound = narrow(limit)?;
    Ok(match (x, y) {
        (Some(i), Some(j)) => Formula::Binary([Var(i), Var(j), Sub, bound, op]),
        (Some(i), None) => Formula::Unary([Var(i), bound, op]),
        (None, Some(j)) => Formula::Unary([narrow(-limit)?, Var(j), op]),
        // A cancelled constant uses a self-edge without inventing a slot.
        (None, None) if arity > 0 => Formula::Binary([Var(0), Var(0), Sub, bound, op]),
        (None, None) => return Err(Error::NotDifference(row)),
    })
}

fn compile(row: usize, arity: usize, atoms: &[Atom]) -> Result<Box<[Formula]>, Error> {
    use Atom::*;
    atoms
        .iter()
        .flat_map(|&atom| {
            let pair = match atom {
                Eq(x, y) => [Some(lower(row, arity, x, y, Relation::Equal)), None],
                Le(x, y) => [Some(lower(row, arity, x, y, Relation::AtMost)), None],
                Lt(x, y) => [Some(lower(row, arity, x, y, Relation::Strict)), None],
                Ne(x, y) => [
                    Some(lower(row, arity, x, y, Relation::Strict)),
                    Some(lower(row, arity, y, x, Relation::Strict)),
                ],
            };
            pair.into_iter().flatten()
        })
        .collect()
}

/// Require one certificate per branch, in order, even after seeing a model.
/// A valid model in any branch establishes Sat. Only checked negative cycles
/// in every branch establish Unsat. An error establishes neither conclusion.
pub fn replay(
    approved: Request<'_>,
    submitted: Request<'_>,
    cases: &[Case<'_>],
) -> Result<Conclusion, Error> {
    let plan = budget(approved)?;
    budget(submitted)?;
    if submitted != approved {
        return Err(Error::WrongInput);
    }
    if cases.len() != plan.count {
        return Err(Error::Coverage);
    }
    let mut remaining = plan.remaining;
    for (i, case) in cases.iter().enumerate() {
        if case.index != i {
            return Err(Error::Coverage);
        }
        let len = match case.evidence {
            Evidence::Model(m) => m.len(),
            Evidence::Cycle(c) => c.len(),
        };
        remaining = remaining.checked_sub(len).ok_or(Error::ResourceExhausted)?;
    }

    let arms = approved
        .rows
        .iter()
        .enumerate()
        .map(|(i, row)| compile(i, approved.variables.len(), row.any))
        .collect::<Result<Box<[_]>, _>>()?;
    let mut result = Conclusion::Unsat;
    let mut rows: Box<[_]> = approved
        .rows
        .iter()
        .zip(arms.iter())
        .map(|(row, choices)| difference::Row {
            label: row.label,
            role: row.role,
            formula: choices[0].tokens(),
        })
        .collect();
    for case in cases {
        let mut index = case.index;
        for (row, alternatives) in rows.iter_mut().zip(arms.iter()) {
            let choice = if row.role == Role::Disabled {
                0
            } else {
                let selected = index % alternatives.len();
                index /= alternatives.len();
                selected
            };
            row.formula = alternatives[choice].tokens();
        }
        if index != 0 {
            return Err(Error::Coverage);
        }
        // All branch formulas are receiver-generated from the matched input.
        let branch = difference::Request {
            source_manifest_sha256: approved.source_manifest_sha256,
            variables: approved.variables,
            rows: &rows,
        };
        let conclusion = difference::replay(branch, branch, case.evidence)
            .map_err(|e| Error::Branch(case.index, e))?;
        if let Evidence::Model(m) = case.evidence {
            if approved
                .rows
                .iter()
                .any(|r| r.role != Role::Disabled && !r.any.iter().any(|a| a.holds(m)))
            {
                return Err(Error::WrongModel(case.index));
            }
            result = conclusion;
        }
    }
    Ok(result)
}
