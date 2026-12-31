//! A sufficient inductive certificate for *all* finite successful continuations
//! of the left machine. No fixed word or search horizon is part of this goal.
//!
//! An entry (s,t,r) denotes every natural residual u >= r at that pair.
//! Starting with the approved credit, each successful left step must have a
//! right step with the same observable answer. Closure at r implies closure
//! at u by monotonicity. Thus the residual credit + total_left - total_right
//! remains nonnegative after every prefix, including arbitrarily many loops.
//! The proof uses no bound on cumulative cost or on the residual.
//!
//! Only the supplied finite deterministic tables and exact input alphabet are
//! in scope. Source extraction and the decision to close both inventories are
//! external. Rejecting evidence does not refute the continuation property.
use crate::{
    admission::{MAX_BYTES, MAX_NODES},
    transition_table::{self, Answer, Cell, Side, Table},
};

pub const PROFILE: &str = "verum-credit-invariant/1";

/// Structural checker identity. Pin the executable and approved inputs separately.
pub fn checker_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum continuation credit invariant v1");
    for source in [
        PROFILE,
        env!("CARGO_PKG_VERSION"),
        include_str!("transition_table.rs"),
        include_str!("credit_invariant.rs"),
    ] {
        h.update(&(source.len() as u64).to_le_bytes());
        h.update(source.as_bytes());
    }
    for limit in [MAX_NODES, MAX_BYTES] {
        h.update(&(limit as u64).to_le_bytes());
    }
    h.finalize()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coverage {
    Open,
    Closed,
}

/// Always ordered [left, right]. The receiver supplies its own approval
/// independently of the statement accompanying the candidate invariant.
#[derive(Clone, Copy, Debug)]
pub struct Statement<'a> {
    pub source_manifest_sha256: [u8; 32],
    pub revision: &'a str,
    pub coverage: [Coverage; 2],
    pub tables: [Table<'a>; 2],
    pub credit: u64,
}

/// Canonical, strictly increasing pair keys. No bound on omitted pairs
/// is needed: the initial pair and every required successor must be present.
#[derive(Clone, Copy, Debug)]
pub struct Bound<'a> {
    pub pair: [&'a str; 2],
    pub minimum: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    ResourceExhausted,
    OpenInventory,
    ScopeMismatch,
    Tables(transition_table::Failure),
    UnorderedOrDuplicate,
    UnknownPair(usize),
    NoInitialPair,
    InitialCredit,
    NoInitialStep,
    /// Indices into the submitted invariant and the approved input alphabet.
    Missing {
        pair: usize,
        input: usize,
    },
    Changed {
        pair: usize,
        input: usize,
    },
    NotClosed {
        pair: usize,
        input: usize,
    },
    Insufficient {
        pair: usize,
        input: usize,
    },
}

/// Concrete witness that a successful nonempty continuation exists.
#[derive(Debug, PartialEq, Eq)]
pub struct FirstStep<'a> {
    pub input: usize,
    pub answer: Answer<'a>,
    pub after: [&'a str; 2],
    pub residual: u128,
}

/// Issued only after checking the entire relation, including unvisited branches.
#[derive(Debug)]
pub struct Checked<'a> {
    approved: Statement<'a>,
    first: FirstStep<'a>,
    transitions: usize,
}

impl<'a> Checked<'a> {
    pub fn statement(&self) -> Statement<'a> {
        self.approved
    }
    pub fn first(&self) -> &FirstStep<'a> {
        &self.first
    }
    /// Successful left steps across all invariant pairs, not a path length.
    pub fn transitions(&self) -> usize {
        self.transitions
    }
}

pub fn replay<'a>(
    approved: Statement<'a>,
    submitted: Statement<'_>,
    invariant: &[Bound<'_>],
) -> Result<Checked<'a>, Failure> {
    replay_with_limit(approved, submitted, invariant, MAX_NODES)
}

/// The caller may lower the cap on pair × input obligations. Table admission
/// has its own limits. Charge repeated key and result bytes too, before lookup.
pub fn replay_with_limit<'a>(
    approved: Statement<'a>,
    submitted: Statement<'_>,
    invariant: &[Bound<'_>],
    limit: usize,
) -> Result<Checked<'a>, Failure> {
    use Failure::*;
    let mut bytes = MAX_BYTES;
    let mut charge = |word: &str| {
        bytes = bytes.checked_sub(word.len()).ok_or(ResourceExhausted)?;
        Ok::<(), Failure>(())
    };
    for statement in [approved, submitted] {
        charge(statement.revision)?;
        if statement.coverage != [Coverage::Closed; 2] {
            return Err(OpenInventory);
        }
    }
    if approved.revision.is_empty()
        || approved.revision != submitted.revision
        || approved.source_manifest_sha256 != submitted.source_manifest_sha256
        || approved.credit != submitted.credit
    {
        return Err(ScopeMismatch);
    }
    let covered =
        transition_table::compare(approved.tables, submitted.tables).map_err(|e| match e {
            transition_table::Failure::ResourceExhausted => ResourceExhausted,
            other => Tables(other),
        })?;
    let alphabet = approved.tables[0].inputs;
    // Table admission guarantees a nonempty common alphabet.
    if invariant.len() > limit.min(MAX_NODES) / alphabet.len() {
        return Err(ResourceExhausted);
    }
    for row in invariant {
        for name in row.pair {
            charge(name)?;
        }
    }
    if invariant.windows(2).any(|p| p[0].pair >= p[1].pair) {
        return Err(UnorderedOrDuplicate);
    }
    let locate = |pair| invariant.binary_search_by(|bound| bound.pair.cmp(&pair));
    let start = locate(approved.tables.map(|t| t.initial)).map_err(|_| NoInitialPair)?;
    if invariant[start].minimum > approved.credit {
        return Err(InitialCredit);
    }
    let mut first = None;
    let mut transitions = 0;
    for (pair, bound) in invariant.iter().enumerate() {
        let [s, t] = bound.pair;
        for (input, &key) in alphabet.iter().enumerate() {
            for name in [s, t, key.history, key.question, key.action] {
                charge(name)?;
            }
            let left = covered
                .lookup(Side::Left, s, key)
                .ok_or(UnknownPair(pair))?;
            let right = covered
                .lookup(Side::Right, t, key)
                .ok_or(UnknownPair(pair))?;
            let Cell::Step {
                answer,
                cost: c,
                after: to_s,
            } = left
            else {
                continue;
            };
            let Cell::Step {
                answer: other,
                cost: d,
                after: to_t,
            } = right
            else {
                return Err(Missing { pair, input });
            };
            for reply in [answer, other] {
                if let Answer::Symbol(text) = reply {
                    charge(text)?;
                }
            }
            if answer != other {
                return Err(Changed { pair, input });
            }
            let after = [to_s, to_t];
            for name in after {
                charge(name)?;
            }
            let next = locate(after).map_err(|_| NotClosed { pair, input })?;
            // Both sides are sums of two u64 inputs; no signed conversion,
            // subtraction at zero or saturating credit on a refund.
            if u128::from(bound.minimum) + u128::from(c)
                < u128::from(d) + u128::from(invariant[next].minimum)
            {
                return Err(Insufficient { pair, input });
            }
            transitions += 1;
            if pair == start && first.is_none() {
                let residual = u128::from(approved.credit) + u128::from(c) - u128::from(d);
                first = Some(FirstStep {
                    input,
                    answer,
                    after,
                    residual,
                });
            }
        }
    }
    Ok(Checked {
        approved,
        first: first.ok_or(NoInitialStep)?,
        transitions,
    })
}
