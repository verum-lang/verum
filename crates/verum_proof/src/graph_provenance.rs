//! Finite reachability in an externally fixed undirected multigraph.
//!
//! The reviewer supplies the complete projection before inspecting evidence.
//! Extraction, agreement of sources with their edge kinds, historical scoring
//! and general graph theorems are outside this judgment. Only a successful
//! replay establishes either outcome. An invalid path never proves separation.
use crate::admission::{MAX_BYTES, MAX_NODES};
use serde::Serialize;

pub const PROFILE: &str = "verum-finite-graph/1";

/// Pin this checker separately from the native term checker and the input.
/// Consumers still pin the executable and its dependency build independently.
pub fn checker_identity() -> blake3::Hash {
    let mut hash = blake3::Hasher::new_derive_key("Verum finite graph replay v1");
    for part in [
        PROFILE,
        env!("CARGO_PKG_VERSION"),
        include_str!("graph_provenance.rs"),
    ] {
        hash.update(&(part.len() as u64).to_le_bytes());
        hash.update(part.as_bytes());
    }
    for limit in [MAX_NODES, MAX_BYTES] {
        hash.update(&(limit as u64).to_le_bytes());
    }
    hash.finalize()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[repr(u8)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    Owner = 0,
    Copy = 1,
    Context = 2,
}

/// Traversal is undirected. The supplied orientation and kind remain binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Edge {
    pub kind: Kind,
    pub from: usize,
    pub to: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Input<'a> {
    /// Exact source manifest identifier, including the observation scope.
    pub scope: &'a str,
    pub revision: &'a str,
    pub projection: &'a str,
    pub units: &'a str,
    /// Canonical source records in order, including unavailable offers.
    /// The adapter owns their injective encoding. IDs are original positions.
    pub vertices: &'a [&'a str],
    /// Position is the physical edge ID, including parallel edges and loops.
    pub edges: &'a [Edge],
    pub start: usize,
    pub targets: &'a [usize],
    /// Exclude this single ID from traversal without renumbering anything.
    pub revoked: Option<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Goal<'a> {
    Finite(Input<'a>),
    SourceProjection,
    AllGraphs,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Proof<'a> {
    /// Ordered pairs [edge ID, next vertex]. A walk may revisit vertices.
    Path(&'a [[usize; 2]]),
    /// Unordered set of vertices on the start side.
    Cut(&'a [usize]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Evidence<'a> {
    pub input: Input<'a>,
    pub proof: Proof<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Outcome {
    Reachable { end: usize },
    Separated,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Failure {
    Unsupported,
    ResourceExhausted,
    InvalidScope,
    InputMismatch,
    InvalidPath,
    InvalidCut,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedFinite<'a> {
    input: Input<'a>,
    outcome: Outcome,
}

impl<'a> CheckedFinite<'a> {
    pub fn input(&self) -> Input<'a> {
        self.input
    }

    pub fn outcome(&self) -> Outcome {
        self.outcome
    }
}

impl Input<'_> {
    fn bound(self, limit: usize, proof_len: usize) -> Result<(), Failure> {
        let mut room = limit.min(MAX_NODES);
        for count in [
            1,
            self.vertices.len(),
            self.edges.len(),
            self.targets.len(),
            proof_len,
        ] {
            room = room.checked_sub(count).ok_or(Failure::ResourceExhausted)?;
        }
        let mut bytes = MAX_BYTES;
        for text in [self.scope, self.revision, self.projection, self.units]
            .into_iter()
            .chain(self.vertices.iter().copied())
        {
            bytes = bytes
                .checked_sub(text.len())
                .ok_or(Failure::ResourceExhausted)?;
        }
        Ok(())
    }

    fn active(self, id: usize) -> bool {
        self.revoked != Some(id)
    }

    fn path(self, steps: &[[usize; 2]]) -> Result<Outcome, Failure> {
        let mut at = self.start;
        for &[id, next] in steps {
            let edge = self.edges.get(id).ok_or(Failure::InvalidPath)?;
            if !self.active(id)
                || !((at == edge.from && next == edge.to) || (at == edge.to && next == edge.from))
            {
                return Err(Failure::InvalidPath);
            }
            at = next;
        }
        if !self.targets.contains(&at) {
            return Err(Failure::InvalidPath);
        }
        Ok(Outcome::Reachable { end: at })
    }

    fn cut(self, side: &[usize], bits: &mut [u64]) -> Result<Outcome, Failure> {
        bits.fill(0);
        if !mark_distinct(bits, self.vertices.len(), side) {
            return Err(Failure::InvalidCut);
        }
        let inside = |v: usize| bits[v / 64] & (1 << (v % 64)) != 0;
        // The start and every target and endpoint were checked before use.
        // Closure must hold for every retained edge, including parallel ones.
        if !inside(self.start)
            || self.targets.iter().any(|&t| inside(t))
            || self
                .edges
                .iter()
                .enumerate()
                .any(|(id, e)| self.active(id) && inside(e.from) != inside(e.to))
        {
            return Err(Failure::InvalidCut);
        }
        Ok(Outcome::Separated)
    }
}

fn mark_distinct(bits: &mut [u64], n: usize, set: &[usize]) -> bool {
    for &v in set {
        if v >= n {
            return false;
        }
        let bit = 1 << (v % 64);
        let word = &mut bits[v / 64];
        if *word & bit != 0 {
            return false;
        }
        *word |= bit;
    }
    true
}

pub fn replay<'a>(goal: Goal<'a>, evidence: &Evidence<'_>) -> Result<CheckedFinite<'a>, Failure> {
    replay_with_limit(goal, evidence, MAX_NODES)
}

/// Budget one query, each vertex, edge, target and witness entry. Both
/// descriptions of the same obligation must independently fit this limit.
/// Text is additionally bounded by MAX_BYTES. No search or recursion occurs.
pub fn replay_with_limit<'a>(
    goal: Goal<'a>,
    evidence: &Evidence<'_>,
    limit: usize,
) -> Result<CheckedFinite<'a>, Failure> {
    let Goal::Finite(input) = goal else {
        return Err(Failure::Unsupported);
    };
    let len = match evidence.proof {
        Proof::Path(steps) => steps.len(),
        Proof::Cut(side) => side.len(),
    };
    input.bound(limit, len)?;
    evidence.input.bound(limit, len)?;
    if input != evidence.input {
        return Err(Failure::InputMismatch);
    }
    let n = input.vertices.len();
    let mut scratch = [0u64; MAX_NODES.div_ceil(64)];
    let bits = &mut scratch[..n.div_ceil(64)];
    if input.start >= n
        || input.revoked.is_some_and(|id| id >= input.edges.len())
        || [input.scope, input.revision, input.projection, input.units].contains(&"")
        || input.vertices.contains(&"")
        || input.edges.iter().any(|e| e.from >= n || e.to >= n)
        || !mark_distinct(bits, n, input.targets)
    {
        return Err(Failure::InvalidScope);
    }
    let outcome = match evidence.proof {
        Proof::Path(steps) => input.path(steps)?,
        Proof::Cut(side) => input.cut(side, bits)?,
    };
    Ok(CheckedFinite { input, outcome })
}
