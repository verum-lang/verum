//! Finite reachability over an independently fixed observation inventory.
//!
//! Approve the whole ordered input before receiving a witness. All IDs are
//! original positions, even for equal observations or parallel edges. A
//! basis requires every listed address on both endpoints. Withdrawing one
//! observation therefore disables each dependent edge, without renumbering.
//!
//! Vertex records, field names, projection, kind and both revisions are
//! opaque. The caller owns the association of observations with raw records,
//! applicability of each declared relation and completeness of the inventory.
//! In particular, Kind::Owner does not imply equality of raw owners here.
//! The separate graph_bases profile checks that document-specific predicate.
//! This API addresses arbitrary supplied text fields and disclaims extraction.
//! Pin this checker and the entire input independently of the proof source.
use std::borrow::Cow;

use crate::{
    admission::{MAX_BYTES, MAX_NODES},
    graph_provenance::{self as graph, Failure as G, Proof},
};

pub fn checker_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum finite addressed observations v1");
    h.update(graph::checker_identity().as_bytes());
    h.update(include_bytes!("graph_observations.rs"));
    h.finalize()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coverage {
    /// The reviewer asserts the finite inventory is exhaustive for this
    /// scope, source revision, projection and representation revision.
    /// No witness can upgrade Open to Closed.
    Closed,
    /// Known active edges are sound but further edges may exist. The set
    /// of vertices and targets is fixed. Only positive paths can be issued.
    Open,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Available,
    /// Addressable, but permission to use the observation is unresolved.
    Pending,
    Revoked,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Observation<'a> {
    pub vertex: usize,
    pub field: &'a str,
    pub text: &'a str,
    pub status: Status,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Address {
    pub observation: usize,
    /// Nonempty half-open interval in the declared units of the graph.
    pub start: usize,
    pub end: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Basis<'a> {
    pub edge: usize,
    pub from: &'a [Address],
    pub to: &'a [Address],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Input<'a> {
    /// Includes source scope, source revision, projection ID, units,
    /// vertices, edges, query and optional individual edge withdrawal.
    pub graph: graph::Input<'a>,
    /// Independent of graph.revision, which identifies the source snapshot.
    /// Changes of field layout or meaning require a fresh external approval.
    pub representation_revision: &'a str,
    pub coverage: Coverage,
    pub observations: &'a [Observation<'a>],
    pub bases: &'a [Basis<'a>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Graph(G),
    Incomplete,
}

impl From<G> for Failure {
    fn from(value: G) -> Self {
        Self::Graph(value)
    }
}

/// A successful finite judgment retains the exact externally approved
/// snapshot, including revoked and untraversed evidence. Fields are private
/// so a bare graph outcome cannot stand in for this stronger judgment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checked<'a> {
    input: Input<'a>,
    outcome: graph::Outcome,
}

impl<'a> Checked<'a> {
    pub fn input(self) -> Input<'a> {
        self.input
    }
    pub fn outcome(self) -> graph::Outcome {
        self.outcome
    }
}

impl Input<'_> {
    // Bound both descriptions before equality or any indexed projection.
    fn bound(self, witness: usize) -> Result<(), G> {
        let g = self.graph;
        let mut nodes = MAX_NODES;
        for count in [
            1,
            g.vertices.len(),
            g.edges.len(),
            g.targets.len(),
            self.observations.len(),
            self.bases.len(),
            witness,
        ]
        .into_iter()
        .chain(self.bases.iter().flat_map(|b| [b.from.len(), b.to.len()]))
        {
            nodes = nodes.checked_sub(count).ok_or(G::ResourceExhausted)?;
        }
        let mut bytes = MAX_BYTES;
        for text in [
            g.scope,
            g.revision,
            g.projection,
            g.units,
            self.representation_revision,
        ]
        .into_iter()
        .chain(g.vertices.iter().copied())
        .chain(self.observations.iter().flat_map(|o| [o.field, o.text]))
        {
            bytes = bytes.checked_sub(text.len()).ok_or(G::ResourceExhausted)?;
        }
        Ok(())
    }
}

#[derive(Debug)]
pub struct Approved<'a> {
    input: Input<'a>,
    // Indexed by the original physical edge ID, including revoked edges.
    status: Box<[Status]>,
    // Cuts only name vertices. No remapping is permitted for path witnesses.
    cut_edges: Option<Cow<'a, [graph::Edge]>>,
}

/// Validate all physical addresses, including unused and revoked edges.
/// Time is linear in the bounded input and its text. Each address looks
/// up one observation. No inventory search or graph search is performed.
pub fn approve<'a>(input: Input<'a>) -> Result<Approved<'a>, G> {
    input.bound(0)?;
    let g = input.graph;
    let n = g.vertices.len();
    // Reject shape and ID errors before decoding any field. Positions,
    // not the possibly equal observation payloads, are the occurrence IDs.
    if input.representation_revision.is_empty()
        || [g.scope, g.revision, g.projection].contains(&"")
        || g.start >= n
        || g.targets.len() > n
        || g.revoked.is_some_and(|id| id >= g.edges.len())
        || g.vertices.contains(&"")
        || input.bases.len() != g.edges.len()
        || input
            .bases
            .iter()
            .zip(g.edges)
            .enumerate()
            .any(|(id, (b, e))| {
                b.edge != id || b.from.is_empty() || b.to.is_empty() || e.from >= n || e.to >= n
            })
        || input
            .observations
            .iter()
            .any(|o| o.vertex >= n || o.field.is_empty())
    {
        return Err(G::InvalidScope);
    }
    {
        let mut seen = vec![false; n];
        for &t in g.targets {
            if t >= n || std::mem::replace(&mut seen[t], true) {
                return Err(G::InvalidScope);
            }
        }
    }

    // UTF-8 uses borrowed boundaries. For UTF-16 cache only the forbidden
    // split points of each referenced field, at most once per occurrence.
    let mut utf16 = match g.units {
        "UTF-8" => None,
        "UTF-16" => Some(vec![None::<Box<[bool]>>; input.observations.len()]),
        _ => return Err(G::Unsupported),
    };
    let status = input
        .bases
        .iter()
        .zip(g.edges)
        .enumerate()
        .map(|(id, (basis, edge))| {
            let mut state = if g.revoked == Some(id) {
                Status::Revoked
            } else {
                Status::Available
            };
            for (side, vertex) in [(basis.from, edge.from), (basis.to, edge.to)] {
                for a in side {
                    let o = input
                        .observations
                        .get(a.observation)
                        .ok_or(G::InvalidScope)?;
                    // UTF-16 code units never outnumber UTF-8 bytes.
                    if o.vertex != vertex || a.start >= a.end || a.end > o.text.len() {
                        return Err(G::InvalidScope);
                    }
                    let valid = if let Some(cache) = &mut utf16 {
                        let split = cache[a.observation].get_or_insert_with(|| {
                            o.text
                                .encode_utf16()
                                .map(|unit| matches!(unit, 0xdc00..=0xdfff))
                                .collect()
                        });
                        a.end <= split.len()
                            && !split[a.start]
                            && !split.get(a.end).copied().unwrap_or(false)
                    } else {
                        o.text.is_char_boundary(a.start) && o.text.is_char_boundary(a.end)
                    };
                    if !valid {
                        return Err(G::InvalidScope);
                    }
                    match o.status {
                        Status::Revoked => state = Status::Revoked,
                        Status::Pending if state != Status::Revoked => state = Status::Pending,
                        _ => {}
                    }
                }
            }
            Ok(state)
        })
        .collect::<Result<Box<[_]>, G>>()?;
    drop(utf16);
    // Build at most one projected edge list per approval, and only for a
    // complete inventory with withdrawals. Keep parallel edges distinct.
    let cut_edges: Option<Cow<'a, [graph::Edge]>> =
        if input.coverage == Coverage::Open || status.contains(&Status::Pending) {
            None
        } else if status.contains(&Status::Revoked) {
            Some(Cow::Owned(
                g.edges
                    .iter()
                    .zip(status.iter())
                    .filter_map(|(&e, &s)| (s == Status::Available).then_some(e))
                    .collect(),
            ))
        } else {
            Some(Cow::Borrowed(g.edges))
        };
    Ok(Approved {
        input,
        status,
        cut_edges,
    })
}

impl<'a> Approved<'a> {
    /// Compare the raw observation, basis and query before using a projection.
    /// No search takes place. Only an accepted cut establishes separation.
    pub fn replay(&self, supplied: Input<'_>, proof: Proof<'_>) -> Result<Checked<'a>, Failure> {
        let len = match proof {
            Proof::Path(p) => p.len(),
            Proof::Cut(c) => c.len(),
        };
        supplied.bound(len)?;
        if self.input != supplied {
            return Err(G::InputMismatch.into());
        }
        let goal = self.input.graph;
        let outcome = match proof {
            Proof::Path(path) => {
                // First reject malformed walks, even if some step is pending.
                let checked = graph::replay(
                    graph::Goal::Finite(goal),
                    &graph::Evidence {
                        input: supplied.graph,
                        proof,
                    },
                )?;
                let mut pending = false;
                for &[id, _] in path {
                    match self.status.get(id) {
                        Some(Status::Available) => {}
                        Some(Status::Pending) => pending = true,
                        _ => return Err(G::InvalidPath.into()),
                    }
                }
                if pending {
                    return Err(Failure::Incomplete);
                }
                checked.outcome()
            }
            Proof::Cut(_) => {
                let edges = self.cut_edges.as_deref().ok_or(Failure::Incomplete)?;
                let projected = graph::Input {
                    edges,
                    revoked: None,
                    ..goal
                };
                let input = graph::Input {
                    edges,
                    revoked: None,
                    ..supplied.graph
                };
                graph::replay(
                    graph::Goal::Finite(projected),
                    &graph::Evidence { input, proof },
                )?
                .outcome()
            }
        };
        Ok(Checked {
            input: self.input,
            outcome,
        })
    }
}
