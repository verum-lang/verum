//! Replay the least closure of a finite propositional definite Horn program.
//!
//! The reviewer fixes the complete ground rule list, atom order, roots and
//! query independently. The manifest identifies external inputs; this checker
//! does not establish extraction, grounding, or the absence of omitted clauses.
//! No variables, substitutions, transition tables or solver results are used.
//!
//! Every trace step adds one fresh atom from the roots or an already supported
//! body. Thus the trace is contained in every model. Checking one absent
//! premise of *every* rule with an absent head proves the trace is itself a
//! model. Together the two checks prove equality with the least model.
use crate::admission::{MAX_BYTES, MAX_NODES};
use serde::Serialize;

pub const PROFILE: &str = "verum-finite-horn/1";

pub fn checker_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum finite Horn closure v1");
    h.update(include_bytes!("horn_finite.rs"));
    for limit in [MAX_BYTES, MAX_NODES] {
        h.update(&(limit as u64).to_le_bytes());
    }
    h.finalize()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Rule<'a> {
    pub label: &'a str,
    /// Distinct atom positions. An empty conjunction is an explicit fact.
    pub body: &'a [usize],
    pub head: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Input<'a> {
    pub source_manifest_sha256: [u8; 32],
    pub revision: &'a str,
    pub atoms: &'a [&'a str],
    pub roots: &'a [usize],
    pub rules: &'a [Rule<'a>],
    pub target: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Step {
    pub atom: usize,
    /// None for an explicit root. Otherwise an index in the approved rules.
    pub rule: Option<usize>,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Evidence<'a> {
    pub input: Input<'a>,
    /// Topological order of the complete reached set, including every root.
    pub trace: &'a [Step],
    /// One slot per rule. None exactly for a reached head. Otherwise the
    /// position of a missing premise *within that rule's ordered body*.
    pub blocked: &'a [Option<usize>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Failure {
    ResourceExhausted,
    InvalidScope,
    InputMismatch,
    InvalidStep { step: usize },
    MissingSupport { step: usize, premise: usize },
    MissingRoot { atom: usize },
    WrongCoverage,
    InvalidBlocker { rule: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Outcome {
    Reached,
    Absent,
}

#[derive(Debug)]
pub struct Approved<'a> {
    input: Input<'a>,
    nodes: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked<'a> {
    input: Input<'a>,
    reached: Box<[bool]>,
}
impl<'a> Checked<'a> {
    pub fn input(&self) -> Input<'a> {
        self.input
    }
    pub fn outcome(&self) -> Outcome {
        if self.reached[self.input.target] {
            Outcome::Reached
        } else {
            Outcome::Absent
        }
    }
    pub fn contains(&self, atom: usize) -> Option<bool> {
        self.reached.get(atom).copied()
    }
}

impl Input<'_> {
    // Reject excessive counts before iterating variable-size rows, comparing
    // inputs, sorting symbols or allocating any atom-indexed storage.
    fn bound(self, limit: usize, steps: usize, blocked: usize) -> Result<usize, Failure> {
        let mut nodes = limit.min(MAX_NODES);
        for n in [
            1,
            self.atoms.len(),
            self.rules.len(),
            self.roots.len(),
            steps,
            blocked,
        ]
        .into_iter()
        .chain(self.rules.iter().map(|r| r.body.len()))
        {
            nodes = nodes.checked_sub(n).ok_or(Failure::ResourceExhausted)?;
        }
        let mut bytes = MAX_BYTES;
        for n in [self.source_manifest_sha256.len(), self.revision.len()]
            .into_iter()
            .chain(self.atoms.iter().map(|s| s.len()))
            .chain(self.rules.iter().map(|r| r.label.len()))
        {
            bytes = bytes.checked_sub(n).ok_or(Failure::ResourceExhausted)?;
        }
        Ok(limit.min(MAX_NODES) - nodes)
    }
}

fn distinct<'a>(names: impl Iterator<Item = &'a str>) -> bool {
    let mut names: Box<[_]> = names.collect();
    names.sort_unstable_by_key(|s| (s.len(), *s));
    names.first() != Some(&"") && names.windows(2).all(|w| w[0] != w[1])
}

/// Admission checks an ordered inventory, independently of any submitted
/// trace. Labels are unique within each namespace. Parallel rules are legal.
pub fn approve<'a>(input: Input<'a>) -> Result<Approved<'a>, Failure> {
    let nodes = input.bound(MAX_NODES, 0, 0)?;
    let n = input.atoms.len();
    if input.revision.is_empty()
        || input.target >= n
        || input.roots.len() > n
        || !distinct(input.atoms.iter().copied())
        || !distinct(input.rules.iter().map(|r| r.label))
    {
        return Err(Failure::InvalidScope);
    }
    // One stamp table for the roots and all bodies, with no per-rule clearing.
    let mut seen = vec![usize::MAX; n];
    for (stamp, body) in std::iter::once(input.roots)
        .chain(input.rules.iter().map(|r| r.body))
        .enumerate()
    {
        for &arg in body {
            if arg >= n || std::mem::replace(&mut seen[arg], stamp) == stamp {
                return Err(Failure::InvalidScope);
            }
        }
    }
    if input.rules.iter().any(|r| r.head >= n) {
        return Err(Failure::InvalidScope);
    }
    Ok(Approved { input, nodes })
}

impl<'a> Approved<'a> {
    pub fn replay(&self, evidence: &Evidence<'_>) -> Result<Checked<'a>, Failure> {
        self.replay_with_limit(evidence, MAX_NODES)
    }

    /// Charge one query, each atom, root, rule, premise, trace step and
    /// blocker slot. The independent text limit applies to both inputs.
    pub fn replay_with_limit(
        &self,
        evidence: &Evidence<'_>,
        limit: usize,
    ) -> Result<Checked<'a>, Failure> {
        let input = self.input;
        if limit
            .min(MAX_NODES)
            .checked_sub(self.nodes)
            .and_then(|left| left.checked_sub(evidence.trace.len()))
            .is_none_or(|left| left < evidence.blocked.len())
        {
            return Err(Failure::ResourceExhausted);
        }
        evidence
            .input
            .bound(limit, evidence.trace.len(), evidence.blocked.len())?;
        if input != evidence.input {
            return Err(Failure::InputMismatch);
        }
        if evidence.blocked.len() != input.rules.len() {
            return Err(Failure::WrongCoverage);
        }
        let mut roots = vec![false; input.atoms.len()];
        for &atom in input.roots {
            roots[atom] = true;
        }
        let mut reached = vec![false; input.atoms.len()].into_boxed_slice();
        for (step, &Step { atom, rule }) in evidence.trace.iter().enumerate() {
            let invalid = Failure::InvalidStep { step };
            if atom >= reached.len() || reached[atom] || roots[atom] != rule.is_none() {
                return Err(invalid);
            }
            if let Some(index) = rule {
                let r = input
                    .rules
                    .get(index)
                    .filter(|r| r.head == atom)
                    .ok_or(invalid)?;
                // The fresh-head guard ensures no body is walked twice,
                // even for a malicious trace that reuses one long rule.
                for (premise, &p) in r.body.iter().enumerate() {
                    if !reached[p] {
                        return Err(Failure::MissingSupport { step, premise });
                    }
                }
            }
            reached[atom] = true;
        }
        for &atom in input.roots {
            if !reached[atom] {
                return Err(Failure::MissingRoot { atom });
            }
        }
        for (rule, (r, &slot)) in input.rules.iter().zip(evidence.blocked).enumerate() {
            let valid = match slot {
                None => reached[r.head],
                Some(j) => !reached[r.head] && r.body.get(j).is_some_and(|&p| !reached[p]),
            };
            if !valid {
                return Err(Failure::InvalidBlocker { rule });
            }
        }
        Ok(Checked { input, reached })
    }
}
