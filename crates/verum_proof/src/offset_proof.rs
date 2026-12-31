//! Finite positional fragment of OffsetProof.at_row and OffsetProof.joint_iff.
//! The reviewer fixes a complete token projection and admissible copy sites
//! independently of the witness. This checks both executions on every row.
//! It establishes neither tokenisation nor agreement with an external answer.

use crate::admission::{MAX_BYTES, MAX_NODES};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Anchor<'a> {
    /// Token coordinates count from zero. End lies just past the last token.
    Start,
    End,
    /// Exactly one byte-for-byte occurrence in the same projected reply.
    Token(&'a str),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rule<'a> {
    pub anchor: Anchor<'a>,
    pub offset: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row<'a> {
    pub owner: &'a str,
    pub tokens: &'a [&'a str],
    /// All admissible starts for the common width, in increasing order.
    pub legal: &'a [usize],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Input<'a> {
    /// Exact source manifest, observation scope and projection contract.
    pub scope: &'a str,
    pub revision: &'a str,
    pub projection: &'a str,
    /// Physical occurrence ID is the original position, even for equal rows.
    pub rows: &'a [Row<'a>],
    pub width: usize,
    pub rules: [Rule<'a>; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Goal<'a> {
    Finite(Input<'a>),
    SourceProjection,
    ExternalAnswer,
    AllRows,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Same,
    /// First differing physical row and the two legal starts, in rule order.
    Different {
        row: usize,
        starts: [usize; 2],
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Evidence<'a> {
    pub input: Input<'a>,
    /// One pair of actual token addresses per row, in the original order.
    pub sites: &'a [[usize; 2]],
    pub claim: Outcome,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Unsupported,
    ResourceExhausted,
    InputMismatch,
    InvalidSites,
    WrongOutcome,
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
    fn bound(self, pairs: usize) -> Result<(), Failure> {
        let mut nodes = MAX_NODES;
        let mut bytes = MAX_BYTES;
        let debit = |room: &mut usize, cost| {
            *room = room.checked_sub(cost).ok_or(Failure::ResourceExhausted)?;
            Ok::<(), Failure>(())
        };
        debit(&mut nodes, pairs)?;
        debit(&mut nodes, self.rows.len())?;
        for text in [self.scope, self.revision, self.projection] {
            debit(&mut bytes, text.len())?;
        }
        for rule in self.rules {
            if let Anchor::Token(token) = rule.anchor {
                debit(&mut bytes, token.len())?;
            }
        }
        for row in self.rows {
            debit(&mut nodes, row.tokens.len())?;
            debit(&mut nodes, row.legal.len())?;
            debit(&mut bytes, row.owner.len())?;
            for token in row.tokens {
                debit(&mut bytes, token.len())?;
            }
        }
        Ok(())
    }
}

impl Row<'_> {
    fn locate(self, anchor: Anchor<'_>) -> Result<usize, Failure> {
        match anchor {
            Anchor::Start => Ok(0),
            Anchor::End => Ok(self.tokens.len()),
            Anchor::Token(key) => {
                let mut positions = self
                    .tokens
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &token)| (token == key).then_some(i));
                let only = positions.next().ok_or(Failure::Unsupported)?;
                if positions.next().is_some() {
                    return Err(Failure::Unsupported);
                }
                Ok(only)
            }
        }
    }

    fn execute(self, rules: [Rule<'_>; 2], width: usize) -> Result<[usize; 2], Failure> {
        let last = self
            .tokens
            .len()
            .checked_sub(width)
            .ok_or(Failure::Unsupported)?;
        if self.owner.is_empty()
            || self.tokens.contains(&"")
            || self.legal.windows(2).any(|w| w[0] >= w[1])
            || self.legal.last().is_none_or(|&i| i > last)
        {
            return Err(Failure::Unsupported);
        }
        // Bounded token positions and i64 offsets fit exactly in signed i128,
        // including the difference between the two extreme offsets.
        let [left, right] = rules;
        let p = self.locate(left.anchor)? as i128;
        let q = self.locate(right.anchor)? as i128;
        let a = i128::from(left.offset);
        let b = i128::from(right.offset);
        let legal = |site| {
            usize::try_from(site)
                .ok()
                .filter(|i| self.legal.binary_search(i).is_ok())
                .ok_or(Failure::Unsupported)
        };
        let sites = [legal(p + a)?, legal(q + b)?];
        if (sites[0] == sites[1]) != (q - p == a - b) {
            return Err(Failure::InvalidSites);
        }
        Ok(sites)
    }
}

/// Fix the goal before obtaining evidence. A difference needs two live
/// readers on the entire table, including rows after the first witness.
pub fn replay<'a>(goal: Goal<'a>, evidence: &Evidence<'_>) -> Result<CheckedFinite<'a>, Failure> {
    let Goal::Finite(input) = goal else {
        return Err(Failure::Unsupported);
    };
    input.bound(evidence.sites.len())?;
    evidence.input.bound(evidence.sites.len())?;
    if input != evidence.input {
        return Err(Failure::InputMismatch);
    }
    if input.rows.is_empty()
        || input.width == 0
        || [input.scope, input.revision, input.projection].contains(&"")
    {
        return Err(Failure::Unsupported);
    }
    let mut outcome = Outcome::Same;
    let mut valid = evidence.sites.len() == input.rows.len();
    for (row, reply) in input.rows.iter().enumerate() {
        let starts = reply.execute(input.rules, input.width)?;
        valid &= evidence.sites.get(row) == Some(&starts);
        if outcome == Outcome::Same && starts[0] != starts[1] {
            outcome = Outcome::Different { row, starts };
        }
    }
    if !valid {
        return Err(Failure::InvalidSites);
    }
    if outcome != evidence.claim {
        return Err(Failure::WrongOutcome);
    }
    Ok(CheckedFinite { input, outcome })
}
