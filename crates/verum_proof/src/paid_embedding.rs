//! Strictly increasing maps between two complete ASCII word sequences.
//! The caller approves every allowed pair before receiving the witness.
//! No inference of the relation, constraints between pairs, or GST rule replay.
use crate::paid_suffix::Span;

const WIDTH: usize = 128;

pub const PROFILE: &str = "verum-ascii-monotone-embedding/1";
/// Each direction inspects each destination position at most once.
pub const MAX_STEPS: usize = 2 * WIDTH;

#[derive(Clone, Copy)]
pub struct Sequence<'a> {
    pub owner: &'a str,
    /// One nonempty ASCII word sequence with optional final '?'.
    pub text: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cell {
    Unknown,
    Forbidden,
    Allowed,
}

#[derive(Clone, Copy)]
pub struct Plan<'a> {
    pub left: Sequence<'a>,
    pub right: Sequence<'a>,
    /// Exactly one cell per pair, left-major, in physical word order.
    pub relation: &'a [Cell],
    pub closed: bool,
}

/// Half-open byte offsets within the corresponding raw sequence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Image {
    pub left: Span,
    pub right: Span,
}

#[derive(Clone, Copy)]
pub enum Witness<'a> {
    Missing,
    Full(&'a [Image]),
    /// Maximal greedy prefix (earliest) or suffix (latest), always in
    /// increasing source order. 'at' is the first unmatched source word
    /// encountered in that direction, never inferred from truncation.
    Blocked {
        path: &'a [Image],
        at: Span,
    },
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub pin: [u8; 32],
    pub earliest: Witness<'a>,
    pub latest: Witness<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Earliest,
    Latest,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Unsupported,
    Incomplete,
    ExtraCells,
    Approval,
    Limit,
    Budget,
    Mismatch(Direction),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Impossible {
        forward: Span,
        backward: Span,
    },
    Unique,
    Ambiguous {
        at: Span,
        earliest: Span,
        latest: Span,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checked {
    pub pin: [u8; 32],
    pub outcome: Outcome,
    pub steps: usize,
}

impl Sequence<'_> {
    fn parse(self) -> Result<Box<[Span]>, Failure> {
        if self.text.len() > 4096 || self.owner.len() > 1024 {
            return Err(Failure::Limit);
        }
        let text = self.text.trim_ascii_end();
        let body = text.strip_suffix('?').unwrap_or(text);
        if !self.owner.is_ascii()
            || self.owner.trim_ascii().is_empty()
            || body.trim_ascii().is_empty()
            || !body
                .bytes()
                .all(|b| b.is_ascii_alphabetic() || b.is_ascii_whitespace())
        {
            return Err(Failure::Unsupported);
        }
        if body.split_ascii_whitespace().count() > WIDTH {
            return Err(Failure::Limit);
        }
        // The spans refer to the raw input, including any leading whitespace.
        Ok(body
            .split_ascii_whitespace()
            .map(|word| {
                let start = word.as_ptr().addr() - body.as_ptr().addr();
                Span {
                    start,
                    end: start + word.len(),
                }
            })
            .collect())
    }
}

struct Input<'a> {
    left: Box<[Span]>,
    right: Box<[Span]>,
    relation: &'a [Cell],
    pin: [u8; 32],
}

impl<'a> Plan<'a> {
    /// For the independent registrar. No witness or execution budget enters
    /// this identifier. Open, partial or unsupported plans cannot be approved.
    pub fn pin(self) -> Result<[u8; 32], Failure> {
        Ok(self.input()?.pin)
    }

    fn input(self) -> Result<Input<'a>, Failure> {
        if self.relation.len() > WIDTH * WIDTH {
            return Err(Failure::Limit);
        }
        let left = self.left.parse()?;
        let right = self.right.parse()?;
        let size = left.len() * right.len();
        if !self.closed || self.relation.len() < size {
            return Err(Failure::Incomplete);
        }
        if self.relation.len() != size {
            return Err(Failure::ExtraCells);
        }
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        for seq in [self.left, self.right] {
            for value in [seq.owner, seq.text] {
                h.update(&(value.len() as u64).to_le_bytes());
                h.update(value.as_bytes());
            }
        }
        for cell in self.relation {
            h.update(&[match cell {
                Cell::Unknown => return Err(Failure::Incomplete),
                Cell::Forbidden => 0,
                Cell::Allowed => 1,
            }]);
        }
        Ok(Input {
            left,
            right,
            relation: self.relation,
            pin: h.finalize().into(),
        })
    }
}

impl Input<'_> {
    // By induction the earliest greedy image of i is <= f(i) for any
    // feasible map f: all later positions remain available to the next row.
    // Reverse both orders for the upper bound. Exhaustion proves impossibility.
    fn extreme<'w>(
        &self,
        side: Direction,
        witness: Witness<'w>,
        remaining: &mut usize,
    ) -> Result<(&'w [Image], Option<Span>), Failure> {
        let (path, blocked) = match witness {
            Witness::Missing => return Err(Failure::Incomplete),
            Witness::Full(path) => (path, None),
            Witness::Blocked { path, at } => (path, Some(at)),
        };
        if path.len() > WIDTH {
            return Err(Failure::Limit);
        }
        if blocked.is_none() && path.len() < self.left.len() {
            return Err(Failure::Incomplete);
        }
        let index = |len: usize, i: usize| match side {
            Direction::Earliest => i,
            Direction::Latest => len - 1 - i,
        };
        let mut cursor = 0;
        let n = self.right.len();
        for step in 0..self.left.len() {
            let i = index(self.left.len(), step);
            let left = self.left[i];
            let right = loop {
                if cursor == n {
                    if path.len() == step && blocked == Some(left) {
                        return Ok((path, Some(left)));
                    }
                    return Err(Failure::Mismatch(side));
                }
                *remaining = remaining.checked_sub(1).ok_or(Failure::Budget)?;
                let j = index(n, cursor);
                cursor += 1;
                if self.relation[i * n + j] == Cell::Allowed {
                    break self.right[j];
                }
            };
            if path.len() <= step {
                return Err(Failure::Mismatch(side));
            }
            if path[index(path.len(), step)] != (Image { left, right }) {
                return Err(Failure::Mismatch(side));
            }
        }
        if blocked.is_some() || path.len() != self.left.len() {
            return Err(Failure::Mismatch(side));
        }
        Ok((path, None))
    }
}

/// Replay under an independently fixed plan pin. The step budget charges
/// relation probes during both scans, not the bounded input validation.
/// A mismatch, missing path or interrupted scan yields no classification.
pub fn verify(
    plan: Plan<'_>,
    approved: [u8; 32],
    evidence: Evidence<'_>,
    budget: usize,
) -> Result<Checked, Failure> {
    let input = plan.input()?;
    if input.pin != approved || evidence.pin != approved {
        return Err(Failure::Approval);
    }
    let mut remaining = budget;
    let (lo, first) = input.extreme(Direction::Earliest, evidence.earliest, &mut remaining)?;
    let (hi, last) = input.extreme(Direction::Latest, evidence.latest, &mut remaining)?;
    let outcome = match (first, last) {
        (Some(forward), Some(backward)) => Outcome::Impossible { forward, backward },
        (None, None) => match lo.iter().zip(hi).find(|(a, b)| a != b) {
            None => Outcome::Unique,
            Some((a, b)) => Outcome::Ambiguous {
                at: a.left,
                earliest: a.right,
                latest: b.right,
            },
        },
        _ => return Err(Failure::Mismatch(Direction::Latest)),
    };
    Ok(Checked {
        pin: approved,
        outcome,
        steps: budget - remaining,
    })
}
