//! Strictly increasing maps between two complete ASCII word sequences.
//! The caller approves every allowed pair before receiving the witness.
//! No inference of the relation, constraints between pairs, or GST rule replay.
use crate::paid_suffix::Span;

const WIDTH: usize = 128;
const _: () = assert!(WIDTH == u128::BITS as usize);
const AXIS_BYTES: usize = 4096;
const _: () = assert!(AXIS_BYTES <= u16::MAX as usize);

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

#[derive(Clone, Copy, PartialEq, Eq)]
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

#[derive(Clone, Copy, PartialEq, Eq)]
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

#[derive(Clone, Copy)]
pub(crate) struct Word {
    start: u16,
    end: u16,
}

impl Word {
    pub(crate) fn span(self) -> Span {
        Span {
            start: usize::from(self.start),
            end: usize::from(self.end),
        }
    }
}

/// Private construction keeps every word paired with its original raw axis.
pub(crate) struct Axis<'a> {
    sequence: Sequence<'a>,
    words: Box<[Word]>,
}

// Only the capped width is available on a rejected axis. This preserves
// the distinct diagnostic priorities of direct and relation admission.
struct Scan<'a> {
    width: usize,
    checked: Result<Axis<'a>, Failure>,
}

impl<'a> Axis<'a> {
    pub(crate) fn words(&self) -> &[Word] {
        &self.words
    }

    pub(crate) fn spelling(&self, index: usize) -> &'a str {
        let word = self.words[index].span();
        &self.sequence.text[word.start..word.end]
    }

    fn scan(sequence: Sequence<'a>) -> Scan<'a> {
        if sequence.text.len() > AXIS_BYTES {
            return Scan {
                width: 0,
                checked: Err(Failure::Limit),
            };
        }
        // Count at most one excess word. All trailing '?' are removed for
        // counting only. More than one marker fails syntax validation.
        let text = sequence.text.trim_ascii_end();
        let body = text.trim_end_matches('?');
        let words: Box<[_]> = body
            .split_ascii_whitespace()
            .take(WIDTH + 1)
            .map(|word| {
                // split_ascii_whitespace returns subslices of the raw axis.
                // Both UTF-8 boundaries are <= AXIS_BYTES, including the end.
                let start = word.as_ptr().addr() - sequence.text.as_ptr().addr();
                Word {
                    start: start as u16,
                    end: (start + word.len()) as u16,
                }
            })
            .collect();
        let width = words.len();
        let owner = sequence.owner;
        let checked = if owner.len() > 1024 {
            Err(Failure::Limit)
        } else if !owner.is_ascii()
            || owner.trim_ascii().is_empty()
            || width == 0
            || text.len() - body.len() > 1
            || !body
                .bytes()
                .all(|b| b.is_ascii_alphabetic() || b.is_ascii_whitespace())
        {
            Err(Failure::Unsupported)
        } else if width > WIDTH {
            Err(Failure::Limit)
        } else {
            Ok(Self { sequence, words })
        };
        Scan { width, checked }
    }

    /// A relation request enforces both physical widths before classifying
    /// syntax. Direct Plan admission instead checks each axis in order.
    pub(crate) fn for_relation(axes: [Sequence<'a>; 2]) -> Result<[Self; 2], Failure> {
        let [a, b] = axes.map(Self::scan);
        if a.width > WIDTH || b.width > WIDTH {
            return Err(Failure::Limit);
        }
        Ok([a.checked?, b.checked?])
    }
}

pub(crate) struct Input<'a> {
    axes: [Axis<'a>; 2],
    // One bit per physical column, built while validating the raw cells.
    rows: Box<[u128]>,
    pin: [u8; 32],
}

impl<'a> Plan<'a> {
    /// For the independent registrar. No witness or execution budget enters
    /// this identifier. Open, partial or unsupported plans cannot be approved.
    pub fn pin(self) -> Result<[u8; 32], Failure> {
        plan_pin(&self.axes()?, self.relation, self.closed)
    }

    fn axes(self) -> Result<[Axis<'a>; 2], Failure> {
        if self.relation.len() > WIDTH * WIDTH {
            return Err(Failure::Limit);
        }
        Ok([
            Axis::scan(self.left).checked?,
            Axis::scan(self.right).checked?,
        ])
    }

    pub(crate) fn input(self) -> Result<Input<'a>, Failure> {
        let axes = self.axes()?;
        let mut rows = std::iter::repeat_n(0u128, axes[0].words.len()).collect::<Box<[_]>>();
        let pin = commit(&axes, self.relation, self.closed, |i, bits| rows[i] = bits)?;
        Ok(Input { axes, rows, pin })
    }
}

pub(crate) fn plan_pin(
    axes: &[Axis<'_>; 2],
    relation: &[Cell],
    closed: bool,
) -> Result<[u8; 32], Failure> {
    commit(axes, relation, closed, |_, _| {})
}

fn commit(
    axes: &[Axis<'_>; 2],
    relation: &[Cell],
    closed: bool,
    mut index: impl FnMut(usize, u128),
) -> Result<[u8; 32], Failure> {
    let size = axes[0].words.len() * axes[1].words.len();
    if !closed || relation.len() < size {
        return Err(Failure::Incomplete);
    }
    if relation.len() != size {
        return Err(Failure::ExtraCells);
    }
    let mut h = blake3::Hasher::new_derive_key(PROFILE);
    for seq in axes.iter().map(|axis| axis.sequence) {
        for value in [seq.owner, seq.text] {
            h.update(&(value.len() as u64).to_le_bytes());
            h.update(value.as_bytes());
        }
    }
    // Preserve the exact row-major wire bytes, never hash the host bitmap.
    let width = axes[1].words.len();
    let mut bytes = [0u8; WIDTH];
    for (i, row) in relation.chunks_exact(width).enumerate() {
        let mut bits = 0u128;
        for (j, cell) in row.iter().enumerate() {
            let value = match cell {
                Cell::Unknown => return Err(Failure::Incomplete),
                Cell::Forbidden => 0u8,
                Cell::Allowed => 1u8,
            };
            bytes[j] = value;
            bits |= u128::from(value) << j;
        }
        h.update(&bytes[..width]);
        index(i, bits);
    }
    Ok(h.finalize().into())
}

impl<'a> Input<'a> {
    pub(crate) fn axes(&self) -> &[Axis<'a>; 2] {
        &self.axes
    }
    pub(crate) fn pin(&self) -> [u8; 32] {
        self.pin
    }
    // Only the already replayed bounds may be shared. A pin match is a
    // lookup hint. Check both raw axes and every cell independently as well.
    pub(crate) fn same_problem(&self, other: &Self) -> bool {
        self.pin == other.pin
            && self.rows == other.rows
            && self.axes.iter().zip(&other.axes).all(|(a, b)| {
                a.sequence.owner == b.sequence.owner && a.sequence.text == b.sequence.text
            })
    }

    // Select the first eligible column by rank from the relevant end.
    // Debit exactly the logical probes, including forbidden and skipped
    // columns. An unsuccessful query must pay for the entire remainder.
    fn next_column(
        &self,
        side: Direction,
        row: usize,
        fixed: Option<usize>,
        cursor: &mut usize,
        remaining: &mut usize,
    ) -> Result<Option<usize>, Failure> {
        let n = self.axes[1].words.len();
        if *cursor == n {
            return Ok(None);
        }
        let mut eligible = self.rows[row];
        if let Some(j) = fixed {
            eligible &= if j < n { 1u128 << j } else { 0 };
        }
        // 0 <= cursor < n <= 128. Both shifts are strictly below 128.
        let skip = match side {
            Direction::Earliest => (eligible >> *cursor).trailing_zeros(),
            Direction::Latest => (eligible << (WIDTH - n + *cursor)).leading_zeros(),
        } as usize;
        let available = n - *cursor;
        let cost = available.min(skip + 1);
        *remaining = remaining.checked_sub(cost).ok_or(Failure::Budget)?;
        *cursor += cost;
        if skip >= available {
            return Ok(None);
        }
        Ok(Some(match side {
            Direction::Earliest => *cursor - 1,
            Direction::Latest => n - *cursor,
        }))
    }

    // Restrict the selected rows before matching. Greedy dominance holds
    // unchanged: if f is any solution, the chosen column at i is <= f(i).
    // Thus *exhausting the axis* proves impossibility even when every pair
    // occurs in some unrelated embedding. A budget error proves nothing.
    pub(crate) fn constrained_earliest(
        &self,
        pairs: impl Iterator<Item = [usize; 2]>,
        remaining: &mut usize,
    ) -> Result<(Box<[Image]>, Option<Span>), Failure> {
        let [a, b] = &self.axes;
        // bind_subsets admitted strictly ordered, in-range absolute ordinals.
        let mut pairs = pairs.peekable();
        let mut cursor = 0;
        let mut columns = [0u8; WIDTH];
        let mut len = 0;
        for (i, col) in columns.iter_mut().take(a.words.len()).enumerate() {
            let fixed = pairs.next_if(|p| p[0] == i).map(|p| p[1]);
            let Some(j) =
                self.next_column(Direction::Earliest, i, fixed, &mut cursor, remaining)?
            else {
                break;
            };
            *col = j as u8; // j < WIDTH == 128
            len += 1;
        }
        let path = columns[..len]
            .iter()
            .enumerate()
            .map(|(i, &j)| Image {
                left: a.words[i].span(),
                right: b.words[usize::from(j)].span(),
            })
            .collect();
        let blocked = a.words.get(len).map(|w| w.span());
        Ok((path, blocked))
    }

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
        let [a, b] = &self.axes;
        if blocked.is_none() && path.len() < a.words.len() {
            return Err(Failure::Incomplete);
        }
        let index = |len: usize, i: usize| match side {
            Direction::Earliest => i,
            Direction::Latest => len - 1 - i,
        };
        let mut cursor = 0;
        for step in 0..a.words.len() {
            let i = index(a.words.len(), step);
            let left = a.words[i].span();
            let Some(j) = self.next_column(side, i, None, &mut cursor, remaining)? else {
                if path.len() == step && blocked == Some(left) {
                    return Ok((path, Some(left)));
                }
                return Err(Failure::Mismatch(side));
            };
            let right = b.words[j].span();
            if path.len() <= step {
                return Err(Failure::Mismatch(side));
            }
            if path[index(path.len(), step)] != (Image { left, right }) {
                return Err(Failure::Mismatch(side));
            }
        }
        if blocked.is_some() || path.len() != a.words.len() {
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
    replay(&plan.input()?, approved, evidence, budget)
}

pub(crate) fn replay(
    input: &Input<'_>,
    approved: [u8; 32],
    evidence: Evidence<'_>,
    budget: usize,
) -> Result<Checked, Failure> {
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
