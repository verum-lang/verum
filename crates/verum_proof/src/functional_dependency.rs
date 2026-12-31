//! A finite functional dependency over exact, ordered tuples of unsigned words.
//! The reviewer fixes the scope, representation, row order and activity flags.
//! This does not check extraction, typing of the tuple encoding, or induction.
use crate::admission::{MAX_BYTES, MAX_NODES};
use core::mem::size_of_val;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row<'a> {
    pub active: bool,
    pub key: &'a [u64],
    pub value: &'a [u64],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Input<'a> {
    /// Reviewer-selected dataset, source, units and projection semantics.
    pub scope: &'a str,
    /// Positional roles remain binding even for an empty input or equal words.
    pub key_columns: &'a [&'a str],
    pub value_columns: &'a [&'a str],
    pub rows: &'a [Row<'a>],
}

pub enum Goal<'a> {
    Finite(Input<'a>),
    AllLists,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Recoverable,
    /// Original zero-based positions, minimizing (right, left).
    FirstConflict {
        left: usize,
        right: usize,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Unsupported,
    ResourceExhausted,
    InvalidScope,
    InputMismatch,
    InvalidOrder,
    WrongOutcome,
}

pub struct Evidence<'a> {
    pub input: Input<'a>,
    pub order: Box<[usize]>,
    pub outcome: Outcome,
}

#[derive(Debug)]
pub struct CheckedFinite<'a> {
    input: Input<'a>,
    order: &'a [usize],
    outcome: Outcome,
}

impl<'a> CheckedFinite<'a> {
    /// The exact finite obligation independently supplied by the reviewer.
    pub fn input(&self) -> Input<'a> {
        self.input
    }

    pub fn outcome(&self) -> Outcome {
        self.outcome
    }

    /// First active value, including on a conflict. No default on a miss.
    pub fn lookup(&self, key: &[u64]) -> Option<&'a [u64]> {
        let rows = self.input.rows;
        let slot = self.order.partition_point(|&i| rows[i].key < key);
        let row = rows[*self.order.get(slot)?];
        (row.key == key).then_some(row.value)
    }
}

fn validate(input: Input<'_>) -> Result<(), Failure> {
    if input.scope.is_empty() {
        return Err(Failure::InvalidScope);
    }
    if input.rows.len() > MAX_NODES {
        return Err(Failure::ResourceExhausted);
    }
    let mut room = MAX_BYTES
        .checked_sub(input.scope.len())
        .ok_or(Failure::ResourceExhausted)?;
    for column in input.key_columns.iter().chain(input.value_columns) {
        if column.is_empty() {
            return Err(Failure::InvalidScope);
        }
        room = room.checked_sub(column.len()).ok_or(Failure::ResourceExhausted)?;
    }
    for row in input.rows {
        if row.key.len() != input.key_columns.len() || row.value.len() != input.value_columns.len() {
            return Err(Failure::InvalidScope);
        }
        room = room
            .checked_sub(1)
            .and_then(|n| n.checked_sub(size_of_val(row.key)))
            .and_then(|n| n.checked_sub(size_of_val(row.value)))
            .ok_or(Failure::ResourceExhausted)?;
    }
    Ok(())
}

fn classify(rows: &[Row<'_>], order: &[usize]) -> Result<Outcome, Failure> {
    // Strict order on (key, original position) implies no repeated index.
    // Together with membership and size it proves exact active coverage.
    if order.len() != rows.iter().filter(|row| row.active).count() {
        return Err(Failure::InvalidOrder);
    }
    let mut previous = None;
    let mut first = None;
    let mut conflict = None;
    for &right in order {
        let row = rows
            .get(right)
            .filter(|row| row.active)
            .ok_or(Failure::InvalidOrder)?;
        let position = (row.key, right);
        if previous.is_some_and(|p| p >= position) {
            return Err(Failure::InvalidOrder);
        }
        previous = Some(position);
        match first {
            Some((key, value, left)) if key == row.key => {
                // Until the first disagreement in a group, every earlier
                // value equals the first. That first index is the least witness.
                if value != row.value && conflict.is_none_or(|best| (right, left) < best) {
                    conflict = Some((right, left));
                }
            }
            _ => first = Some((row.key, row.value, right)),
        }
    }
    Ok(match conflict {
        Some((right, left)) => Outcome::FirstConflict { left, right },
        None => Outcome::Recoverable,
    })
}

pub fn produce(input: Input<'_>) -> Result<Evidence<'_>, Failure> {
    validate(input)?;
    let mut order: Box<[_]> = input
        .rows
        .iter()
        .enumerate()
        .filter_map(|(i, r)| r.active.then_some(i))
        .collect();
    order.sort_unstable_by_key(|&i| (input.rows[i].key, i));
    let outcome = classify(input.rows, &order)?;
    Ok(Evidence {
        input,
        order,
        outcome,
    })
}

/// Choose the goal independently, before reading any evidence. This API
/// returns a finite relation check only, never a native proof judgment.
pub fn replay<'a>(
    goal: Goal<'a>,
    evidence: &'a Evidence<'_>,
) -> Result<CheckedFinite<'a>, Failure> {
    let Goal::Finite(input) = goal else {
        return Err(Failure::Unsupported);
    };
    validate(input)?;
    if input != evidence.input {
        return Err(Failure::InputMismatch);
    }
    let outcome = classify(input.rows, &evidence.order)?;
    if outcome != evidence.outcome {
        return Err(Failure::WrongOutcome);
    }
    Ok(CheckedFinite {
        input,
        order: &evidence.order,
        outcome,
    })
}
