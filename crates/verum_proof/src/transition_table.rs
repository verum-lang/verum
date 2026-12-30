//! Compare two independently fixed finite transition tables with all submitted
//! rows, before any cross-table join. This checks a finite inventory only.
//! It does not establish log continuity, rule extraction, reachability or safety.
use crate::admission::{MAX_BYTES, MAX_NODES};
use serde::Serialize;
use std::cmp::Ordering;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Side {
    Left,
    Right,
}

/// Ordered, exact symbols. An adapter must preserve all three source fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Input<'a> {
    pub history: &'a str,
    pub question: &'a str,
    pub action: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum Answer<'a> {
    Null,
    Symbol(&'a str),
}

/// An omitted table entry cannot be represented as an observed null.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum Cell<'a> {
    Absent,
    Step {
        answer: Answer<'a>,
        cost: u64,
        after: &'a str,
    },
}

/// Keep the search key first in the lexicographic order. Cost is a bounded
/// natural input. Never cast a signed or wider source value without checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Transition<'a> {
    pub before: &'a str,
    pub input: Input<'a>,
    pub cell: Cell<'a>,
    pub session: &'a str,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Table<'a> {
    pub owner: &'a str,
    pub initial: &'a str,
    pub session: &'a str,
    pub unit: &'a str,
    pub states: &'a [&'a str],
    pub inputs: &'a [Input<'a>],
    pub rows: &'a [Transition<'a>],
}

/// All indices address the original, unsorted tables. A duplicate repeats
/// the entire transition. An ambiguity gives distinct results for one key.
#[derive(Debug, Default, PartialEq, Eq, Serialize)]
pub struct Conflicts {
    pub duplicate: Option<[usize; 2]>,
    pub ambiguous: Option<[usize; 2]>,
}

#[derive(Debug, Default, PartialEq, Eq, Serialize)]
pub struct Difference {
    pub missing_from_submission: Option<usize>,
    pub extra_in_submission: Option<usize>,
    pub approved: Conflicts,
    pub submitted: Conflicts,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Failure {
    ResourceExhausted,
    ScopeMismatch,
    InvalidDomain {
        side: usize,
    },
    MissingDefinition {
        side: usize,
        state: usize,
        input: usize,
    },
    OutsideDomain {
        side: usize,
        row: usize,
    },
    MixedSession {
        side: usize,
        submitted: bool,
        row: usize,
    },
    /// First witnesses per category on both sides, even if only one failed.
    Rows(Box<[Difference; 2]>),
}

/// Access is granted only to the approved tables after both checks pass.
/// Neither successful coverage nor a lookup constitutes a proof verdict.
#[derive(Debug)]
pub struct Covered<'a> {
    tables: [Table<'a>; 2],
    order: [Box<[usize]>; 2],
}

impl<'a> Covered<'a> {
    pub fn table(&self, side: Side) -> Table<'a> {
        self.tables[side as usize]
    }

    /// Serialize in the already validated lookup order without allocating
    /// another table or performing a second sort for the receipt.
    pub(crate) fn ordered_rows(&self, side: Side) -> impl Serialize + '_ {
        struct Ordered<'a> {
            rows: &'a [Transition<'a>],
            order: &'a [usize],
        }

        impl Serialize for Ordered<'_> {
            fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                serializer.collect_seq(self.order.iter().map(|&i| &self.rows[i]))
            }
        }
        Ordered {
            rows: self.table(side).rows,
            order: &self.order[side as usize],
        }
    }

    /// None means outside this finite domain. Inside, Absent and a Step
    /// with Answer::Null are different observations.
    pub fn lookup(&self, side: Side, before: &str, input: Input<'_>) -> Option<Cell<'a>> {
        let rows = self.table(side).rows;
        let indices = &self.order[side as usize];
        let slot = indices
            .binary_search_by(|&i| (rows[i].before, rows[i].input).cmp(&(before, input)))
            .ok()?;
        Some(rows[indices[slot]].cell)
    }
}

fn sorted_by_value<T: Ord>(rows: &[T]) -> Box<[usize]> {
    let mut order: Box<[_]> = (0..rows.len()).collect();
    order.sort_unstable_by(|&a, &b| rows[a].cmp(&rows[b]).then(a.cmp(&b)));
    order
}

fn conflicts(rows: &[Transition<'_>], order: &[usize]) -> Conflicts {
    let mut found = Conflicts::default();
    for pair in order.windows(2) {
        let (i, j) = (pair[0], pair[1]);
        let (a, b) = (&rows[i], &rows[j]);
        if a == b {
            found.duplicate.get_or_insert([i, j]);
        } else if a.before == b.before && a.input == b.input {
            found.ambiguous.get_or_insert([i, j]);
        }
    }
    found
}

fn compare_rows(a: &[Transition<'_>], b: &[Transition<'_>], order: &[usize]) -> Difference {
    let other = sorted_by_value(b);
    let mut result = Difference {
        approved: conflicts(a, order),
        submitted: conflicts(b, &other),
        ..Difference::default()
    };
    let (mut i, mut j) = (0, 0);
    while i < order.len() || j < other.len() {
        let cmp = match (order.get(i), other.get(j)) {
            (Some(&x), Some(&y)) => a[x].cmp(&b[y]),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => break,
        };
        if cmp == Ordering::Less {
            result.missing_from_submission.get_or_insert(order[i]);
        } else if cmp == Ordering::Greater {
            result.extra_in_submission.get_or_insert(other[j]);
        }
        if cmp != Ordering::Greater {
            i += 1;
        }
        if cmp != Ordering::Less {
            j += 1;
        }
    }
    result
}

/// Rows are already unique by key. Work is bounded by the number of rows
/// plus the first uncovered key, even for a large, mostly omitted grid.
fn total(t: Table<'_>, rows: &[usize], side: usize) -> Result<(), Failure> {
    let states = sorted_by_value(t.states);
    let inputs = sorted_by_value(t.inputs);
    let contains = |s: &str| states.binary_search_by(|&i| t.states[i].cmp(s)).is_ok();
    if !contains(t.initial)
        || states.windows(2).any(|p| t.states[p[0]] == t.states[p[1]])
        || inputs.windows(2).any(|p| t.inputs[p[0]] == t.inputs[p[1]])
    {
        return Err(Failure::InvalidDomain { side });
    }
    let mut pending = rows.iter();
    for &state in states.iter() {
        for &input in inputs.iter() {
            let missing = Failure::MissingDefinition { side, state, input };
            let Some(&row) = pending.next() else {
                return Err(missing);
            };
            let edge = t.rows[row];
            match (edge.before, edge.input).cmp(&(t.states[state], t.inputs[input])) {
                Ordering::Less => return Err(Failure::OutsideDomain { side, row }),
                Ordering::Greater => return Err(missing),
                Ordering::Equal => {}
            }
            if let Cell::Step { after, .. } = edge.cell {
                if !contains(after) {
                    return Err(Failure::OutsideDomain { side, row });
                }
            }
        }
    }
    if let Some(&row) = pending.next() {
        return Err(Failure::OutsideDomain { side, row });
    }
    Ok(())
}

/// Arrays are in [left, right] order. Validate one session, unit and ordered input alphabet.
/// Both tables must be supplied in full, independently of the observed path.
pub fn compare<'a>(
    approved: [Table<'a>; 2],
    submitted: [Table<'_>; 2],
) -> Result<Covered<'a>, Failure> {
    let mut room = MAX_NODES;
    let mut bytes = MAX_BYTES;
    let mut charge = |text: &str| {
        bytes = bytes
            .checked_sub(text.len())
            .ok_or(Failure::ResourceExhausted)?;
        Ok::<(), Failure>(())
    };
    for (side, reference) in approved.iter().enumerate() {
        for (is_submission, table) in [(false, *reference), (true, submitted[side])] {
            for n in [table.rows.len(), table.states.len(), table.inputs.len()] {
                room = room.checked_sub(n).ok_or(Failure::ResourceExhausted)?;
            }
            for &s in table.states {
                charge(s)?;
            }
            for x in table.inputs {
                charge(x.history)?;
                charge(x.question)?;
                charge(x.action)?;
            }
            for text in [table.owner, table.initial, table.session, table.unit] {
                charge(text)?;
            }
            if table.owner.is_empty()
                || table.session.is_empty()
                || table.unit.is_empty()
                || table.session != approved[0].session
                || table.unit != approved[0].unit
                || table.owner != reference.owner
                || table.initial != reference.initial
                || table.inputs.is_empty()
                || table.inputs != approved[0].inputs
                || table.states != reference.states
            {
                return Err(Failure::ScopeMismatch);
            }
            for (row, edge) in table.rows.iter().enumerate() {
                let x = edge.input;
                for text in [edge.session, edge.before, x.history, x.question, x.action] {
                    charge(text)?;
                }
                if let Cell::Step { answer, after, .. } = edge.cell {
                    charge(after)?;
                    if let Answer::Symbol(symbol) = answer {
                        charge(symbol)?;
                    }
                }
                if edge.session != table.session {
                    return Err(Failure::MixedSession {
                        side,
                        submitted: is_submission,
                        row,
                    });
                }
            }
        }
    }
    let order = approved.map(|table| sorted_by_value(table.rows));
    let differences = [0, 1].map(|i| compare_rows(approved[i].rows, submitted[i].rows, &order[i]));
    if differences.iter().any(|d| *d != Difference::default()) {
        return Err(Failure::Rows(Box::new(differences)));
    }
    for (side, table) in approved.iter().enumerate() {
        total(*table, &order[side], side)?;
    }
    Ok(Covered {
        tables: approved,
        order,
    })
}
