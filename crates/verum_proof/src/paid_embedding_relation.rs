//! Complete physical pair relation for two observed widths, before path replay.
//! Input spellings are already normalized by the caller. Comparison here is
//! exact ASCII. Mask provenance, path uniqueness, inserted-word exclusions,
//! pattern consistency and any later execution are separate obligations.
use crate::{paid_embedding as path, paid_embedding_scope as scope, paid_embedding_slots::Slot};
use path::Cell;

pub const PROFILE: &str = "verum-ascii-embedding-relation/1";

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Plan(path::Failure),
    Scope(scope::Error),
    Mask(usize),
    Shape,
    Pair {
        left: usize,
        right: usize,
        expected: Cell,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub struct Relation {
    /// Standard embedding root. The external slot also binds both masks.
    pub root: [u8; 32],
    pub columns: usize,
    pub cells: Box<[Cell]>,
}

const WIDTH: usize = 128;

struct Site {
    // Shared groups use the index in the left inventory. A missing group
    // means this spelling is absent from the entire opposite axis.
    shared: Option<u8>,
    selected: bool,
    total: usize,
}

struct Matrix {
    left: Box<[Site]>,
    right: Box<[Site]>,
}

impl Matrix {
    fn cells(&self) -> impl Iterator<Item = Cell> + '_ {
        let right = self.right.as_ref();
        self.left.iter().flat_map(move |x| {
            right.iter().map(move |y| {
                if x.selected == y.selected
                    && x.total == y.total
                    && x.shared == y.shared
                    && (x.shared.is_some() || x.selected)
                {
                    Cell::Allowed
                } else {
                    Cell::Forbidden
                }
            })
        })
    }
}

fn sites(
    words: &[path::Word<'_>],
    scope: scope::Scope<'_>,
    shared: &[Option<u8>; WIDTH],
    side: usize,
) -> Result<Box<[Site]>, Error> {
    // The scope inventory is exact, complete, and sorted by first occurrence.
    // Its totals include unselected words. Membership stays position-specific.
    let mut mask = scope.mask.iter().copied().peekable();
    words
        .iter()
        .enumerate()
        .map(|(i, word)| {
            let group = scope
                .counts
                .iter()
                .position(|c| c.word == word.text)
                .ok_or(Error::Scope(scope::Error::Inventory(side)))?;
            Ok(Site {
                shared: shared[group],
                selected: mask.next_if_eq(&i).is_some(),
                total: scope.counts[group].total,
            })
        })
        .collect()
}

/// Construct the registrar's row-major matrix without a proposed path or
/// candidate cells. Totals include unselected occurrences on both axes.
pub fn derive(
    axes: [path::Sequence<'_>; 2],
    scopes: [scope::Scope<'_>; 2],
) -> Result<Relation, Error> {
    bounds(axes, scopes)?;
    let axes = path::Axis::for_relation(axes).map_err(Error::Plan)?;
    let cells: Box<[_]> = matrix(&axes, scopes)?.cells().collect();
    let root = path::plan_pin(&axes, &cells, true).map_err(Error::Plan)?;
    Ok(Relation {
        root,
        columns: axes[1].words().len(),
        cells,
    })
}

fn bounds(axes: [path::Sequence<'_>; 2], scopes: [scope::Scope<'_>; 2]) -> Result<(), Error> {
    for side in 0..2 {
        if !scopes[side].closed {
            return Err(Error::Plan(path::Failure::Incomplete));
        }
        if axes[side].text.len() > 4096
            || scopes[side].mask.len() > WIDTH
            || scopes[side].counts.len() > WIDTH
        {
            return Err(Error::Plan(path::Failure::Limit));
        }
    }
    Ok(())
}

fn matrix(axes: &[path::Axis<'_>; 2], scopes: [scope::Scope<'_>; 2]) -> Result<Matrix, Error> {
    scope::check_axes(axes, scopes).map_err(Error::Scope)?;
    let [a, b] = axes.each_ref().map(|axis| axis.words());
    // The scope checks establish both subtractions are defined.
    if scopes[0].mask.is_empty()
        || a.len() >= b.len()
        || a.len() - scopes[0].mask.len() != b.len() - scopes[1].mask.len()
    {
        return Err(Error::Shape);
    }
    // Compare each distinct spelling against the other inventory once.
    // Both inventories are bounded by WIDTH before this point.
    let mut shared = [[None; WIDTH]; 2];
    for (i, x) in scopes[0].counts.iter().enumerate() {
        if let Some(j) = scopes[1].counts.iter().position(|y| x.word == y.word) {
            let class = Some(i as u8);
            shared[0][i] = class;
            shared[1][j] = class;
        }
    }
    Ok(Matrix {
        left: sites(a, scopes[0], &shared[0], 0)?,
        right: sites(b, scopes[1], &shared[1], 1)?,
    })
}

/// Match one typed submission against the independently registered slot.
/// File pin checks and witness verification remain with paid_embedding_slots.
pub fn check(
    slot: Slot<'_>,
    plan: path::Plan<'_>,
    scopes: [scope::Scope<'_>; 2],
) -> Result<(), Error> {
    checked_input(slot, plan, scopes).map(|_| ())
}

pub(crate) fn checked_input<'a>(
    slot: Slot<'_>,
    plan: path::Plan<'a>,
    scopes: [scope::Scope<'_>; 2],
) -> Result<path::Input<'a>, Error> {
    let input = plan.input().map_err(Error::Plan)?;
    bounds([plan.left, plan.right], scopes)?;
    let expected = matrix(input.axes(), scopes)?;
    for (side, scope) in scopes.iter().enumerate() {
        if slot.masks[side] != scope.mask {
            return Err(Error::Mask(side));
        }
    }
    if input.pin() != slot.root {
        return Err(Error::Plan(path::Failure::Approval));
    }
    // plan.input() checked the product and rejected Unknown. Compare every
    // coordinate, including unvisited cells. Keep the first row-major error.
    let columns = expected.right.len();
    let mut mismatch = None;
    for (k, (required, &given)) in expected.cells().zip(plan.relation).enumerate() {
        if required != given && mismatch.is_none() {
            mismatch = Some(Error::Pair {
                left: k / columns,
                right: k % columns,
                expected: required,
            });
        }
    }
    if let Some(error) = mismatch {
        return Err(error);
    }
    Ok(input)
}
