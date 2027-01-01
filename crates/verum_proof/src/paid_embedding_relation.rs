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

struct Site<'a> {
    word: &'a str,
    selected: bool,
    total: usize,
    fresh: bool,
}

fn sites<'a>(
    words: &[path::Word<'a>],
    other: &[path::Word<'_>],
    mask: &[usize],
) -> Box<[Site<'a>]> {
    words
        .iter()
        .enumerate()
        .map(|(i, word)| Site {
            word: word.text,
            selected: mask.contains(&i),
            total: words.iter().filter(|w| w.text == word.text).count(),
            fresh: !other.iter().any(|w| w.text == word.text),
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
    let cells = matrix(&axes, scopes)?;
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
            || scopes[side].mask.len() > 128
            || scopes[side].counts.len() > 128
        {
            return Err(Error::Plan(path::Failure::Limit));
        }
    }
    Ok(())
}

fn matrix(axes: &[path::Axis<'_>; 2], scopes: [scope::Scope<'_>; 2]) -> Result<Box<[Cell]>, Error> {
    scope::check_axes(axes, scopes).map_err(Error::Scope)?;
    let [a, b] = axes.each_ref().map(|axis| axis.words());
    // The scope checks establish both subtractions are defined.
    if scopes[0].mask.is_empty()
        || a.len() >= b.len()
        || a.len() - scopes[0].mask.len() != b.len() - scopes[1].mask.len()
    {
        return Err(Error::Shape);
    }
    let left = sites(a, b, scopes[0].mask);
    let right = sites(b, a, scopes[1].mask);
    let cells: Box<[Cell]> = left
        .iter()
        .flat_map(|x| {
            right.iter().map(move |y| {
                if x.selected == y.selected
                    && x.total == y.total
                    && (x.word == y.word || (x.selected && x.fresh && y.fresh))
                {
                    Cell::Allowed
                } else {
                    Cell::Forbidden
                }
            })
        })
        .collect();
    Ok(cells)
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
    // Both complete matrices have the same nonempty axes. Check every
    // coordinate, including cells never visited by either path scan.
    if let Some(k) = expected.iter().zip(plan.relation).position(|(x, y)| x != y) {
        let columns = input.axes()[1].words().len();
        return Err(Error::Pair {
            left: k / columns,
            right: k % columns,
            expected: expected[k],
        });
    }
    Ok(input)
}
