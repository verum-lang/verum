//! Complete physical pair relation for two observed widths, before path replay.
//! Input spellings are already normalized by the caller. Comparison here is
//! exact ASCII. Mask provenance, path uniqueness, inserted-word exclusions,
//! pattern consistency and any later execution are separate obligations.
use crate::{paid_embedding as path, paid_embedding_scope as scope, paid_embedding_slots::Slot};
use path::Cell;
use scope::WIDTH;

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

struct Site {
    // Exact spelling on this axis, including groups absent on the other one.
    local: u8,
    // Shared groups use the index in the left inventory. A missing group
    // means this spelling is absent from the entire opposite axis.
    shared: Option<u8>,
    selected: bool,
    total: usize,
}

pub(crate) struct Matrix {
    left: Box<[Site]>,
    right: Box<[Site]>,
}

impl Matrix {
    pub(crate) fn left_group(&self, i: usize) -> usize {
        usize::from(self.left[i].local)
    }

    pub(crate) fn right_group(&self, j: usize) -> usize {
        usize::from(self.right[j].local)
    }

    pub(crate) fn right_selected(&self, j: usize) -> bool {
        self.right[j].selected
    }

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
    positions: &[(u8, bool)],
    scope: scope::Scope<'_>,
    shared: &[Option<u8>; WIDTH],
) -> Box<[Site]> {
    positions
        .iter()
        .map(|&(group, selected)| Site {
            local: group,
            shared: shared[usize::from(group)],
            selected,
            total: scope.counts[usize::from(group)].total,
        })
        .collect()
}

/// Construct the registrar's row-major matrix without a proposed path or
/// candidate cells. Totals include unselected occurrences on both axes.
pub fn derive(
    axes: [path::Sequence<'_>; 2],
    scopes: [scope::Scope<'_>; 2],
) -> Result<Relation, Error> {
    Ok(prepare(axes, scopes)?.relation)
}

/// A per-admission immutable matrix. No submitted cells, slot or path
/// can construct this object. It supplies no evidence of an embedding.
pub struct Prepared<'a> {
    axes: [path::Sequence<'a>; 2],
    scopes: [scope::Scope<'a>; 2],
    relation: Relation,
    groups: Matrix,
}

pub fn prepare<'a>(
    axes: [path::Sequence<'a>; 2],
    scopes: [scope::Scope<'a>; 2],
) -> Result<Prepared<'a>, Error> {
    bounds(axes, scopes)?;
    let parsed = path::Axis::for_relation(axes).map_err(Error::Plan)?;
    let groups = matrix(&parsed, scopes)?;
    let cells: Box<[_]> = groups.cells().collect();
    let root = path::plan_pin(&parsed, &cells, true).map_err(Error::Plan)?;
    Ok(Prepared {
        axes,
        scopes,
        relation: Relation { root, columns: parsed[1].words().len(), cells },
        groups,
    })
}

impl Prepared<'_> {
    pub fn relation(&self) -> &Relation {
        &self.relation
    }

    pub fn plan(&self) -> path::Plan<'_> {
        path::Plan {
            left: self.axes[0],
            right: self.axes[1],
            relation: &self.relation.cells,
            closed: true,
        }
    }

    // Borrow identity includes slice lengths. A copy at another address is
    // harmless: it takes the ordinary full check. ROOT alone omits the masks.
    fn same_inputs(&self, plan: path::Plan<'_>, scopes: [scope::Scope<'_>; 2]) -> bool {
        plan.closed
            && std::ptr::eq(plan.relation, self.relation.cells.as_ref())
            && self.axes.iter().zip([plan.left, plan.right]).all(|(a, b)| {
                a.owner == b.owner && a.text == b.text
            })
            && self.scopes.iter().zip(scopes).all(|(a, b)| {
                b.closed && std::ptr::eq(a.mask, b.mask) && std::ptr::eq(a.counts, b.counts)
            })
    }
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
    // Local to this call. A repeated spelling shares its dictionary index
    // but never the membership bit of another physical occurrence.
    let mut positions = [[(0u8, false); WIDTH]; 2];
    scope::check_axes(axes, scopes, |side, i, group, selected| {
        positions[side][i] = (group, selected);
    })
    .map_err(Error::Scope)?;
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
        left: sites(&positions[0][..a.len()], scopes[0], &shared[0]),
        right: sites(&positions[1][..b.len()], scopes[1], &shared[1]),
    })
}

/// Match one typed submission against the independently registered slot.
/// File pin checks and witness verification remain with paid_embedding_slots.
pub fn check(
    slot: Slot<'_>,
    plan: path::Plan<'_>,
    scopes: [scope::Scope<'_>; 2],
) -> Result<(), Error> {
    with_checked(slot, plan, scopes, None, |_, _| ())
}

pub(crate) fn with_checked<'a, T>(
    slot: Slot<'_>,
    plan: path::Plan<'a>,
    scopes: [scope::Scope<'_>; 2],
    prepared: Option<&Prepared<'_>>,
    accept: impl FnOnce(path::Input<'a>, &Matrix) -> T,
) -> Result<T, Error> {
    let input = plan.input().map_err(Error::Plan)?;
    bounds([plan.left, plan.right], scopes)?;
    let reused = prepared.filter(|p| p.same_inputs(plan, scopes));
    let local;
    let expected = match reused {
        Some(p) => &p.groups,
        None => {
            local = matrix(input.axes(), scopes)?;
            &local
        }
    };
    for (side, scope) in scopes.iter().enumerate() {
        if slot.masks[side] != scope.mask {
            return Err(Error::Mask(side));
        }
    }
    if input.pin() != slot.root {
        return Err(Error::Plan(path::Failure::Approval));
    }
    if reused.is_some() {
        return Ok(accept(input, expected));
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
    Ok(accept(input, expected))
}
