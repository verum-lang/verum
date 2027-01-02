//! Preflight of two externally declared inventories, before path replay.
//! The caller owns the exact masks and counts. Plan::pin binds the raw texts
//! and relation only. No contact rule or cross-sequence matching is inferred.
use crate::paid_embedding::{Axis, Failure, Input, Plan};

pub(crate) const WIDTH: usize = 128;

#[derive(Clone, Copy)]
pub struct Count<'a> {
    /// Exact spelling, with one entry per distinct word in first-seen order.
    pub word: &'a str,
    pub total: usize,
    pub selected: usize,
}

#[derive(Clone, Copy)]
pub struct Scope<'a> {
    /// Zero-based physical word positions, strictly increasing.
    pub mask: &'a [usize],
    pub counts: &'a [Count<'a>],
    pub closed: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Plan(Failure),
    Mask(usize),
    Inventory(usize),
    Multiplicity { side: usize, group: usize },
}

/// Side 0 is left and side 1 is right. Success checks the declarations
/// against this complete approved plan, not uniqueness or path validity.
pub fn check(plan: Plan<'_>, approved: [u8; 32], scopes: [Scope<'_>; 2]) -> Result<(), Error> {
    checked_input(plan, approved, scopes).map(drop)
}

/// Keep the original axes and matrix together for replay within this admission.
pub(crate) fn checked_input<'a>(
    plan: Plan<'a>,
    approved: [u8; 32],
    scopes: [Scope<'_>; 2],
) -> Result<Input<'a>, Error> {
    let input = plan.input().map_err(Error::Plan)?;
    if input.pin() != approved {
        return Err(Error::Plan(Failure::Approval));
    }
    check_axes(input.axes(), scopes, |_, _, _, _| {})?;
    Ok(input)
}

// A relation can reuse these physical positions after BOTH inventories pass.
// The sink receives (side, ordinal, dictionary index, selected) in axis order.
pub(crate) fn check_axes(
    axes: &[Axis<'_>; 2],
    scopes: [Scope<'_>; 2],
    mut record: impl FnMut(usize, usize, u8, bool),
) -> Result<(), Error> {
    for (side, (axis, scope)) in axes.iter().zip(scopes).enumerate() {
        let n = axis.words().len();
        if !scope.closed {
            return Err(Error::Plan(Failure::Incomplete));
        }
        if scope.mask.len() > n
            || scope.mask.windows(2).any(|w| w[0] >= w[1])
            || scope.mask.last().is_some_and(|&x| x >= n)
        {
            return Err(Error::Mask(side));
        }
        if n > WIDTH || scope.counts.len() > n {
            return Err(Error::Inventory(side));
        }
        let mut counts = [(0usize, 0usize); WIDTH];
        let mut seen = 0;
        let mut mask = scope.mask.iter().copied().peekable();
        for i in 0..n {
            let word = axis.spelling(i);
            let group = scope
                .counts
                .iter()
                .position(|x| x.word == word)
                .ok_or(Error::Inventory(side))?;
            if counts[group].0 == 0 {
                if group != seen {
                    return Err(Error::Inventory(side));
                }
                seen += 1;
            }
            counts[group].0 += 1;
            let selected = mask.next_if_eq(&i).is_some();
            counts[group].1 += usize::from(selected);
            record(side, i, group as u8, selected); // group < n <= 128
        }
        if seen != scope.counts.len() {
            return Err(Error::Inventory(side));
        }
        for (group, c) in scope.counts.iter().enumerate() {
            if counts[group] != (c.total, c.selected) {
                return Err(Error::Multiplicity { side, group });
            }
        }
    }
    Ok(())
}
