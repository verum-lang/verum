//! Ordered association of previously admitted file pairs with typed inputs.
//! The registrar authenticates the closed roster and the binding of each pair
//! of file pins to its root, two complete masks and budget. No JSON decoding,
//! rule inference or claim about which mask an execution actually selected.
use crate::{admission::MAX_BYTES, paid_embedding as path, paid_embedding_scope as scope};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot<'a> {
    pub id: u64,
    pub ppin: [u8; 32],
    pub spin: [u8; 32],
    pub root: [u8; 32],
    pub masks: [&'a [usize]; 2],
    pub budget: usize,
}

#[derive(Clone, Copy)]
pub struct Registry<'a> {
    pub closed: bool,
    pub slots: &'a [Slot<'a>],
}

#[derive(Clone, Copy)]
pub struct Submission<'a> {
    pub id: u64,
    pub plan_bytes: &'a [u8],
    pub scope_bytes: &'a [u8],
    pub plan: path::Plan<'a>,
    pub scopes: [scope::Scope<'a>; 2],
    pub evidence: path::Evidence<'a>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked<'a> {
    pub slot: Slot<'a>,
    pub result: path::Checked,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Limit,
    Incomplete,
    Extra,
    Duplicate(usize),
    Conflict(usize),
    Order(usize),
    PlanPin(usize),
    ScopePin(usize),
    Mask { slot: usize, side: usize },
    Scope(usize, scope::Error),
    Replay(usize, path::Failure),
}

/// Check the entire roster before consuming paths. Slots are not a set:
/// equal content under different approved IDs retains its multiplicity.
pub fn verify<'a>(
    registry: Registry<'a>,
    items: &[Submission<'_>],
) -> Result<Box<[Checked<'a>]>, Failure> {
    replay_with(registry, items, |entry, _, _| Ok(entry))
}

/// Derive the result directly from the admitted axis and the exact paths
/// replayed for that slot. No intermediate roster of unchecked results.
pub(crate) fn replay_with<'a, T>(
    registry: Registry<'a>,
    items: &[Submission<'_>],
    finish: impl Fn(Checked<'a>, &path::Input<'_>, path::Evidence<'_>) -> Result<T, path::Failure>,
) -> Result<Box<[T]>, Failure> {
    use Failure::*;
    let slots = registry.slots;
    if slots.len() > 128 || items.len() > 128 {
        return Err(Limit);
    }
    if !registry.closed || slots.is_empty() || items.len() < slots.len() {
        return Err(Incomplete);
    }
    if items.len() > slots.len() {
        return Err(Extra);
    }
    let mut bytes = MAX_BYTES;
    // One input per slot, even when file pins coincide. Borrow the matrices,
    // retain at most 128 * 2 * 128 words, and admit the entire roster first.
    let inputs = slots
        .iter()
        .zip(items)
        .enumerate()
        .map(|(i, (s, x))| {
            if s.masks.iter().any(|m| m.len() > 128) {
                return Err(Limit);
            }
            for (prev, submitted) in slots[..i].iter().zip(&items[..i]) {
                if prev.id == s.id || submitted.id == x.id {
                    return Err(Duplicate(i));
                }
                if (prev.ppin == s.ppin && (prev.root != s.root || prev.budget != s.budget))
                    || (prev.spin == s.spin && (prev.ppin != s.ppin || prev.masks != s.masks))
                {
                    return Err(Conflict(i));
                }
            }
            check_files(i, s, x, &mut bytes)?;
            scope::checked_input(x.plan, s.root, x.scopes).map_err(|e| Scope(i, e))
        })
        .collect::<Result<Box<[_]>, _>>()?;
    slots
        .iter()
        .zip(items)
        .zip(inputs)
        .enumerate()
        .map(|(i, ((&slot, x), input))| {
            let result = path::replay(&input, slot.root, x.evidence, slot.budget)
                .map_err(|e| Replay(i, e))?;
            finish(Checked { slot, result }, &input, x.evidence).map_err(|e| Replay(i, e))
        })
        .collect()
}

// Shared by roster admission and the single-slot extension replay. This
// checks file bindings only; neither function can use it as proof of a path.
pub(crate) fn check_files(
    i: usize,
    s: &Slot<'_>,
    x: &Submission<'_>,
    bytes: &mut usize,
) -> Result<(), Failure> {
    use Failure::*;
    if s.id != x.id {
        return Err(Order(i));
    }
    if x.plan_bytes.is_empty() || x.scope_bytes.is_empty() {
        return Err(Incomplete);
    }
    *bytes = bytes
        .checked_sub(x.plan_bytes.len())
        .and_then(|n| n.checked_sub(x.scope_bytes.len()))
        .ok_or(Limit)?;
    if blake3::hash(x.plan_bytes).as_bytes() != &s.ppin {
        return Err(PlanPin(i));
    }
    if blake3::hash(x.scope_bytes).as_bytes() != &s.spin {
        return Err(ScopePin(i));
    }
    // Equal cardinalities and multiplicities do not identify a repeated word.
    for side in 0..2 {
        if s.masks[side] != x.scopes[side].mask {
            return Err(Mask { slot: i, side });
        }
    }
    Ok(())
}
