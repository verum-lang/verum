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

/// Inputs available to a registrar before any witness is read.
#[derive(Clone, Copy)]
pub struct Registration<'a> {
    pub id: u64,
    pub plan_bytes: &'a [u8],
    pub scope_bytes: &'a [u8],
    pub plan: path::Plan<'a>,
    pub scopes: [scope::Scope<'a>; 2],
}

impl<'a> Submission<'a> {
    pub(crate) fn registration(self) -> Registration<'a> {
        let Self { id, plan_bytes, scope_bytes, plan, scopes, .. } = self;
        Registration { id, plan_bytes, scope_bytes, plan, scopes }
    }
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
    let inputs = items.iter().map(|x| x.registration());
    let ready = admit(registry, inputs, |i, slot, item| {
        scope::checked_input(item.plan, slot.root, item.scopes).map_err(|e| Failure::Scope(i, e))
    })?;
    ready.replay(items.iter().map(|item| (item.id, item.evidence)), finish)
}

// Borrow the exact approved axes and matrices, one per slot even for
// identical pins. No external caller can construct this capability.
pub(crate) struct Admitted<'s, 'p> {
    slots: &'s [Slot<'s>],
    inputs: Box<[path::Input<'p>]>,
    // Zero for unique roots. Repeated roots share a private replay record.
    groups: [u8; 128],
    group_count: usize,
}

fn count(expected: usize, actual: usize, closed: bool) -> Result<(), Failure> {
    if expected > 128 || actual > 128 {
        return Err(Failure::Limit);
    }
    if !closed || expected == 0 || actual < expected {
        return Err(Failure::Incomplete);
    }
    if actual > expected {
        return Err(Failure::Extra);
    }
    Ok(())
}

/// Admit all slots, files and typed data before beginning the first path.
pub(crate) fn admit<'s, 'p, E: From<Failure>>(
    registry: Registry<'s>,
    items: impl ExactSizeIterator<Item = Registration<'p>>,
    check: impl Fn(usize, Slot<'s>, Registration<'p>) -> Result<path::Input<'p>, E>,
) -> Result<Admitted<'s, 'p>, E> {
    use Failure::*;
    let slots = registry.slots;
    count(slots.len(), items.len(), registry.closed)?;
    let mut bytes = MAX_BYTES;
    let mut groups = [0u8; 128];
    let mut group_count = 0usize;
    let inputs = slots
        .iter()
        .zip(items)
        .enumerate()
        .map(|(i, (s, x))| {
            if s.masks.iter().any(|m| m.len() > 128) {
                return Err(Limit.into());
            }
            // All earlier submitted IDs have already matched their slots.
            for (j, prev) in slots[..i].iter().enumerate() {
                if prev.id == s.id || prev.id == x.id {
                    return Err(Duplicate(i).into());
                }
                if (prev.ppin == s.ppin && (prev.root != s.root || prev.budget != s.budget))
                    || (prev.spin == s.spin && (prev.ppin != s.ppin || prev.masks != s.masks))
                {
                    return Err(Conflict(i).into());
                }
                if groups[i] == 0 && prev.root == s.root {
                    if groups[j] == 0 {
                        // At most 64 disjoint groups within a 128-slot roster.
                        group_count += 1;
                        groups[j] = group_count as u8;
                    }
                    groups[i] = groups[j];
                }
            }
            check_files(i, s, &x, &mut bytes)?;
            check(i, *s, x)
        })
        .collect::<Result<Box<[_]>, E>>()?;
    Ok(Admitted {
        slots,
        inputs,
        groups,
        group_count,
    })
}

impl<'s,'p> Admitted<'s, 'p> {
    pub(crate) fn entries(&self) -> impl ExactSizeIterator<Item = (Slot<'s>, &path::Input<'p>)> {
        self.slots.iter().copied().zip(&self.inputs)
    }

    pub(crate) fn replay<'e, T>(
        self,
        evidence: impl ExactSizeIterator<Item = (u64, path::Evidence<'e>)>,
        mut finish: impl FnMut(Checked<'s>, &path::Input<'_>, path::Evidence<'e>) -> Result<T, path::Failure>,
    ) -> Result<Box<[T]>, Failure> {
        count(self.slots.len(), evidence.len(), true)?;
        // A local memo only for repeated admitted roots. Every ID, file,
        // scope and matrix was independently checked before any path here.
        type Record<'a> = (usize, path::Evidence<'a>, path::Checked);
        let mut verified = std::iter::repeat_n(None, self.group_count)
            .collect::<Box<[Option<Record<'e>>]>>();
        self.slots
            .iter()
            .zip(&self.inputs)
            .zip(evidence)
            .enumerate()
            .map(|(i, ((&slot, input), (id, proof)))| {
                if id != slot.id {
                    return Err(Failure::Order(i));
                }
                let group = usize::from(self.groups[i]).checked_sub(1);
                let result = match group.and_then(|g| verified[g]) {
                    Some((j, prior, checked))
                        if slot.budget >= checked.steps
                            && prior == proof
                            && input.same_problem(&self.inputs[j]) =>
                    {
                        checked
                    }
                    _ => {
                        // Replaying on any difference (including a smaller cap)
                        // preserves the first error, even on malformed evidence.
                        let checked = path::replay(input, slot.root, proof, slot.budget)
                            .map_err(|e| Failure::Replay(i, e))?;
                        if let Some(g) = group {
                            verified[g] = Some((i, proof, checked));
                        }
                        checked
                    }
                };
                // Pass the original logical cost, not a discounted cache hit.
                finish(Checked { slot, result }, input, proof).map_err(|e| Failure::Replay(i, e))
            })
            .collect()
    }
}

// Shared by roster admission and the single-slot extension replay. This
// checks file bindings only; neither function can use it as proof of a path.
pub(crate) fn check_files(
    i: usize,
    s: &Slot<'_>,
    x: &Registration<'_>,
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
