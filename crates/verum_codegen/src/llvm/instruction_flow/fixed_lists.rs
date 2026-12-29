//! Induction witness for the word List built by emit_list_repeat.
//! The proof supplies a guarded initialized prefix, never a packed layout
//! or a contract for a caller's argument. Recovery gets no successful exit.
use super::super::Edges;
#[path = "word_loans.rs"]
mod word_loans;
use super::FlowState;
use crate::llvm::Result;
use verum_common::{List, Map, Maybe};
use verum_vbc::{
    Instruction as I, Reg, TypeId, TypeRef, VbcModule,
    instruction::{CompareOp, UnaryIntOp},
    module::{ConstId, Constant},
};

pub(super) struct Repeat {
    pub(super) origin: u64,
    element: TypeId,
    length: usize,
    list: Reg,
}

fn integer(op: &I) -> Maybe<(Reg, i64)> {
    match *op {
        I::LoadI { dst, value } => Some((dst, value)),
        I::LoadSmallI { dst, value } => Some((dst, i64::from(value))),
        _ => None,
    }
}

/// Every path to the handoff traverses the unique preheader and leaves
/// through the failed comparison. By induction, length == counter at the
/// head. A successful trip appends one initialized word and increments
/// exactly once. Check the seed itself, not merely the clone annotation.
fn witness(
    module: &VbcModule,
    ops: &[I],
    incoming: &[u8],
    origin: u64,
) -> Maybe<Repeat> {
    let [
        extent,
        I::NewList { dst: list, .. },
        literal,
        I::Mov { dst: seed, src },
        zero,
        I::CmpI { op: CompareOp::Lt, dst: condition, a, b },
        I::JmpNot { cond, offset: 5 },
        I::CloneTyped { dst: word, src: from, type_ref: TypeRef::Concrete(element) },
        I::ListPush { list: receiver, val },
        I::UnaryI { op: UnaryIntOp::Inc, dst: next, src: prior },
        I::Jmp { offset: -5 },
        I::DropTyped { src: retired, type_ref: TypeRef::Concrete(drop_type) },
        I::Mov { dst: owner, src: handoff },
    ] = ops else { return None };
    let (limit, count) = integer(extent)?;
    let (counter, 0) = integer(zero)? else { return None };
    let (value, scalar) = match *literal {
        I::LoadK { dst, const_id } => match module.get_constant(ConstId(const_id))? {
            Constant::Float(_) => (dst, TypeId::FLOAT),
            Constant::Int(_) => (dst, TypeId::INT),
            _ => return None,
        },
        _ => (integer(literal)?.0, TypeId::INT),
    };
    if count <= 0 || count > i64::MAX / 8
        || incoming.iter().enumerate().skip(1).any(|(i, &n)| n != if i == 5 { 2 } else { 1 })
        || *src != value || *from != *seed || retired != seed
        || *element != scalar || drop_type != element
        || *a != counter || *b != limit || cond != condition
        || *prior != counter || *next != counter
        || receiver != list || val != word || handoff != list || owner == list
    {
        return None;
    }
    // Literal, comparison result and cloned value can reuse dead temporaries,
    // but never the live seed, header, counter or invariant upper bound.
    let live = [*list, limit, *seed, counter];
    if live.iter().enumerate().any(|(i, r)| live[..i].contains(r))
        || [*list, limit, *seed].contains(&value)
        || live.contains(condition) || live.contains(word)
    {
        return None;
    }
    Some(Repeat { origin, element: scalar, length: usize::try_from(count).ok()?, list: *list })
}

pub(super) fn repetitions(
    body: &[I],
    module: &VbcModule,
    allocations: &Map<usize, u64>,
) -> Result<Map<usize, Repeat>> {
    let mut result = Map::new();
    if allocations.is_empty() || !body.iter().any(|op| matches!(op, I::ListPush { .. })) {
        return Ok(result);
    }
    let mut incoming = List::from_elem(0u8, body.len() + 1);
    for (pc, op) in body.iter().enumerate() {
        Edges::of(op).successors(pc, body.len(), |target| {
            incoming[target] = incoming[target].saturating_add(1);
        })?;
    }
    for (&pc, &origin) in allocations {
        let Some(start) = pc.checked_sub(1) else { continue };
        let handoff = pc + 11;
        if let Some(ops) = body.get(start..=handoff)
            && let Some(repeat) = witness(module, ops, &incoming.as_slice()[start..=handoff], origin)
        {
            result.insert(handoff, repeat);
        }
    }
    Ok(result)
}

impl FlowState {
    /// A structural copy also observes the whole live storage. An earlier
    /// projection pass without a selected producer may have no layout for
    /// this copy. Match the exact literal, extent and still-live incarnation.
    pub(super) fn fixed_list_copy(&self, op: &I, repeats: &Map<usize, Repeat>) -> Maybe<Reg> {
        let I::CloneTyped { dst, src, type_ref: TypeRef::Array { element, length } } = op
        else { return None };
        let bit = self.slots.get(src)?.exact;
        if bit & self.repeated == 0 || self.slots.get(dst).is_some_and(|o| o.possible != 0) {
            return None;
        }
        let producer = repeats.values().find(|repeat| repeat.origin == bit)?;
        (*length == producer.length as u64
            && self.initialized.get(&bit) == Some(&producer.length)
            && **element == TypeRef::Concrete(producer.element))
            .then_some(*src)
    }

    pub(super) fn complete_repeat(&mut self, repeat: &Repeat) {
        if self.slots.get(&repeat.list).is_some_and(|o| o.exact == repeat.origin) {
            self.initialized.insert(repeat.origin, repeat.length);
            self.repeated |= repeat.origin;
        }
    }

    /// An indexed store changes no header fields. A live alias used as an
    /// index, result, or stored word is never certified by this proof.
    pub(super) fn fixed_list_access(&self, op: &I) -> Maybe<(Reg, Reg, u64)> {
        let (arr, idx, other) = match *op {
            I::GetE { arr, idx, dst } => (arr, idx, dst),
            I::SetE { arr, idx, value } => (arr, idx, value),
            _ => return None,
        };
        let origin = self.slots.get(&arr)?.exact;
        if origin & self.repeated == 0
            || [idx, other].iter().any(|r| self.slots.get(r).is_some_and(|o| o.possible != 0))
        {
            return None;
        }
        let length = *self.initialized.get(&origin)?;
        Some((arr, idx, length as u64))
    }
}
