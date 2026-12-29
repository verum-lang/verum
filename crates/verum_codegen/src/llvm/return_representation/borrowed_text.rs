//! A field containing a mutable Text borrow carries a word supplied by its
//! constructor. The field address itself is not the address of the Text.
//! Only follow an unchanged owner up to this specific observation.

use super::{I, Reg, TextCategory, TextSubOpcode, TypeRef, VbcModule, borrowed_fields};
use crate::llvm::vbc_lowering::instruction_flow::Edges;
use verum_common::List;
use verum_llvm::{types::BasicTypeEnum, values::InstructionOpcode};
use verum_vbc::{encoding, instruction::CbgrSubOpcode, value::Capabilities};

/// A protected constructor can return normally before its cleanup handler.
/// Require a single straight-line region followed by cleanup and rethrow.
/// No exceptional path may supply a second result.
pub(super) fn protected_return(body: &[I]) -> Option<(usize, Reg)> {
    let I::TryBegin { handler_offset } = body.first()? else { return None };
    let handler = usize::try_from(*handler_offset).ok()?;
    let [I::TryBegin { .. }, init @ .., I::TryEnd, I::Ret { value }] = body.get(..handler)?
    else { return None };
    if init.iter().any(|op| !matches!(Edges::of(op), Edges::Next) || matches!(op, I::TryEnd)) {
        return None;
    }
    let [drops @ .., I::RethrowException] = body.get(handler..)? else { return None };
    // The unwind block must only repeat the same concrete cleanups.
    // Matching concrete ids avoids walking nested types in malformed bodies.
    let normal = init.get(init.len().checked_sub(drops.len())?..)?;
    if drops.is_empty() || !normal.iter().zip(drops).all(|(normal, unwind)| matches!(
        (normal, unwind),
        (I::DropTyped { src: arg, type_ref: TypeRef::Concrete(owner) },
         I::DropTyped { src: other, type_ref: TypeRef::Concrete(other_owner) })
            if arg == other && owner == other_owner
    )) {
        return None;
    }
    Some((handler - 1, *value))
}

/// Use the declaration-driven operations for a sibling value. A user
/// retain, destructor, callable or unresolved carrier is a barrier.
pub(super) fn structural_record(module: &VbcModule, ty: &TypeRef) -> bool {
    use verum_vbc::{copy_plan::{self, CopyNode}, drop_plan::{self, DropPlan}};
    let TypeRef::Concrete(id) = ty else { return false };
    let Ok(copy) = copy_plan::build(module, ty) else { return false };
    if !matches!(copy.nodes.first(), Some(CopyNode::Record { owner, .. }) if owner == id)
        || !copy.nodes.iter().all(|node| matches!(node,
            CopyNode::Identity | CopyNode::Text | CopyNode::Record { .. } | CopyNode::Sum { .. }))
    {
        return false;
    }
    let Ok(drop) = drop_plan::build(module, ty) else { return false };
    let mut pending = List::from_iter([&drop]);
    while let Some(plan) = pending.pop() {
        match plan {
            DropPlan::Ignore | DropPlan::Text => {}
            DropPlan::Record { fields, .. } => pending.extend(fields.iter()),
            DropPlan::Sum { variants, .. } => {
                pending.extend(variants.iter().flat_map(|(_, fields)| fields.iter()));
            }
            _ => return false,
        }
    }
    true
}

/// The slot receipt alone is also emitted for addressed narrow scalars.
/// Only a real word-sized local can be reloaded as a descriptor handle.
pub(super) fn word_cell(sites: &[super::ReferenceSite<'_>], pc: usize, dst: Reg) -> bool {
    sites.iter().any(|site| {
        site.instruction == pc
            && site.kind == super::ReferenceSiteKind::SlotOutput(dst.0)
            && site.anchor.is_some_and(|slot| {
                slot.get_opcode() == InstructionOpcode::Alloca
                    && matches!(slot.get_allocated_type(), Ok(BasicTypeEnum::IntType(t)) if t.get_bit_width() == 64)
            })
    })
}

/// Only ordinary, unrelated temporaries can be created or retired here.
/// In particular an alias of the parent, a store into it, or an opaque
/// instruction cannot establish that the field still has its initial word.
fn preserves(op: &I, parent: Reg, field: u32) -> bool {
    match op {
        I::LoadK { dst, .. } | I::New { dst, .. } => *dst != parent,
        I::Concat { dst, a, b } => *dst != parent && *a != parent && *b != parent,
        I::TextExtended { sub_op, operands }
            if TextSubOpcode::from_byte(*sub_op).is_some_and(|op| {
                op.meta().category == TextCategory::ConvertToText
                    || matches!(
                        op,
                        TextSubOpcode::ByteLen
                            | TextSubOpcode::IsEmpty
                            | TextSubOpcode::Capacity
                            | TextSubOpcode::Copy
                            | TextSubOpcode::AsBytes
                    )
            }) =>
        {
            crate::llvm::instruction::exact_operand_registers::<2>(operands)
                .is_ok_and(|regs| !regs.contains(&parent))
        }
        // The proof starts at an unpublished constructor result. No
        // preceding operation on a successful path can have copied its
        // address into one of these unrelated registers.
        I::DropTyped { src, .. } | I::DropRef { src } => *src != parent,
        I::TryBegin { .. } | I::TryEnd => true,
        I::Ref { dst, src } | I::RefLocal { dst, src } => *dst != parent && *src != parent,
        I::IsVar { dst, value, .. } => *dst != parent && *value != parent,
        I::GetVariantData { dst, variant, .. } | I::GetVariantDataRef { dst, variant, .. } => {
            *dst != parent && *variant != parent
        }
        _ => borrowed_fields::stable_input(std::slice::from_ref(op), parent, field),
    }
}

/// Preparing a shared field of a different operand does not expose or
/// replace the writer. Require the whole projection and in-place attenuation,
/// not just a register that happens to carry an address.
fn shared_field_argument(project: &I, attenuate: &I, parent: Reg) -> bool {
    let I::CbgrExtended { sub_op: projection, operands: field } = project else { return false };
    let I::CbgrExtended { sub_op: grant, operands } = attenuate else { return false };
    if *projection != CbgrSubOpcode::RefField.to_byte() || *grant != CbgrSubOpcode::CapAttenuate.to_byte() {
        return false;
    }
    let Ok(([dst, base], _)) = encoding::decode_record_field_projection(field, &mut 0) else { return false };
    let mut cursor = 0;
    dst != parent && base != parent && dst != base
        && encoding::decode_reg(operands, &mut cursor).ok() == Some(dst)
        && encoding::decode_reg(operands, &mut cursor).ok() == Some(dst)
        && operands[cursor..] == Capabilities::READ_ONLY.0.to_le_bytes()
}

/// Walk the predecessors of the observation, including loop backedges. A
/// call in a sibling branch can publish the parent without affecting this
/// read. An exceptional re-entry cannot provide a normal reaching value.
pub(super) fn stable_at(body: &[I], end: usize, parent: Reg, field: u32) -> bool {
    if end >= body.len() || body.len() > 256 {
        return false;
    }
    let mut predecessors = List::from_elem(List::new(), body.len() + 1);
    for (pc, op) in body.iter().enumerate() {
        let edges = Edges::of(op);
        if matches!(edges, Edges::Switch { .. })
            || edges
                .successors(pc, body.len(), |next| predecessors[next].push(pc))
                .is_err()
        {
            return false;
        }
    }
    let mut seen = List::from_elem(false, body.len());
    let mut pending = List::from_iter([end]);
    while let Some(pc) = pending.pop() {
        if std::mem::replace(&mut seen[pc], true) {
            continue;
        }
        for &previous in &predecessors[pc] {
            // The grant must be reached only through this projection.
            if let Some(project) = previous.checked_sub(1)
                && predecessors[previous].as_slice() == [project]
                && shared_field_argument(&body[project], &body[previous], parent)
            {
                pending.push(project);
                continue;
            }
            if (matches!(body[previous], I::TryBegin { handler_offset }
                if handler_offset == 1 || pc != previous + 1))
                || !preserves(&body[previous], parent, field)
            {
                return false;
            }
            pending.push(previous);
        }
    }
    seen[0]
}
