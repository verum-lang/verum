//! A field containing a mutable Text borrow carries a word supplied by its
//! constructor. The field address itself is not the address of the Text.
//! Only follow an unchanged owner up to this specific observation.

use super::{I, Reg, TextCategory, TextSubOpcode, borrowed_fields};
use crate::llvm::vbc_lowering::instruction_flow::Edges;
use verum_common::List;
use verum_llvm::{types::BasicTypeEnum, values::InstructionOpcode};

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
