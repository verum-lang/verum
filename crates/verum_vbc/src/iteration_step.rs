//! Receiver isolation shared by cursor cleanup and private result slots.
pub(crate) mod flow;
pub(crate) mod ownership;
mod private;
pub use private::{PrivateScalarStep, StepRefusal, StepSite, private_scalar_step};

use crate::{
    instruction::{Instruction, Reg},
    types::{TypeId, TypeRef},
};

pub(crate) fn scalar(ty: &TypeRef) -> bool {
    matches!(ty, TypeRef::Concrete(id) if id.is_integer() || *id == TypeId::BOOL)
}

/// Only field operations may observe the exclusive receiver. In particular
/// it cannot be copied into a result, projected by address, captured, stored
/// or passed on. Inspect every instruction, including untaken branches.
pub(crate) fn isolated_step(op: &Instruction, fields: usize) -> bool {
    use Instruction::*;
    let other = |slot: &Reg| slot.0 != 0;
    match op {
        GetF {
            dst,
            obj: Reg(0),
            field_idx,
        } => other(dst) && (*field_idx as usize) < fields,
        SetF {
            value,
            obj: Reg(0),
            field_idx,
        } => other(value) && (*field_idx as usize) < fields,
        Mov { dst, src } => other(src) && other(dst),
        CloneTyped { dst, src, type_ref } => other(src) && other(dst) && scalar(type_ref),
        DropTyped { src, type_ref } => other(src) && scalar(type_ref),
        LoadI { dst, .. }
        | LoadSmallI { dst, .. }
        | LoadFalse { dst }
        | LoadTrue { dst }
        | MakeVariantTyped { dst, .. } => other(dst),
        BinaryI { dst, a, b, .. } | CmpI { dst, a, b, .. } => other(a) && other(b) && other(dst),
        SetVariantData { variant, value, .. } => other(variant) && other(value),
        Jmp { .. } | Nop => true,
        JmpIf { cond, .. } | JmpNot { cond, .. } => other(cond),
        Ret { value } => other(value),
        _ => false,
    }
}
