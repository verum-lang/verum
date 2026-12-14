//! Read-only fixed byte views. The formal type constrains the required
//! length. Only sealed call operands can establish a full slice cell.
use super::{ArrayResultFact as Fact, ArrayStorage, operands::Operands};
use verum_common::{Map, Maybe, Set};
use verum_vbc::{
    instruction::{Instruction as I, Reg},
    module::ParamDescriptor,
    types::{TypeId, TypeRef},
};

/// No slot alias, capture, write, drop or return of a candidate is allowed.
/// Include the entire body so loops cannot change the entry contract.
pub(super) fn required(body: &[I], parameters: &[ParamDescriptor]) -> Maybe<Map<Reg, u64>> {
    if body.len() > 4096
        || !parameters.iter().any(|p| {
            matches!(&p.type_ref,
        TypeRef::Array { element, .. } if matches!(element.as_ref(), TypeRef::Concrete(TypeId::U8)))
        })
    {
        return None;
    }
    let mut inputs = Set::new();
    let mut counts = Map::new();
    for op in body {
        let I::GetE { arr, .. } = op else { continue };
        let formal = parameters.get(usize::from(arr.0))?;
        // Lowered shared references may have the same TypeRef as a value.
        // A by-value argument cannot satisfy the independent cell proof.
        let TypeRef::Array { element, length } = &formal.type_ref else {
            return None;
        };
        if formal.is_mut || !matches!(element.as_ref(), TypeRef::Concrete(TypeId::U8)) {
            return None;
        }
        inputs.insert(*arr);
        if inputs.len() > 64 {
            return None;
        }
        counts.insert(*arr, *length);
    }
    if counts.is_empty() {
        return None;
    }
    for op in body {
        match op {
            I::Jmp { .. } | I::Nop | I::RetV => {}
            I::JmpIf { cond, .. } | I::JmpNot { cond, .. } if !inputs.contains(cond) => {}
            I::Ret { value } if !inputs.contains(value) => {}
            I::DropTyped { src, type_ref }
                if !inputs.contains(src) && verum_vbc::drop_plan::has_trivial_cleanup(type_ref) => {
            }
            I::LoadI { .. }
            | I::LoadSmallI { .. }
            | I::LoadUnit { .. }
            | I::LoadTrue { .. }
            | I::LoadFalse { .. }
            // Returning a byte place by value emits an explicit scalar
            // copy. Neither operand may alias a borrowed parameter.
            | I::CloneTyped { type_ref: TypeRef::Concrete(TypeId::U8), .. }
            | I::GetE { .. }
            | I::CmpI { .. }
            | I::CmpU { .. }
            | I::BinaryI { .. }
            | I::Bitwise { .. }
            | I::Mov { .. }
                if Operands::decode(op)?.preserves_slice_parameters(&inputs) => {}
            _ => return None,
        }
    }
    Some(counts)
}

impl ArrayStorage {
    /// Called only by native RefSlice emission after materializing a shared
    /// unit-stride cell. The CFG proof must identify a live allocation. Neither
    /// a stride hint nor the declared length is allocation evidence.
    pub(in crate::llvm) fn observe_byte_view(&mut self, dst: Reg, src: Reg, start: Reg, len: Reg) {
        if let Some((
            base,
            Some(Fact::Packed {
                width: 1,
                float: false,
                count,
            }),
        )) = self.projection
            && src == base
            && self.facts.get(start) == Some(Fact::Integer(0))
            && let Ok(extent) = i64::try_from(count)
            && self.facts.get(len) == Some(Fact::Integer(extent))
        {
            if self.byte_views.len() < 64 {
                self.byte_views.insert(dst, count);
            }
        }
    }

    /// Only moves, scalar setup or another range borrow in one block can intervene before
    /// a direct call. Consume the evidence at the first call.
    pub(super) fn advance_views(&mut self, op: &I) {
        if self.byte_views.is_empty() {
            return;
        }
        match op {
            I::Mov { dst, src } => {
                let prior = self.byte_views.get(src).copied();
                self.byte_views.remove(dst);
                if let Some(count) = prior
                    && self.byte_views.len() < 64
                {
                    self.byte_views.insert(*dst, count);
                }
            }
            I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } | I::UnaryI { dst, .. } => {
                self.byte_views.remove(dst);
            }
            I::CbgrExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefSlice.to_byte() =>
            {
                match verum_vbc::encoding::SliceProjectionLayout::decode(operands, &mut 0) {
                    Ok(([dst, ..], _)) => {
                        self.byte_views.remove(&dst);
                    }
                    Err(_) => self.byte_views.clear(),
                }
            }
            I::Call { .. } => {}
            _ => self.byte_views.clear(),
        }
    }
}
