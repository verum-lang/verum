//! A private packed result may be read together with unrelated slice
//! parameters. Only the initial producer and ownership move can create an
//! alias. No subsequent instruction can borrow, move or publish either slot.
use super::InstructionFlow;
use crate::llvm::Result;
use crate::llvm::array_storage::{ContainerInputs, SelectedContainer};
use verum_common::Maybe;
use verum_vbc::{
    array_storage::{ArrayResultFact, PackedElement},
    instruction::{Instruction as I, Reg},
    module::ParamDescriptor,
    types::TypeRef,
};

impl InstructionFlow {
    pub(in crate::llvm) fn private_table_reads(
        &self,
        body: &[I],
        params: &[ParamDescriptor],
        selected: impl Fn(u32, u8) -> Maybe<SelectedContainer>,
    ) -> Result<Maybe<ContainerInputs>> {
        let [
            I::Call {
                dst: tmp,
                func_id,
                args,
            },
            I::Mov { dst: owner, src },
            ..,
        ] = body
        else {
            return Ok(None);
        };
        if body.len() > 4096
            || self.entry_is_target
            || self.starts.binary_search(&1).is_ok()
            || *tmp != *src
            || tmp == owner
            || args.count != 0
            || usize::from(tmp.0.min(owner.0)) < params.len()
        {
            return Ok(None);
        }
        let Some(SelectedContainer::FreshPacked(
            fact @ ArrayResultFact::Packed {
                width,
                float,
                count,
            },
        )) = selected(*func_id, args.count)
        else {
            return Ok(None);
        };
        let stable_slice = |reg: Reg| {
            let Some(p) = params.get(usize::from(reg.0)) else {
                return false;
            };
            let ty = match &p.type_ref {
                TypeRef::Reference { inner, .. } => inner.as_ref(),
                ty => ty,
            };
            matches!(ty, TypeRef::Slice(element) if PackedElement::for_element(element).is_some())
        };
        let ordinary = |r: &Reg| r != owner && r != tmp && !stable_slice(*r);
        let scalar = |ty: &TypeRef| PackedElement::for_element(ty).is_some();
        let cleanup = super::unwind_cleanup_ranges(body);
        let mut inputs = ContainerInputs::new();
        let mut accepted = true;
        // Intersect liveness on all incoming edges. The exception arm
        // may only destroy the exact owner and rethrow, never read.
        self.propagate(
            body,
            true,
            &false,
            |block, live| {
                for pc in block {
                    if pc < 2 {
                        continue;
                    }
                    let ok = match &body[pc] {
                        I::GetE { dst, arr, idx } if ordinary(dst) && ordinary(idx) => {
                            if arr == owner && *live {
                                inputs.insert(pc, (*owner, Some(fact)));
                                true
                            } else {
                                stable_slice(*arr)
                            }
                        }
                        I::DropTyped {
                            src,
                            type_ref: TypeRef::Array { element, length },
                        } if src == owner => {
                            let exceptional = cleanup.contains_key(&pc);
                            let valid = (*live || exceptional)
                                && *length == count
                                && PackedElement::for_element(element)
                                    == Some(PackedElement { width, float });
                            *live = false;
                            valid
                        }
                        I::DropTyped { src, type_ref } => ordinary(src) && scalar(type_ref),
                        I::CallM {
                            dst,
                            receiver,
                            args,
                            ..
                        } => ordinary(dst) && args.count == 0 && stable_slice(*receiver),
                        I::CbgrExtended { sub_op, operands }
                            if *sub_op == verum_vbc::instruction::CbgrSubOpcode::SliceLen as u8 =>
                        {
                            use verum_vbc::encoding::decode_reg;
                            let mut offset = 0;
                            let dst = decode_reg(operands, &mut offset).ok();
                            let slice = decode_reg(operands, &mut offset).ok();
                            offset == operands.len()
                                && dst.as_ref().is_some_and(ordinary)
                                && slice.is_some_and(stable_slice)
                        }
                        I::Len { dst, arr, .. } => ordinary(dst) && stable_slice(*arr),
                        I::SetCallWitness { .. }
                        | I::TryEnd
                        | I::RethrowException
                        | I::Nop
                        | I::Jmp { .. }
                        | I::RetV => true,
                        I::TryBegin { handler_offset } => pc
                            .checked_add_signed(*handler_offset as isize)
                            .is_some_and(|start| cleanup.contains_key(&start)),
                        I::JmpIf { cond, .. } | I::JmpNot { cond, .. } => ordinary(cond),
                        I::LoadI { dst, .. }
                        | I::LoadSmallI { dst, .. }
                        | I::LoadK { dst, .. }
                        | I::LoadTrue { dst }
                        | I::LoadFalse { dst }
                        | I::LoadUnit { dst } => ordinary(dst),
                        I::Mov { dst, src } | I::CvtToI { dst, src } => {
                            ordinary(dst) && ordinary(src)
                        }
                        I::CloneTyped { dst, src, type_ref } => {
                            ordinary(dst) && ordinary(src) && scalar(type_ref)
                        }
                        I::Bitwise { dst, a, b, .. }
                        | I::BinaryI { dst, a, b, .. }
                        | I::CmpI { dst, a, b, .. }
                        | I::CmpU { dst, a, b, .. } => ordinary(dst) && ordinary(a) && ordinary(b),
                        I::GetF { dst, obj, .. } => ordinary(dst) && ordinary(obj),
                        I::SetF { obj, value, .. } => ordinary(obj) && ordinary(value),
                        I::Ret { value } => ordinary(value),
                        _ => false,
                    };
                    if !ok {
                        accepted = false;
                        return;
                    }
                }
            },
            |prior, incoming| {
                let changed = *prior && !*incoming;
                *prior &= *incoming;
                changed
            },
        )?;
        Ok((accepted && !inputs.is_empty()).then_some(inputs))
    }
}
