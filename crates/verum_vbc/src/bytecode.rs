//! Instruction bytecode encoding and decoding.
//!
//! This module provides functions to encode [`Instruction`] values to binary bytecode
//! and decode them back. The encoding is designed for:
//!
//! - **Compactness**: Common operations use fewer bytes
//! - **Determinism**: Same instruction always produces same bytes
//! - **Roundtrip safety**: `decode(encode(instr)) == instr`
//!
//! # Encoding Format
//!
//! Each instruction is encoded as:
//! ```text
//! [opcode:u8] [operands...]
//! ```
//!
//! ## Operand Encoding
//!
//! | Type | Encoding |
//! |------|----------|
//! | `Reg` | 1-2 bytes (r0-127 = 1 byte, r128+ = 2 bytes) |
//! | `RegRange` | Reg + u8 count |
//! | `i8` | 1 byte fixed |
//! | `i32` | Signed VarInt (ZigZag) |
//! | `i64` | Signed VarInt (ZigZag) |
//! | `u32` | VarInt |
//! | `f64` | 8 bytes little-endian |
//! | `bool` | 1 byte (0/1) |
//! | `Vec<T>` | VarInt length + elements |
//! | `Option<T>` | 1 byte flag + optional value |
//! | `Enum` | 1 byte discriminant |
//!
//! # Examples
//!
//! ```ignore
//! use verum_vbc::bytecode::{encode_instruction, decode_instruction};
//! use verum_vbc::instruction::{Instruction, Reg};
//!
//! // Encode an instruction
//! let instr = Instruction::Mov { dst: Reg(0), src: Reg(1) };
//! let mut bytes = Vec::new();
//! encode_instruction(&instr, &mut bytes);
//!
//! // Decode it back
//! let mut offset = 0;
//! let decoded = decode_instruction(&bytes, &mut offset).unwrap();
//! assert_eq!(decoded, instr);
//! ```

use crate::encoding::{
    decode_bytes, decode_f32, decode_f64, decode_reg, decode_reg_range, decode_signed_varint, decode_u8,
    decode_varint, encode_f64, encode_reg, encode_reg_range, encode_signed_varint, encode_varint,
};
use crate::error::{VbcError, VbcResult};
use crate::instruction::{
    BinaryFloatOp, BinaryGenericOp, BinaryIntOp, BitwiseOp, CmpSubOpcode, CompareOp,
    FloatToIntMode, GpuSubOpcode, GradMode, HeapSlotAction, Instruction, MemSubOpcode, Opcode, Reg, TensorBinaryOp,
    TensorCumulativeOp, TensorDType, TensorExtSubOpcode, TensorPoolOp, TensorReduceOp,
    TensorSubOpcode, TensorUnaryOp, UnaryFloatOp, UnaryIntOp,
};
// `ExtendedSubOpcode` is consumed both by the encoder (typed
// `MakeVariantTyped` arm — #146 Phase 3a) and by the test
// assertions; promote it out of `#[cfg(test)]` so the production
// path can reference the documented sub-op constants.
use crate::instruction::ExtendedSubOpcode;
#[cfg(test)]
use crate::instruction::RegRange;
use crate::types::{CbgrTier, ContextRef, Mutability, TypeId, TypeParamId, TypeRef};

// ============================================================================
// Instruction Encoding
// ============================================================================

mod relocation;
pub(crate) use relocation::Layout as RelocationLayout;

/// Encodes an instruction to bytecode.
///
/// Appends the encoded bytes to `output` and returns the number of bytes written.
pub fn encode_instruction(instr: &Instruction, output: &mut Vec<u8>) -> usize {
    encode_one(instr, output, None)
}

fn encode_one(
    instr: &Instruction,
    output: &mut Vec<u8>,
    mut layout: Option<&mut RelocationLayout>,
) -> usize {
    let mut displacement = |offset: i32, bytes: &mut Vec<u8>| {
        if let Some(plan) = layout.as_deref_mut() {
            plan.record(offset, bytes);
        } else {
            encode_signed_varint(i64::from(offset), bytes);
        }
    };
    let start_len = output.len();

    match instr {
        // ====================================================================
        // Data Movement
        // ====================================================================
        Instruction::Mov { dst, src } => {
            output.push(Opcode::Mov.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        // Generic-witness sidecar (#44-B):
        // `[0x1F][0x02][varint:count][TypeRef * count]`.
        Instruction::SetCallWitness { type_args } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::SetCallWitness.to_byte());
            encode_varint(type_args.len() as u64, output);
            for tr in type_args {
                encode_type_ref(tr, output);
            }
        }

        Instruction::BindProtocolReceiver { receiver, application } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::BindProtocolReceiver.to_byte());
            encode_type_ref(receiver, output);
            encode_type_ref(application, output);
        }

        Instruction::BindMethodReceiver { type_ref } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::BindMethodReceiver.to_byte());
            encode_type_ref(type_ref, output);
        }

        Instruction::ProvideContextMethods { ctx_type, value, body_offset, receiver, methods } => {
            output.extend([Opcode::Extended.to_byte(), ExtendedSubOpcode::ProvideContextMethods.to_byte()]);
            encode_varint(u64::from(*ctx_type), output);
            encode_reg(*value, output);
            displacement(*body_offset, output);
            encode_type_ref(receiver, output);
            encode_varint(methods.len() as u64, output);
            for method in methods { encode_varint(u64::from(method.0), output); }
        }
        Instruction::CallContextMethod { dst, receiver, ctx_type, member, args } => {
            output.extend([Opcode::Extended.to_byte(), ExtendedSubOpcode::CallContextMethod.to_byte()]);
            encode_reg(*dst, output);
            encode_reg(*receiver, output);
            encode_varint(u64::from(*ctx_type), output);
            encode_varint(u64::from(*member), output);
            encode_reg_range(*args, output);
        }

        Instruction::TypeResource { dst, type_ref } | Instruction::TargetHasAtomic { dst, type_ref } => {
            output.push(Opcode::Extended.to_byte());
            output.push(if matches!(instr, Instruction::TargetHasAtomic { .. }) {
                ExtendedSubOpcode::TargetHasAtomic
            } else { ExtendedSubOpcode::TypeResource }.to_byte());
            encode_reg(*dst, output);
            encode_type_ref(type_ref, output);
        }

        Instruction::TargetHasFeature { dst, feature } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::TargetHasFeature.to_byte());
            encode_reg(*dst, output);
            encode_reg(*feature, output);
        }

        Instruction::Exp10 { dst, src, type_ref } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::Exp10.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_type_ref(type_ref, output);
        }
        Instruction::BoundedInteger { op, dst, a, b, type_ref } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::BoundedInteger.to_byte());
            output.push(*op as u8);
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
            encode_type_ref(type_ref, output);
        }
        Instruction::RemQuo { dst, a, b, type_ref } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::RemQuo.to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
            encode_type_ref(type_ref, output);
        }
        Instruction::ScalarBitcast { dst, src, source, target } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::ScalarBitcast.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_type_ref(source, output);
            encode_type_ref(target, output);
        }
        Instruction::InitMemory { dst, type_ref, zeroed } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::InitMemory.to_byte());
            encode_reg(*dst, output);
            output.push(u8::from(*zeroed));
            encode_type_ref(type_ref, output);
        }
        Instruction::CloneTyped { dst, src, type_ref } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::CloneTyped.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_type_ref(type_ref, output);
        }
        Instruction::RetainCopy { dst, src, counter, type_ref } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::RetainCopy.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg(*counter, output);
            encode_type_ref(type_ref, output);
        }
        Instruction::DropTyped { src, type_ref } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::DropTyped.to_byte());
            encode_reg(*src, output);
            encode_type_ref(type_ref, output);
        }

        Instruction::LoadK { dst, const_id } => {
            output.push(Opcode::LoadK.to_byte());
            encode_reg(*dst, output);
            encode_varint(*const_id as u64, output);
        }

        Instruction::LoadI { dst, value } => {
            output.push(Opcode::LoadI.to_byte());
            encode_reg(*dst, output);
            encode_signed_varint(*value, output);
        }

        Instruction::LoadF { dst, value } => {
            output.push(Opcode::LoadF.to_byte());
            encode_reg(*dst, output);
            encode_f64(*value, output);
        }

        Instruction::LoadTrue { dst } => {
            output.push(Opcode::LoadTrue.to_byte());
            encode_reg(*dst, output);
        }

        Instruction::LoadFalse { dst } => {
            output.push(Opcode::LoadFalse.to_byte());
            encode_reg(*dst, output);
        }

        Instruction::LoadUnit { dst } => {
            output.push(Opcode::LoadUnit.to_byte());
            encode_reg(*dst, output);
        }

        Instruction::LoadT { dst, type_ref } => {
            output.push(Opcode::LoadT.to_byte());
            encode_reg(*dst, output);
            encode_type_ref(type_ref, output);
        }

        Instruction::TypeIdentity { dst, type_ref } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::TypeIdentity.to_byte());
            encode_reg(*dst, output);
            encode_type_ref(type_ref, output);
        }

        Instruction::TypeInspect { dst, type_ref, query } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::TypeInspect.to_byte());
            encode_reg(*dst, output);
            output.push(*query as u8);
            encode_type_ref(type_ref, output);
        }

        Instruction::LocalStorage { local, type_ref } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::LocalStorage.to_byte());
            encode_reg(*local, output);
            encode_type_ref(type_ref, output);
        }
        Instruction::StaticSlotRef { dst, slot, type_ref, mutable, thread_local } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::StaticSlotRef.to_byte());
            encode_reg(*dst, output);
            crate::encoding::encode_u16(*slot, output);
            encode_type_ref(type_ref, output);
            output.push(u8::from(*mutable) | (u8::from(*thread_local) << 1));
        }
        Instruction::ProgramStaticGet { dst, slot } | Instruction::ProgramStaticSet { value: dst, slot } => {
            output.push(Opcode::Extended.to_byte());
            let operation = if matches!(instr, Instruction::ProgramStaticGet { .. }) {
                ExtendedSubOpcode::ProgramStaticGet
            } else {
                ExtendedSubOpcode::ProgramStaticSet
            };
            output.push(operation.to_byte());
            encode_reg(*dst, output);
            crate::encoding::encode_u16(*slot, output);
        }

        Instruction::TypeLayout { dst, type_ref, property } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::TypeLayout.to_byte());
            encode_reg(*dst, output);
            output.push(*property as u8);
            encode_type_ref(type_ref, output);
        }

        Instruction::LoadSmallI { dst, value } => {
            output.push(Opcode::LoadSmallI.to_byte());
            encode_reg(*dst, output);
            output.push(*value as u8);
        }

        // ====================================================================
        // Type Conversions
        // ====================================================================
        Instruction::CvtIF { dst, src } => {
            output.push(Opcode::CvtIF.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::CvtFI { mode, dst, src } => {
            output.push(Opcode::CvtFI.to_byte());
            output.push(mode.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::CvtIC { dst, src } => {
            output.push(Opcode::CvtIC.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::CvtCI { dst, src } => {
            output.push(Opcode::CvtCI.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::CvtBI { dst, src } => {
            output.push(Opcode::CvtBI.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::CvtToI { dst, src } => {
            output.push(Opcode::CvtToI.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::CvtToF { dst, src } => {
            output.push(Opcode::CvtToF.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        // ====================================================================
        // Arithmetic
        // ====================================================================
        Instruction::BinaryI { op, dst, a, b } => {
            output.push(binary_int_op_to_opcode(*op).to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
        }

        Instruction::BinaryF { op, dst, a, b } => {
            output.push(binary_float_op_to_opcode(*op).to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
        }

        Instruction::BinaryG {
            op,
            dst,
            a,
            b,
            protocol_id,
        } => {
            output.push(binary_generic_op_to_opcode(*op).to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
            encode_varint(*protocol_id as u64, output);
        }

        Instruction::UnaryI { op, dst, src } => {
            output.push(unary_int_op_to_opcode(*op).to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::UnaryF { op, dst, src } => {
            // Unary float ops share opcode with a sub-opcode byte
            output.push(Opcode::NegF.to_byte()); // Base opcode for unary float
            output.push(*op as u8);
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::Not { dst, src } => {
            output.push(Opcode::Not.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::Bitwise { op, dst, a, b } => {
            output.push(bitwise_op_to_opcode(*op).to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
        }

        // ====================================================================
        // Comparison
        // ====================================================================
        Instruction::CmpI { op, dst, a, b } => {
            output.push(cmp_int_op_to_opcode(*op).to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
        }

        Instruction::CmpF { op, dst, a, b } => {
            output.push(cmp_float_op_to_opcode(*op).to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
        }

        Instruction::CmpG {
            eq,
            dst,
            a,
            b,
            protocol_id,
        } => {
            output.push(if *eq {
                Opcode::EqG.to_byte()
            } else {
                Opcode::CmpG.to_byte()
            });
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
            encode_varint(*protocol_id as u64, output);
        }

        Instruction::CmpU { sub_op, dst, a, b } => {
            output.push(Opcode::CmpExtended.to_byte());
            output.push(sub_op.to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
        }

        // ====================================================================
        // Control Flow
        // ====================================================================
        Instruction::Jmp { offset } => {
            output.push(Opcode::Jmp.to_byte());
            displacement(*offset, output);
        }

        Instruction::JmpIf { cond, offset } => {
            output.push(Opcode::JmpIf.to_byte());
            encode_reg(*cond, output);
            displacement(*offset, output);
        }

        Instruction::JmpNot { cond, offset } => {
            output.push(Opcode::JmpNot.to_byte());
            encode_reg(*cond, output);
            displacement(*offset, output);
        }

        Instruction::JmpCmp { op, a, b, offset } => {
            output.push(jmp_cmp_op_to_opcode(*op).to_byte());
            encode_reg(*a, output);
            encode_reg(*b, output);
            displacement(*offset, output);
        }

        Instruction::Ret { value } => {
            output.push(Opcode::Ret.to_byte());
            encode_reg(*value, output);
        }

        Instruction::RetV => {
            output.push(Opcode::RetV.to_byte());
        }

        Instruction::Call { dst, func_id, args } => {
            output.push(Opcode::Call.to_byte());
            encode_reg(*dst, output);
            encode_varint(*func_id as u64, output);
            encode_reg_range(*args, output);
        }

        Instruction::TailCall { func_id, args } => {
            output.push(Opcode::TailCall.to_byte());
            encode_varint(*func_id as u64, output);
            encode_reg_range(*args, output);
        }

        Instruction::CallM {
            dst,
            receiver,
            method_id,
            args,
        } => {
            output.push(Opcode::CallM.to_byte());
            encode_reg(*dst, output);
            encode_reg(*receiver, output);
            encode_varint(*method_id as u64, output);
            encode_reg_range(*args, output);
        }

        // ====================================================================
        // Memory
        // ====================================================================
        Instruction::New {
            dst,
            type_id,
            field_count,
        } => {
            output.push(Opcode::New.to_byte());
            encode_reg(*dst, output);
            encode_varint(*type_id as u64, output);
            encode_varint(*field_count as u64, output);
        }

        Instruction::NewG {
            dst,
            type_id,
            type_args,
        } => {
            output.push(Opcode::NewG.to_byte());
            encode_reg(*dst, output);
            encode_varint(*type_id as u64, output);
            encode_reg_vec(type_args, output);
        }

        Instruction::GetF {
            dst,
            obj,
            field_idx,
        } => {
            output.push(Opcode::GetF.to_byte());
            encode_reg(*dst, output);
            encode_reg(*obj, output);
            encode_varint(*field_idx as u64, output);
        }

        Instruction::SetF {
            obj,
            field_idx,
            value,
        } => {
            output.push(Opcode::SetF.to_byte());
            encode_reg(*obj, output);
            encode_varint(*field_idx as u64, output);
            encode_reg(*value, output);
        }

        Instruction::GetE { dst, arr, idx } => {
            output.push(Opcode::GetE.to_byte());
            encode_reg(*dst, output);
            encode_reg(*arr, output);
            encode_reg(*idx, output);
        }

        Instruction::SetE { arr, idx, value } => {
            output.push(Opcode::SetE.to_byte());
            encode_reg(*arr, output);
            encode_reg(*idx, output);
            encode_reg(*value, output);
        }

        Instruction::Len {
            dst,
            arr,
            type_hint,
        } => {
            output.push(Opcode::Len.to_byte());
            encode_reg(*dst, output);
            encode_reg(*arr, output);
            output.push(*type_hint);
        }

        // ====================================================================
        // CBGR
        // ====================================================================
        Instruction::Ref { dst, src } => {
            output.push(Opcode::Ref.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::RefMut { dst, src } => {
            output.push(Opcode::RefMut.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        // Typed reference splits (Pillar 1) — same operand shape as RefMut.
        Instruction::RefLocal { dst, src } => {
            output.push(Opcode::RefLocal.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::RefObj { dst, src } => {
            output.push(Opcode::RefObj.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::Deref { dst, ref_reg } => {
            output.push(Opcode::Deref.to_byte());
            encode_reg(*dst, output);
            encode_reg(*ref_reg, output);
        }

        Instruction::DerefMut { ref_reg, value } => {
            output.push(Opcode::DerefMut.to_byte());
            encode_reg(*ref_reg, output);
            encode_reg(*value, output);
        }

        Instruction::ChkRef { ref_reg } => {
            output.push(Opcode::ChkRef.to_byte());
            encode_reg(*ref_reg, output);
        }

        Instruction::DropRef { src } => {
            output.push(Opcode::DropRef.to_byte());
            encode_reg(*src, output);
        }

        Instruction::RefChecked { dst, src, mutable } => {
            let opcode = if *mutable { Opcode::RefCheckedMut } else { Opcode::RefChecked };
            output.push(opcode.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::RefUnsafe { dst, src, mutable } => {
            let opcode = if *mutable { Opcode::RefUnsafeMut } else { Opcode::RefUnsafe };
            output.push(opcode.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        // ====================================================================
        // Generic
        // ====================================================================
        Instruction::CallG {
            dst,
            func_id,
            type_args,
            args,
        } => {
            output.push(Opcode::CallG.to_byte());
            encode_reg(*dst, output);
            encode_varint(*func_id as u64, output);
            // Type args are static TypeRefs (see `Instruction::CallG` doc).
            encode_varint(type_args.len() as u64, output);
            for ty in type_args {
                encode_type_ref(ty, output);
            }
            encode_reg_range(*args, output);
        }

        Instruction::CallV {
            dst,
            receiver,
            vtable_slot,
            args,
        } => {
            output.push(Opcode::CallV.to_byte());
            encode_reg(*dst, output);
            encode_reg(*receiver, output);
            encode_varint(*vtable_slot as u64, output);
            encode_reg_range(*args, output);
        }

        // ====================================================================
        // Pattern Matching
        // ====================================================================
        Instruction::IsVar { dst, value, tag } => {
            output.push(Opcode::IsVar.to_byte());
            encode_reg(*dst, output);
            encode_reg(*value, output);
            encode_varint(*tag as u64, output);
        }

        Instruction::IsType {
            dst,
            value,
            type_id,
        } => {
            output.push(Opcode::IsType.to_byte());
            encode_reg(*dst, output);
            encode_reg(*value, output);
            encode_varint(*type_id as u64, output);
        }

        Instruction::AsVar { dst, value, tag } => {
            output.push(Opcode::AsVar.to_byte());
            encode_reg(*dst, output);
            encode_reg(*value, output);
            encode_varint(*tag as u64, output);
        }

        Instruction::Unpack {
            dst_start,
            tuple,
            count,
        } => {
            output.push(Opcode::Unpack.to_byte());
            encode_reg(*dst_start, output);
            encode_reg(*tuple, output);
            output.push(*count);
        }

        Instruction::Pack {
            dst,
            src_start,
            count,
        } => {
            output.push(Opcode::Pack.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src_start, output);
            output.push(*count);
        }

        Instruction::Switch {
            value,
            default_offset,
            cases,
        } => {
            output.push(Opcode::Switch.to_byte());
            encode_reg(*value, output);
            displacement(*default_offset, output);
            encode_varint(cases.len() as u64, output);
            for (case_val, offset) in cases {
                encode_varint(*case_val as u64, output);
                displacement(*offset, output);
            }
        }

        // ====================================================================
        // Generator Operations: encoding for GenCreate/GenNext/GenHasNext/Yield opcodes.
        // These implement the iterator protocol for fn* generator functions.
        // ====================================================================
        Instruction::GenCreate { dst, func_id, args } => {
            output.push(Opcode::GenCreate.to_byte());
            encode_reg(*dst, output);
            encode_varint(*func_id as u64, output);
            encode_reg_range(*args, output);
        }

        Instruction::GenNext { dst, generator } => {
            output.push(Opcode::GenNext.to_byte());
            encode_reg(*dst, output);
            encode_reg(*generator, output);
        }

        Instruction::GenHasNext { dst, generator } => {
            output.push(Opcode::GenHasNext.to_byte());
            encode_reg(*dst, output);
            encode_reg(*generator, output);
        }

        // ====================================================================
        // Async
        // ====================================================================
        Instruction::Spawn { dst, func_id, lexical_types, args } => {
            if lexical_types.is_empty() {
                output.push(Opcode::Spawn.to_byte());
            } else {
                output.push(Opcode::Extended.to_byte());
                output.push(ExtendedSubOpcode::SpawnWitnessed.to_byte());
            }
            encode_reg(*dst, output);
            encode_varint(*func_id as u64, output);
            if !lexical_types.is_empty() {
                encode_varint(lexical_types.len() as u64, output);
                for ty in lexical_types { encode_type_ref(ty, output); }
            }
            encode_reg_range(*args, output);
        }

        Instruction::Await { dst, task } => {
            output.push(Opcode::Await.to_byte());
            encode_reg(*dst, output);
            encode_reg(*task, output);
        }

        Instruction::Yield { value } => {
            output.push(Opcode::Yield.to_byte());
            encode_reg(*value, output);
        }

        Instruction::AsyncYield => {
            output.push(Opcode::AsyncYield.to_byte());
        }

        Instruction::Select {
            dst,
            futures,
            handlers,
        } => {
            output.push(Opcode::Select.to_byte());
            encode_reg(*dst, output);
            encode_reg_vec(futures, output);
            encode_varint(handlers.len() as u64, output);
            for h in handlers {
                encode_signed_varint(*h as i64, output);
            }
        }

        // ====================================================================
        // Autodiff
        // ====================================================================
        Instruction::GradBegin {
            scope_id,
            mode,
            wrt,
        } => {
            output.push(Opcode::GradBegin.to_byte());
            encode_varint(*scope_id as u64, output);
            output.push(*mode as u8);
            encode_reg_vec(wrt, output);
        }

        Instruction::GradEnd {
            scope_id,
            output: out_reg,
            grad_out,
            grad_regs,
        } => {
            output.push(Opcode::GradEnd.to_byte());
            encode_varint(*scope_id as u64, output);
            encode_reg(*out_reg, output);
            encode_reg(*grad_out, output);
            encode_reg_vec(grad_regs, output);
        }

        Instruction::GradCheckpoint { id, tensors } => {
            output.push(Opcode::GradCheckpoint.to_byte());
            encode_varint(*id as u64, output);
            encode_reg_vec(tensors, output);
        }

        Instruction::GradAccumulate { dst, src } => {
            output.push(Opcode::GradAccumulate.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::GradStop { dst, src } => {
            output.push(Opcode::GradStop.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        // ====================================================================
        // Context
        // ====================================================================
        Instruction::CtxGet { dst, ctx_type } => {
            output.push(Opcode::CtxGet.to_byte());
            encode_reg(*dst, output);
            encode_varint(*ctx_type as u64, output);
        }

        Instruction::CtxProvide {
            ctx_type,
            value,
            body_offset,
        } => {
            output.push(Opcode::CtxProvide.to_byte());
            encode_varint(*ctx_type as u64, output);
            encode_reg(*value, output);
            displacement(*body_offset, output);
        }

        // ====================================================================
        // Debug/Verify
        // ====================================================================
        Instruction::Spec { reg, expected_type } => {
            output.push(Opcode::Spec.to_byte());
            encode_reg(*reg, output);
            encode_varint(*expected_type as u64, output);
        }

        Instruction::Guard {
            reg,
            expected_type,
            deopt_offset,
        } => {
            output.push(Opcode::Guard.to_byte());
            encode_reg(*reg, output);
            encode_varint(*expected_type as u64, output);
            displacement(*deopt_offset, output);
        }

        Instruction::Assert { cond, message_id } => {
            output.push(Opcode::Assert.to_byte());
            encode_reg(*cond, output);
            encode_varint(*message_id as u64, output);
        }

        Instruction::PanicAt { message, file, line, column } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::PanicAt.to_byte());
            for register in [message, file, line, column] { encode_reg(*register, output); }
        }
        Instruction::TakePanic { message, file, line, column } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::TakePanic.to_byte());
            for register in [message, file, line, column] { encode_reg(*register, output); }
        }
        Instruction::Trap | Instruction::DebugTrap => {
            output.push(Opcode::Extended.to_byte());
            output.push(if matches!(instr, Instruction::Trap) {
                ExtendedSubOpcode::Trap
            } else {
                ExtendedSubOpcode::DebugTrap
            }.to_byte());
        }
        Instruction::Assume { cond } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::Assume.to_byte());
            encode_reg(*cond, output);
        }
        Instruction::Prefetch { addr, is_read, locality } => {
            output.push(Opcode::Extended.to_byte());
            output.push(if *is_read {
                ExtendedSubOpcode::PrefetchRead
            } else {
                ExtendedSubOpcode::PrefetchWrite
            }.to_byte());
            encode_reg(*addr, output);
            encode_reg(*locality, output);
        }
        Instruction::PanicValue { message } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::PanicValue.to_byte());
            encode_reg(*message, output);
        }

        Instruction::Panic { message_id } => {
            output.push(Opcode::Panic.to_byte());
            encode_varint(*message_id as u64, output);
        }

        Instruction::Unreachable => {
            output.push(Opcode::Unreachable.to_byte());
        }

        // ====================================================================
        // Tensor Operations
        // ====================================================================
        // Phase 4: TensorNew/Binop/Unop/Matmul/Reduce — encoder arms
        // deleted along with their Instruction variants.  All these
        // ops now flow through `Instruction::TensorExtended { sub_op,
        // operands }` which has its own canonical encoder below.
        Instruction::TensorFlashAttention {
            dst,
            q,
            k,
            v,
            mask,
            scale,
            causal,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorExtSubOpcode::FlashAttention.to_byte());
            encode_reg(*dst, output);
            encode_reg(*q, output);
            encode_reg(*k, output);
            encode_reg(*v, output);
            encode_optional_reg(*mask, output);
            encode_reg(*scale, output);
            output.push(if *causal { 1 } else { 0 });
        }

        Instruction::TensorContiguousView { dst, src } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorExtSubOpcode::ContiguousView.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::RandomU64 { dst } => {
            encode_escaped_tensor_header(
                TensorExtSubOpcode::RandomU64,
                crate::encoding::reg_size(*dst),
                output,
            );
            encode_reg(*dst, output);
        }

        Instruction::RandomFloat { dst, low, high } => {
            encode_escaped_tensor_header(
                TensorExtSubOpcode::RandomFloat,
                crate::encoding::reg_size(*dst)
                    + crate::encoding::reg_size(*low)
                    + crate::encoding::reg_size(*high),
                output,
            );
            encode_reg(*dst, output);
            encode_reg(*low, output);
            encode_reg(*high, output);
        }

        Instruction::GlobalAllocator { dst } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorExtSubOpcode::GlobalAllocator.to_byte());
            encode_reg(*dst, output);
        }

        Instruction::MemNewId { dst } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorExtSubOpcode::MemNewId.to_byte());
            encode_reg(*dst, output);
        }

        Instruction::MemAllocTensor { dst, shape, dtype } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorExtSubOpcode::MemAllocTensor.to_byte());
            encode_reg(*dst, output);
            encode_reg(*shape, output);
            output.push(*dtype);
        }

        // #12 / P3.2 — Permission router wire-level bridge.
        // Encoded as TensorExtended.PermissionCheckWire so the
        // existing TensorExt sub-opcode dispatcher routes the
        // decode; the actual call lands in the dispatch handler
        // (interpreter/dispatch_table/handlers/tensor_extended.rs).
        Instruction::PermissionCheckWire {
            dst,
            scope_tag,
            target_id,
        } => {
            encode_escaped_tensor_header(
                TensorExtSubOpcode::PermissionCheckWire,
                crate::encoding::reg_size(*dst)
                    + crate::encoding::reg_size(*scope_tag)
                    + crate::encoding::reg_size(*target_id),
                output,
            );
            encode_reg(*dst, output);
            encode_reg(*scope_tag, output);
            encode_reg(*target_id, output);
        }

        // #12 / P3.2 — Atomic permission assert.
        // scope_tag is encoded as a single immediate byte (0..6
        // mirroring PermissionScope::to_wire_tag) since codegen
        // knows it statically from the intrinsic category;
        // target_id remains a register read at dispatch time.
        Instruction::PermissionAssert {
            scope_tag,
            target_id,
        } => {
            encode_escaped_tensor_header(
                TensorExtSubOpcode::PermissionAssert,
                1
                    + crate::encoding::reg_size(*target_id),
                output,
            );
            output.push(*scope_tag);
            encode_reg(*target_id, output);
        }

        // #101 — read a single PermissionRouterStats field.
        Instruction::PermissionStatsRead { dst, selector } => {
            encode_escaped_tensor_header(
                TensorExtSubOpcode::PermissionStatsRead,
                crate::encoding::reg_size(*dst)
                    + crate::encoding::reg_size(*selector),
                output,
            );
            encode_reg(*dst, output);
            encode_reg(*selector, output);
        }

        // #101 — clear all PermissionRouter stats.
        Instruction::PermissionStatsClear { dst } => {
            encode_escaped_tensor_header(
                TensorExtSubOpcode::PermissionStatsClear,
                crate::encoding::reg_size(*dst),
                output,
            );
            encode_reg(*dst, output);
        }

        // ====================================================================
        // GPU - Fast Path (single-byte opcodes for common operations)
        // ====================================================================
        //
        // VESTIGIAL (T0177 / GPU-OPERAND-SHAPE-1): only the three real
        // single-byte opcodes below — GpuSync (0xF9), GpuMemcpy (0xFA),
        // GpuAlloc (0xFB) — round-trip (they have matching decode arms +
        // interpreter handlers). Every OTHER structured `Gpu*` encode arm here
        // targets the 0xF8 GpuExtended sub-op space but is NEVER exercised: no
        // codegen constructs these variants, and `decode_instruction` decodes
        // 0xF8 only as the `GpuExtended` carrier (`[dst][args...]`, length-
        // prefixed) — never back into a structured variant. These arms are kept
        // solely so the match stays total over `Instruction`; their byte layout
        // (immediates, no length prefix) is NOT a live wire format. The live GPU
        // path is emit_intrinsic_gpu_extended → GpuExtended carrier →
        // handle_gpu_extended / lower_gpu_extended. See the `// GPU` block in
        // instruction.rs for the full authority note.
        Instruction::GpuLaunch {
            kernel_id,
            grid,
            block,
            shared_mem,
            stream,
            args,
        } => {
            // Use GpuExtended + Launch sub-opcode
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::Launch.to_byte());
            encode_varint(*kernel_id as u64, output);
            for r in grid {
                encode_reg(*r, output);
            }
            for r in block {
                encode_reg(*r, output);
            }
            encode_reg(*shared_mem, output);
            encode_reg(*stream, output);
            encode_reg_vec(args, output);
        }

        Instruction::GpuSync { stream } => {
            output.push(Opcode::GpuSync.to_byte());
            encode_reg(*stream, output);
        }

        Instruction::GpuMemcpy {
            dst,
            src,
            direction,
        } => {
            output.push(Opcode::GpuMemcpy.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            output.push(*direction);
        }

        Instruction::GpuAlloc { dst, size, device } => {
            output.push(Opcode::GpuAlloc.to_byte());
            encode_reg(*dst, output);
            encode_reg(*size, output);
            encode_reg(*device, output);
        }

        // ====================================================================
        // GPU Extended - Streams
        // ====================================================================
        Instruction::GpuStreamCreate { dst } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::StreamCreate.to_byte());
            encode_reg(*dst, output);
        }

        Instruction::GpuStreamCreateWithPriority { dst, priority } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::StreamCreateWithPriority.to_byte());
            encode_reg(*dst, output);
            encode_reg(*priority, output);
        }

        Instruction::GpuStreamCreateNonBlocking { dst } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::StreamCreateNonBlocking.to_byte());
            encode_reg(*dst, output);
        }

        Instruction::GpuStreamDestroy { stream } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::StreamDestroy.to_byte());
            encode_reg(*stream, output);
        }

        Instruction::GpuStreamQuery { dst, stream } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::StreamQuery.to_byte());
            encode_reg(*dst, output);
            encode_reg(*stream, output);
        }

        Instruction::GpuStreamWaitEvent { stream, event } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::StreamWaitEvent.to_byte());
            encode_reg(*stream, output);
            encode_reg(*event, output);
        }

        Instruction::GpuStreamGetPriority { dst, stream } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::StreamGetPriority.to_byte());
            encode_reg(*dst, output);
            encode_reg(*stream, output);
        }

        Instruction::GpuStreamAddCallback {
            stream,
            callback_id,
            user_data,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::StreamAddCallback.to_byte());
            encode_reg(*stream, output);
            encode_varint(*callback_id as u64, output);
            encode_reg(*user_data, output);
        }

        // ====================================================================
        // GPU Extended - Events
        // ====================================================================
        Instruction::GpuEventCreate { dst } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::EventCreate.to_byte());
            encode_reg(*dst, output);
        }

        Instruction::GpuEventCreateWithFlags { dst, flags } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::EventCreateWithFlags.to_byte());
            encode_reg(*dst, output);
            output.push(*flags);
        }

        Instruction::GpuEventDestroy { event } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::EventDestroy.to_byte());
            encode_reg(*event, output);
        }

        Instruction::GpuEventRecord { event, stream } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::EventRecord.to_byte());
            encode_reg(*event, output);
            encode_reg(*stream, output);
        }

        Instruction::GpuEventRecordWithFlags {
            event,
            stream,
            flags,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::EventRecordWithFlags.to_byte());
            encode_reg(*event, output);
            encode_reg(*stream, output);
            output.push(*flags);
        }

        Instruction::GpuEventSynchronize { event } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::EventSynchronize.to_byte());
            encode_reg(*event, output);
        }

        Instruction::GpuEventQuery { dst, event } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::EventQuery.to_byte());
            encode_reg(*dst, output);
            encode_reg(*event, output);
        }

        Instruction::GpuEventElapsed {
            dst,
            start_event,
            end_event,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::EventElapsed.to_byte());
            encode_reg(*dst, output);
            encode_reg(*start_event, output);
            encode_reg(*end_event, output);
        }

        // ====================================================================
        // GPU Extended - Device Management
        // ====================================================================
        Instruction::GpuGetDevice { dst } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::GetDevice.to_byte());
            encode_reg(*dst, output);
        }

        Instruction::GpuSetDevice { device } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::SetDevice.to_byte());
            encode_reg(*device, output);
        }

        Instruction::GpuGetDeviceCount { dst } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::GetDeviceCount.to_byte());
            encode_reg(*dst, output);
        }

        Instruction::GpuGetDeviceProperty {
            dst,
            device,
            property_id,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::GetDeviceProperty.to_byte());
            encode_reg(*dst, output);
            encode_reg(*device, output);
            output.push(*property_id);
        }

        Instruction::GpuGetMemoryInfo {
            free,
            total,
            device,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::GetMemoryInfo.to_byte());
            encode_reg(*free, output);
            encode_reg(*total, output);
            encode_reg(*device, output);
        }

        Instruction::GpuCanAccessPeer {
            dst,
            device,
            peer_device,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::CanAccessPeer.to_byte());
            encode_reg(*dst, output);
            encode_reg(*device, output);
            encode_reg(*peer_device, output);
        }

        Instruction::GpuEnablePeerAccess {
            device,
            peer_device,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::EnablePeerAccess.to_byte());
            encode_reg(*device, output);
            encode_reg(*peer_device, output);
        }

        Instruction::GpuDisablePeerAccess {
            device,
            peer_device,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::DisablePeerAccess.to_byte());
            encode_reg(*device, output);
            encode_reg(*peer_device, output);
        }

        Instruction::GpuDeviceReset { device } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::DeviceReset.to_byte());
            encode_reg(*device, output);
        }

        Instruction::GpuSetDeviceFlags { flags } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::SetDeviceFlags.to_byte());
            output.push(*flags);
        }

        // ====================================================================
        // GPU Extended - Memory Operations
        // ====================================================================
        Instruction::GpuMemcpyAsync {
            dst,
            src,
            size,
            direction,
            stream,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::MemcpyAsync.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg(*size, output);
            output.push(*direction);
            encode_reg(*stream, output);
        }

        Instruction::GpuFree { ptr } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::Free.to_byte());
            encode_reg(*ptr, output);
        }

        Instruction::GpuPinMemory { ptr, size } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::PinMemory.to_byte());
            encode_reg(*ptr, output);
            encode_reg(*size, output);
        }

        Instruction::GpuUnpinMemory { ptr } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::UnpinMemory.to_byte());
            encode_reg(*ptr, output);
        }

        Instruction::GpuPrefetch {
            ptr,
            size,
            device,
            stream,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::Prefetch.to_byte());
            encode_reg(*ptr, output);
            encode_reg(*size, output);
            encode_reg(*device, output);
            encode_reg(*stream, output);
        }

        Instruction::GpuMemset { ptr, value, size } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::Memset.to_byte());
            encode_reg(*ptr, output);
            output.push(*value);
            encode_reg(*size, output);
        }

        Instruction::GpuMemsetAsync {
            ptr,
            value,
            size,
            stream,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::MemsetAsync.to_byte());
            encode_reg(*ptr, output);
            output.push(*value);
            encode_reg(*size, output);
            encode_reg(*stream, output);
        }

        Instruction::GpuMemcpy2D {
            dst,
            dst_pitch,
            src,
            src_pitch,
            width,
            height,
            direction,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::Memcpy2D.to_byte());
            encode_reg(*dst, output);
            encode_reg(*dst_pitch, output);
            encode_reg(*src, output);
            encode_reg(*src_pitch, output);
            encode_reg(*width, output);
            encode_reg(*height, output);
            output.push(*direction);
        }

        Instruction::GpuMemcpy2DAsync {
            dst,
            dst_pitch,
            src,
            src_pitch,
            width,
            height,
            direction,
            stream,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::Memcpy2DAsync.to_byte());
            encode_reg(*dst, output);
            encode_reg(*dst_pitch, output);
            encode_reg(*src, output);
            encode_reg(*src_pitch, output);
            encode_reg(*width, output);
            encode_reg(*height, output);
            output.push(*direction);
            encode_reg(*stream, output);
        }

        Instruction::GpuMemcpyH2D { dst, src, size } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::MemcpyH2D.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg(*size, output);
        }

        Instruction::GpuMemcpyD2H { dst, src, size } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::MemcpyD2H.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg(*size, output);
        }

        Instruction::GpuMemcpyD2D { dst, src, size } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::MemcpyD2D.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg(*size, output);
        }

        Instruction::GpuMemcpyAsyncH2D {
            dst,
            src,
            size,
            stream,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::MemcpyAsyncH2D.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg(*size, output);
            encode_reg(*stream, output);
        }

        Instruction::GpuMemcpyAsyncD2H {
            dst,
            src,
            size,
            stream,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::MemcpyAsyncD2H.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg(*size, output);
            encode_reg(*stream, output);
        }

        // ====================================================================
        // GPU Extended - Unified Memory
        // ====================================================================
        Instruction::GpuMallocManaged {
            dst,
            size,
            attach_flags,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::MallocManaged.to_byte());
            encode_reg(*dst, output);
            encode_reg(*size, output);
            output.push(*attach_flags);
        }

        Instruction::GpuMemAdvise {
            ptr,
            size,
            advice,
            device,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::MemAdvise.to_byte());
            encode_reg(*ptr, output);
            encode_reg(*size, output);
            output.push(*advice);
            encode_reg(*device, output);
        }

        Instruction::GpuPrefetchAsync {
            ptr,
            size,
            device,
            stream,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::PrefetchAsync.to_byte());
            encode_reg(*ptr, output);
            encode_reg(*size, output);
            encode_reg(*device, output);
            encode_reg(*stream, output);
        }

        Instruction::GpuMemGetAttribute {
            dst,
            ptr,
            attribute,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::MemGetAttribute.to_byte());
            encode_reg(*dst, output);
            encode_reg(*ptr, output);
            output.push(*attribute);
        }

        // ====================================================================
        // GPU Extended - CUDA Graphs / Metal ICB
        // ====================================================================
        Instruction::GpuGraphCreate { dst } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::GraphCreate.to_byte());
            encode_reg(*dst, output);
        }

        Instruction::GpuGraphBeginCapture { stream, mode } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::GraphBeginCapture.to_byte());
            encode_reg(*stream, output);
            output.push(*mode);
        }

        Instruction::GpuGraphEndCapture { dst, stream } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::GraphEndCapture.to_byte());
            encode_reg(*dst, output);
            encode_reg(*stream, output);
        }

        Instruction::GpuGraphInstantiate { dst, graph } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::GraphInstantiate.to_byte());
            encode_reg(*dst, output);
            encode_reg(*graph, output);
        }

        Instruction::GpuGraphLaunch { graph_exec, stream } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::GraphLaunch.to_byte());
            encode_reg(*graph_exec, output);
            encode_reg(*stream, output);
        }

        Instruction::GpuGraphDestroy { graph } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::GraphDestroy.to_byte());
            encode_reg(*graph, output);
        }

        Instruction::GpuGraphExecDestroy { graph_exec } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::GraphExecDestroy.to_byte());
            encode_reg(*graph_exec, output);
        }

        Instruction::GpuGraphExecUpdate { graph_exec, graph } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::GraphExecUpdate.to_byte());
            encode_reg(*graph_exec, output);
            encode_reg(*graph, output);
        }

        // ====================================================================
        // GPU Extended - Profiling
        // ====================================================================
        Instruction::GpuProfileRangeStart { name_id } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::ProfileRangeStart.to_byte());
            encode_varint(*name_id as u64, output);
        }

        Instruction::GpuProfileRangeEnd => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::ProfileRangeEnd.to_byte());
        }

        Instruction::GpuProfileMarkerPush { name_id } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::ProfileMarkerPush.to_byte());
            encode_varint(*name_id as u64, output);
        }

        Instruction::GpuProfileMarkerPop => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::ProfileMarkerPop.to_byte());
        }

        // ====================================================================
        // GPU Extended - Device Enumeration
        // ====================================================================
        Instruction::GpuEnumerateDevices { dst, backend } => {
            output.push(Opcode::GpuExtended.to_byte());
            let sub_op = match backend {
                0 => GpuSubOpcode::EnumerateCuda,
                1 => GpuSubOpcode::EnumerateMetal,
                2 => GpuSubOpcode::EnumerateRocm,
                3 => GpuSubOpcode::EnumerateVulkan,
                _ => GpuSubOpcode::EnumerateCuda, // Default to CUDA
            };
            output.push(sub_op.to_byte());
            encode_reg(*dst, output);
        }

        // ====================================================================
        // GPU Extended - Advanced Kernel Execution
        // ====================================================================
        Instruction::GpuLaunchCooperative {
            kernel_id,
            grid,
            block,
            shared_mem,
            stream,
            args,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::LaunchCooperative.to_byte());
            encode_varint(*kernel_id as u64, output);
            for r in grid {
                encode_reg(*r, output);
            }
            for r in block {
                encode_reg(*r, output);
            }
            encode_reg(*shared_mem, output);
            encode_reg(*stream, output);
            encode_reg_vec(args, output);
        }

        Instruction::GpuLaunchMultiDevice {
            kernel_id,
            devices,
            grid,
            block,
            shared_mem,
            args,
        } => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::LaunchMultiDevice.to_byte());
            encode_varint(*kernel_id as u64, output);
            encode_reg(*devices, output);
            for r in grid {
                encode_reg(*r, output);
            }
            for r in block {
                encode_reg(*r, output);
            }
            encode_reg(*shared_mem, output);
            encode_reg_vec(args, output);
        }

        Instruction::GpuDeviceSync => {
            output.push(Opcode::GpuExtended.to_byte());
            output.push(GpuSubOpcode::SyncDevice.to_byte());
        }

        // ====================================================================
        // Additional Tensor Operations
        // ====================================================================
        // Phase 4: TensorFull / TensorFromSlice — encoder arms deleted;
        // see header comment.  Emission flows through TensorExtended.
        Instruction::TensorArange {
            dst,
            start,
            end,
            step,
            dtype,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Arange.to_byte());
            encode_reg(*dst, output);
            encode_reg(*start, output);
            encode_reg(*end, output);
            encode_reg(*step, output);
            output.push(*dtype as u8);
        }

        Instruction::TensorLinspace {
            dst,
            start,
            end,
            num,
            dtype,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Linspace.to_byte());
            encode_reg(*dst, output);
            encode_reg(*start, output);
            encode_reg(*end, output);
            encode_reg(*num, output);
            output.push(*dtype as u8);
        }

        Instruction::TensorRand { dst, shape, dtype } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Rand.to_byte());
            encode_reg(*dst, output);
            encode_reg_vec(shape, output);
            output.push(*dtype as u8);
        }

        Instruction::TensorClone { dst, src } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Clone.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::TensorIdentity { dst, size, dtype } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Identity.to_byte());
            encode_reg(*dst, output);
            encode_reg(*size, output);
            output.push(*dtype as u8);
        }

        // Phase 4: TensorReshape / TensorTranspose / TensorSlice —
        // encoder arms deleted; emission via TensorExtended.
        Instruction::TensorIndex {
            dst,
            src,
            indices,
            axis,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Index.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg(*indices, output);
            output.push(*axis);
        }

        Instruction::TensorConcat { dst, tensors, axis } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Concat.to_byte());
            encode_reg(*dst, output);
            encode_reg_vec(tensors, output);
            output.push(*axis);
        }

        Instruction::TensorStack { dst, tensors, axis } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Stack.to_byte());
            encode_reg(*dst, output);
            encode_reg_vec(tensors, output);
            output.push(*axis);
        }

        Instruction::TensorBroadcast { dst, src, shape } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::BroadcastToShape.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg_vec(shape, output);
        }

        Instruction::TensorSqueeze { dst, src, axes } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Squeeze.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_varint(axes.len() as u64, output);
            output.extend_from_slice(axes);
        }

        Instruction::TensorCmp { op, dst, a, b } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Cmp.to_byte());
            output.push(*op as u8);
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
        }

        Instruction::TensorWhere { dst, cond, x, y } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Where.to_byte());
            encode_reg(*dst, output);
            encode_reg(*cond, output);
            encode_reg(*x, output);
            encode_reg(*y, output);
        }

        Instruction::TensorClamp { dst, src, min, max } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Clamp.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg(*min, output);
            encode_reg(*max, output);
        }

        Instruction::TensorCast { dst, src, dtype } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Cast.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            output.push(*dtype as u8);
        }

        Instruction::TensorMaskedFill {
            dst,
            src,
            mask,
            value,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::MaskedFill.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg(*mask, output);
            encode_reg(*value, output);
        }

        Instruction::TensorLerp { dst, a, b, t } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Lerp.to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
            encode_reg(*t, output);
        }

        Instruction::TensorDot {
            dst,
            a,
            b,
            axes_a,
            axes_b,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Dot.to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
            encode_varint(axes_a.len() as u64, output);
            output.extend_from_slice(axes_a);
            encode_varint(axes_b.len() as u64, output);
            output.extend_from_slice(axes_b);
        }

        Instruction::TensorConv {
            dst,
            input,
            kernel,
            bias,
            stride,
            padding,
            dilation,
            groups,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Conv.to_byte());
            encode_reg(*dst, output);
            encode_reg(*input, output);
            encode_reg(*kernel, output);
            encode_optional_reg(*bias, output);
            encode_varint(stride.len() as u64, output);
            output.extend_from_slice(stride);
            encode_varint(padding.len() as u64, output);
            output.extend_from_slice(padding);
            encode_varint(dilation.len() as u64, output);
            output.extend_from_slice(dilation);
            output.push(*groups);
        }

        Instruction::TensorBatchMatmul { dst, a, b } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::BatchMatmul.to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
        }

        Instruction::TensorEinsum {
            dst,
            inputs,
            equation_id,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Einsum.to_byte());
            encode_reg(*dst, output);
            encode_reg_vec(inputs, output);
            encode_varint(*equation_id as u64, output);
        }

        Instruction::TensorOuter { dst, a, b } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Outer.to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
        }

        Instruction::TensorTriSolve { dst, a, b, upper } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::TriSolve.to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
            output.push(if *upper { 1 } else { 0 });
        }

        Instruction::TensorCholesky { dst, src, upper } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Cholesky.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            output.push(if *upper { 1 } else { 0 });
        }

        Instruction::TensorArgmax {
            dst,
            src,
            axis,
            keepdim,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Argmax.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            output.push(*axis as u8);
            output.push(if *keepdim { 1 } else { 0 });
        }

        Instruction::TensorTopk {
            values,
            indices,
            src,
            k,
            axis,
            largest,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Topk.to_byte());
            encode_reg(*values, output);
            encode_reg(*indices, output);
            encode_reg(*src, output);
            encode_reg(*k, output);
            output.push(*axis as u8);
            output.push(if *largest { 1 } else { 0 });
        }

        Instruction::TensorCumulative { op, dst, src, axis } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Cumulative.to_byte());
            output.push(*op as u8);
            encode_reg(*dst, output);
            encode_reg(*src, output);
            output.push(*axis as u8);
        }

        Instruction::TensorSoftmax { dst, src, axis } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Softmax.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            output.push(*axis as u8);
        }

        Instruction::TensorLayerNorm {
            dst,
            input,
            gamma,
            beta,
            normalized_shape,
            eps,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::LayerNorm.to_byte());
            encode_reg(*dst, output);
            encode_reg(*input, output);
            encode_optional_reg(*gamma, output);
            encode_optional_reg(*beta, output);
            encode_varint(*normalized_shape as u64, output);
            output.extend_from_slice(&eps.to_le_bytes());
        }

        Instruction::TensorBatchNorm {
            dst,
            input,
            gamma,
            beta,
            running_mean,
            running_var,
            training,
            momentum,
            eps,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::BatchNorm.to_byte());
            encode_reg(*dst, output);
            encode_reg(*input, output);
            encode_optional_reg(*gamma, output);
            encode_optional_reg(*beta, output);
            encode_optional_reg(*running_mean, output);
            encode_optional_reg(*running_var, output);
            output.push(if *training { 1 } else { 0 });
            output.extend_from_slice(&momentum.to_le_bytes());
            output.extend_from_slice(&eps.to_le_bytes());
        }

        Instruction::TensorRmsNorm {
            dst,
            input,
            gamma,
            eps,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorExtSubOpcode::RmsNorm.to_byte());
            encode_reg(*dst, output);
            encode_reg(*input, output);
            encode_optional_reg(*gamma, output);
            output.extend_from_slice(&eps.to_le_bytes());
        }

        Instruction::TensorFft {
            dst,
            src,
            dim,
            inverse,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorExtSubOpcode::Fft.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            output.push(*dim as u8);
            output.push(if *inverse { 1 } else { 0 });
        }

        Instruction::TensorScatter {
            dst,
            src,
            index,
            values,
            axis,
            mode,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorExtSubOpcode::Scatter.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg(*index, output);
            encode_reg(*values, output);
            output.push(*axis as u8);
            output.push(*mode);
        }

        Instruction::TensorPool {
            op,
            dst,
            src,
            kernel_size,
            stride,
            padding,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Pool.to_byte());
            output.push(*op as u8);
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_varint(kernel_size.len() as u64, output);
            output.extend_from_slice(kernel_size);
            encode_varint(stride.len() as u64, output);
            output.extend_from_slice(stride);
            encode_varint(padding.len() as u64, output);
            output.extend_from_slice(padding);
        }

        // TensorExtended operations
        Instruction::TensorArgmin {
            dst,
            src,
            axis,
            keepdim,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Argmin.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            output.push(*axis as u8);
            output.push(if *keepdim { 1 } else { 0 });
        }

        Instruction::TensorSolve { dst, a, b } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Solve.to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
        }

        Instruction::TensorGather {
            dst,
            src,
            index,
            axis,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Gather.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_reg(*index, output);
            output.push(*axis as u8);
        }

        Instruction::TensorPermute { dst, src, axes } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Permute.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            encode_varint(axes.len() as u64, output);
            output.extend_from_slice(axes);
        }

        Instruction::TensorQR { q, r, src, mode } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::QR.to_byte());
            encode_reg(*q, output);
            encode_reg(*r, output);
            encode_reg(*src, output);
            output.push(*mode);
        }

        Instruction::TensorSVD {
            u,
            s,
            vh,
            src,
            full_matrices,
            compute_uv,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::SVD.to_byte());
            encode_reg(*u, output);
            encode_reg(*s, output);
            encode_reg(*vh, output);
            encode_reg(*src, output);
            output.push(if *full_matrices { 1 } else { 0 });
            output.push(if *compute_uv { 1 } else { 0 });
        }

        Instruction::TensorLU { p, l, u, src } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::LU.to_byte());
            encode_reg(*p, output);
            encode_reg(*l, output);
            encode_reg(*u, output);
            encode_reg(*src, output);
        }

        Instruction::TensorEig {
            eigenvalues,
            eigenvectors,
            src,
            compute_v,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Eig.to_byte());
            encode_reg(*eigenvalues, output);
            encode_reg(*eigenvectors, output);
            encode_reg(*src, output);
            output.push(if *compute_v { 1 } else { 0 });
        }

        Instruction::TensorEigSymmetric {
            eigenvalues,
            eigenvectors,
            src,
            upper,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::EigSymmetric.to_byte());
            encode_reg(*eigenvalues, output);
            encode_reg(*eigenvectors, output);
            encode_reg(*src, output);
            output.push(if *upper { 1 } else { 0 });
        }

        Instruction::TensorLstsq {
            x,
            residuals,
            rank,
            s,
            a,
            b,
            rcond,
        } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Lstsq.to_byte());
            encode_reg(*x, output);
            encode_reg(*residuals, output);
            encode_reg(*rank, output);
            encode_reg(*s, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
            encode_f64(*rcond, output);
        }

        Instruction::TensorDet { dst, src } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Det.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::TensorTrace { dst, src } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Trace.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::TensorNorm { dst, src, ord } => {
            output.push(Opcode::TensorExtended.to_byte());
            output.push(TensorSubOpcode::Norm.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
            output.push(*ord as u8);
        }

        // ====================================================================
        // Collections
        // ====================================================================
        Instruction::NewList { dst, capacity_hint } => {
            output.push(Opcode::NewList.to_byte());
            encode_reg(*dst, output);
            // Wire format: opcode + dst + varint(capacity_hint).
            // capacity_hint == 0 → runtime default (empty list).
            // Non-zero → pre-allocate (covers the former MakeList
            // case used by list-literal codegen).
            encode_varint(*capacity_hint as u64, output);
        }
        Instruction::ListPush { list, val } => {
            output.push(Opcode::ListPush.to_byte());
            encode_reg(*list, output);
            encode_reg(*val, output);
        }
        Instruction::ListPop { dst, list } => {
            output.push(Opcode::ListPop.to_byte());
            encode_reg(*dst, output);
            encode_reg(*list, output);
        }
        Instruction::NewMap { dst, capacity_hint } => {
            output.push(Opcode::NewMap.to_byte());
            encode_reg(*dst, output);
            encode_varint(*capacity_hint as u64, output);
        }
        Instruction::MapGet { dst, map, key } => {
            output.push(Opcode::MapGet.to_byte());
            encode_reg(*dst, output);
            encode_reg(*map, output);
            encode_reg(*key, output);
        }
        Instruction::MapSet { map, key, val } => {
            output.push(Opcode::MapSet.to_byte());
            encode_reg(*map, output);
            encode_reg(*key, output);
            encode_reg(*val, output);
        }
        Instruction::MapContains { dst, map, key } => {
            output.push(Opcode::MapContains.to_byte());
            encode_reg(*dst, output);
            encode_reg(*map, output);
            encode_reg(*key, output);
        }
        Instruction::IterNew { dst, iterable } => {
            output.push(Opcode::IterNew.to_byte());
            encode_reg(*dst, output);
            encode_reg(*iterable, output);
        }
        Instruction::IterNext {
            dst,
            has_next,
            iter,
        } => {
            output.push(Opcode::IterNext.to_byte());
            encode_reg(*dst, output);
            encode_reg(*has_next, output);
            encode_reg(*iter, output);
        }
        Instruction::Clone { dst, src } => {
            output.push(Opcode::Clone.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        // ====================================================================
        // Closures
        // ====================================================================
        Instruction::CallClosureTyped { dst, closure, args, type_ref } => {
            output.extend_from_slice(&[Opcode::Extended.to_byte(), ExtendedSubOpcode::CallClosureTyped.to_byte()]);
            encode_reg(*dst, output);
            encode_reg(*closure, output);
            encode_reg_range(*args, output);
            encode_type_ref(type_ref, output);
        }
        Instruction::CallClosure { dst, closure, args } => {
            output.push(Opcode::CallClosure.to_byte());
            encode_reg(*dst, output);
            encode_reg(*closure, output);
            encode_reg(args.start, output);
            output.push(args.count);
        }
        Instruction::NewClosure {
            dst,
            func_id,
            captures,
            owns_captures,
            capture_types,
            lexical_types,
        } => {
            let witnessed = *owns_captures || !lexical_types.is_empty();
            if witnessed {
                output.push(Opcode::Extended.to_byte());
                output.push(ExtendedSubOpcode::NewClosureWitnessed.to_byte());
            } else if capture_types.is_some() {
                output.push(Opcode::Extended.to_byte());
                output.push(ExtendedSubOpcode::NewClosureTyped.to_byte());
            } else {
                output.push(Opcode::NewClosure.to_byte());
            }
            encode_reg(*dst, output);
            encode_varint(*func_id as u64, output);
            encode_reg_vec(captures, output);
            if witnessed {
                output.push(u8::from(capture_types.is_some()) | (u8::from(*owns_captures) << 1));
            }
            if let Some(types) = capture_types {
                encode_varint(types.len() as u64, output);
                for ty in types {
                    output.push(ty.is_some() as u8);
                    if let Some(ty) = ty { encode_type_ref(ty, output); }
                }
            }
            if witnessed {
                encode_varint(lexical_types.len() as u64, output);
                for ty in lexical_types { encode_type_ref(ty, output); }
            }
        }

        // ====================================================================
        // Context
        // ====================================================================
        Instruction::CtxEnd => {
            output.push(Opcode::CtxEnd.to_byte());
        }

        Instruction::CtxCheckNegative {
            ctx_type,
            func_name,
        } => {
            // Negative context enforcement (`using [!Context]`): encode as a
            // dedicated ExtendedSubOpcode so neither interpreter nor AOT sees
            // a positive `CtxGet` (which panics on absent contexts and clobbers r0).
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::CtxCheckNegative.to_byte());
            encode_varint(*ctx_type as u64, output);
            encode_varint(*func_name as u64, output);
        }

        // ====================================================================
        // Debug
        // ====================================================================
        Instruction::DebugPrint { value } => {
            output.push(Opcode::DebugPrint.to_byte());
            encode_reg(*value, output);
        }

        // ====================================================================
        // Control Flow
        // ====================================================================
        Instruction::Nop => {
            output.push(Opcode::Nop.to_byte());
        }

        // ====================================================================
        // Set Operations
        // ====================================================================
        Instruction::NewSet { dst, capacity_hint } => {
            output.push(Opcode::NewSet.to_byte());
            encode_reg(*dst, output);
            encode_varint(*capacity_hint as u64, output);
        }

        Instruction::NewDeque { dst, capacity_hint } => {
            output.push(Opcode::NewDeque.to_byte());
            encode_reg(*dst, output);
            // capacity_hint=0 → handler uses DEFAULT_CAP (16).
            encode_varint(*capacity_hint as u64, output);
        }

        Instruction::SetInsert { set, elem } => {
            output.push(Opcode::SetInsert.to_byte());
            encode_reg(*set, output);
            encode_reg(*elem, output);
        }

        Instruction::SetContains { dst, set, elem } => {
            output.push(Opcode::SetContains.to_byte());
            encode_reg(*dst, output);
            encode_reg(*set, output);
            encode_reg(*elem, output);
        }

        Instruction::SetRemove { set, elem } => {
            output.push(Opcode::SetRemove.to_byte());
            encode_reg(*set, output);
            encode_reg(*elem, output);
        }

        // ====================================================================
        // String Operations
        // ====================================================================
        Instruction::ToString { dst, src } => {
            output.push(Opcode::ToString.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::Concat { dst, a, b } => {
            output.push(Opcode::Concat.to_byte());
            encode_reg(*dst, output);
            encode_reg(*a, output);
            encode_reg(*b, output);
        }

        Instruction::CharToStr { dst, src } => {
            output.push(Opcode::CharToStr.to_byte());
            encode_reg(*dst, output);
            encode_reg(*src, output);
        }

        Instruction::NewRange {
            dst,
            start,
            end,
            inclusive,
        } => {
            output.push(Opcode::NewRange.to_byte());
            encode_reg(*dst, output);
            encode_reg(*start, output);
            encode_reg(*end, output);
            output.push(if *inclusive { 1 } else { 0 });
        }

        // ====================================================================
        // Stack Operations
        // ====================================================================
        Instruction::Push { src } => {
            output.push(Opcode::Push.to_byte());
            encode_reg(*src, output);
        }

        Instruction::Pop { dst } => {
            output.push(Opcode::Pop.to_byte());
            encode_reg(*dst, output);
        }

        // ====================================================================
        // Indirect Calls
        // ====================================================================
        Instruction::CallR { dst, func, argc } => {
            output.push(Opcode::CallR.to_byte());
            encode_reg(*dst, output);
            encode_reg(*func, output);
            output.push(*argc);
        }

        // ====================================================================
        // Nil Value
        // ====================================================================
        Instruction::LoadNil { dst } => {
            output.push(Opcode::LoadNil.to_byte());
            encode_reg(*dst, output);
        }

        // ====================================================================
        // Exception Handling
        // ====================================================================
        Instruction::Throw { error } => {
            output.push(Opcode::Throw.to_byte());
            encode_reg(*error, output);
        }

        Instruction::TryBegin { handler_offset } => {
            output.push(Opcode::TryBegin.to_byte());
            displacement(*handler_offset, output);
        }

        Instruction::TryEnd => {
            output.push(Opcode::TryEnd.to_byte());
        }

        Instruction::GetException { dst } => {
            output.push(Opcode::GetException.to_byte());
            encode_reg(*dst, output);
        }
        Instruction::DiscardException { dst } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::DiscardException.to_byte());
            encode_reg(*dst, output);
        }
        Instruction::RethrowException => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::RethrowException.to_byte());
        }

        // ====================================================================
        // Future/Async Operations (extended)
        // ====================================================================
        Instruction::FutureReady { dst, future } => {
            output.push(Opcode::FutureReady.to_byte());
            encode_reg(*dst, output);
            encode_reg(*future, output);
        }

        Instruction::FutureGet { dst, future } => {
            output.push(Opcode::FutureGet.to_byte());
            encode_reg(*dst, output);
            encode_reg(*future, output);
        }

        Instruction::AsyncNext { dst, iter } => {
            output.push(Opcode::AsyncNext.to_byte());
            encode_reg(*dst, output);
            encode_reg(*iter, output);
        }

        // ====================================================================
        // Context System (extended)
        // ====================================================================
        Instruction::PushContext { name, handler } => {
            output.push(Opcode::PushContext.to_byte());
            encode_varint(*name as u64, output);
            encode_reg(*handler, output);
        }

        Instruction::PopContext { name } => {
            output.push(Opcode::PopContext.to_byte());
            encode_varint(*name as u64, output);
        }

        Instruction::Attenuate {
            dst,
            context,
            capabilities,
        } => {
            output.push(Opcode::Attenuate.to_byte());
            encode_reg(*dst, output);
            encode_reg(*context, output);
            encode_varint(*capabilities as u64, output);
        }

        // ====================================================================
        // Collection Operations (extended)
        // ====================================================================
        Instruction::Iter { dst, iterable } => {
            output.push(Opcode::IterNew.to_byte());
            encode_reg(*dst, output);
            encode_reg(*iterable, output);
        }

        Instruction::GetTag { dst, variant } => {
            output.push(Opcode::GetTag.to_byte());
            encode_reg(*dst, output);
            encode_reg(*variant, output);
        }

        Instruction::MakeVariant {
            dst,
            tag,
            field_count,
        } => {
            output.push(Opcode::MakeVariant.to_byte());
            encode_reg(*dst, output);
            encode_varint(*tag as u64, output);
            encode_varint(*field_count as u64, output);
        }

        // #146 Phase 3 — typed variant under Extended sub-op 0x01.
        // Wire format: [0x1F][0x01][reg:dst][varint:type_id]
        // [varint:tag][varint:field_count]. Performance-critical:
        // varint encoding keeps the typical 6-byte footprint
        // (1 + 1 + 2 (reg) + 1 (type_id) + 1 (tag) + 1 (field_count))
        // for small ids — only 1 byte over MakeVariant.
        Instruction::MakeVariantTyped {
            dst,
            type_id,
            tag,
            field_count,
        } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::MakeVariantTyped.to_byte());
            encode_reg(*dst, output);
            encode_varint(*type_id as u64, output);
            encode_varint(*tag as u64, output);
            encode_varint(*field_count as u64, output);
        }

        // FIELD-ACCESS-BYNAME-1 — runtime-resolved field access.
        // Wire formats mirror the Tier-0 stream readers in
        // `dispatch_table/handlers/extended.rs` exactly.
        Instruction::GetFieldNamed { dst, obj, name } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::GetFieldNamed.to_byte());
            encode_reg(*dst, output);
            encode_reg(*obj, output);
            encode_varint(*name as u64, output);
        }
        Instruction::SetFieldNamed { obj, name, value } => {
            output.push(Opcode::Extended.to_byte());
            output.push(ExtendedSubOpcode::SetFieldNamed.to_byte());
            encode_reg(*obj, output);
            encode_varint(*name as u64, output);
            encode_reg(*value, output);
        }

        Instruction::SetVariantData {
            variant,
            field,
            value,
        } => {
            output.push(Opcode::SetVariantData.to_byte());
            encode_reg(*variant, output);
            encode_varint(*field as u64, output);
            encode_reg(*value, output);
        }

        Instruction::GetVariantData {
            dst,
            variant,
            field,
        } => {
            output.push(Opcode::GetVariantData.to_byte());
            encode_reg(*dst, output);
            encode_reg(*variant, output);
            encode_varint(*field as u64, output);
        }

        Instruction::GetVariantDataRef {
            dst,
            variant,
            field,
        } => {
            output.push(Opcode::GetVariantDataRef.to_byte());
            encode_reg(*dst, output);
            encode_reg(*variant, output);
            encode_varint(*field as u64, output);
        }

        Instruction::MakePi {
            dst,
            param,
            return_type_id,
        } => {
            output.push(Opcode::MakePi.to_byte());
            encode_reg(*dst, output);
            encode_reg(*param, output);
            encode_varint(*return_type_id as u64, output);
        }

        Instruction::MakeSigma {
            dst,
            witness,
            payload,
        } => {
            output.push(Opcode::MakeSigma.to_byte());
            encode_reg(*dst, output);
            encode_reg(*witness, output);
            encode_reg(*payload, output);
        }

        Instruction::MakeWitness {
            dst,
            value,
            proof_hash,
        } => {
            output.push(Opcode::MakeWitness.to_byte());
            encode_reg(*dst, output);
            encode_reg(*value, output);
            encode_varint(*proof_hash as u64, output);
        }

        // The legacy MakeList/MakeMap/MakeSet arms here used to duplicate the
        // NewList/NewMap/NewSet arms above — same Opcode, same wire format,
        // different IR variant.  Since the variants are now unified into
        // NewList/NewMap/NewSet { dst, capacity_hint }, the earlier arms cover
        // both the empty-default case (capacity_hint=0) and the literal case
        // (capacity_hint=N).  No second arm needed.

        Instruction::MapInsert { map, key, value } => {
            output.push(Opcode::MapSet.to_byte());
            encode_reg(*map, output);
            encode_reg(*key, output);
            encode_reg(*value, output);
        }

        // ====================================================================
        // Structured Concurrency (Nursery)
        // Uses dedicated opcodes (0xCA-0xCF) for core operations
        // and NurseryConfig (0xCE) with extended config_type for Enter/Exit/Set
        // ====================================================================
        Instruction::NurseryInit { dst } => {
            // NurseryInit: 0xCA dst
            output.push(Opcode::NurseryInit.to_byte());
            encode_reg(*dst, output);
        }

        Instruction::NurserySetTimeout { nursery, timeout } => {
            // NurseryConfig: 0xCE nursery config_type=0 value
            output.push(Opcode::NurseryConfig.to_byte());
            encode_reg(*nursery, output);
            encode_varint(0, output); // config_type: timeout
            encode_reg(*timeout, output);
        }

        Instruction::NurserySetMaxTasks { nursery, max_tasks } => {
            // NurseryConfig: 0xCE nursery config_type=1 value
            output.push(Opcode::NurseryConfig.to_byte());
            encode_reg(*nursery, output);
            encode_varint(1, output); // config_type: max_tasks
            encode_reg(*max_tasks, output);
        }

        Instruction::NurserySetErrorBehavior { nursery, behavior } => {
            // NurseryConfig: 0xCE nursery config_type=2 value
            output.push(Opcode::NurseryConfig.to_byte());
            encode_reg(*nursery, output);
            encode_varint(2, output); // config_type: error_behavior
            encode_reg(*behavior, output);
        }

        Instruction::NurseryEnter { nursery } => {
            // NurseryConfig: 0xCE nursery config_type=3 (enter scope)
            // Value register not used - set to same as nursery
            output.push(Opcode::NurseryConfig.to_byte());
            encode_reg(*nursery, output);
            encode_varint(3, output); // config_type: enter
            encode_reg(*nursery, output); // dummy value reg
        }

        Instruction::NurseryExit { nursery } => {
            // NurseryConfig: 0xCE nursery config_type=4 (exit scope)
            // Value register not used - set to same as nursery
            output.push(Opcode::NurseryConfig.to_byte());
            encode_reg(*nursery, output);
            encode_varint(4, output); // config_type: exit
            encode_reg(*nursery, output); // dummy value reg
        }

        Instruction::NurserySpawn { dst, nursery, task } => {
            // NurserySpawn: 0xCB dst nursery func_id
            output.push(Opcode::NurserySpawn.to_byte());
            encode_reg(*dst, output);
            encode_reg(*nursery, output);
            encode_reg(*task, output);
        }

        Instruction::NurseryAwaitAll { nursery, success } => {
            // NurseryAwait: 0xCC success nursery
            output.push(Opcode::NurseryAwait.to_byte());
            encode_reg(*success, output);
            encode_reg(*nursery, output);
        }

        Instruction::NurseryGetError { nursery, dst } => {
            // NurseryError: 0xCF dst nursery
            output.push(Opcode::NurseryError.to_byte());
            encode_reg(*dst, output);
            encode_reg(*nursery, output);
        }

        Instruction::NurseryCancel { nursery } => {
            // NurseryCancel: 0xCD nursery
            output.push(Opcode::NurseryCancel.to_byte());
            encode_reg(*nursery, output);
        }

        // ====================================================================
        // V-LLSI System Operations
        // ====================================================================
        Instruction::SyscallLinux {
            dst,
            num,
            a1,
            a2,
            a3,
            a4,
            a5,
            a6,
        } => {
            output.push(Opcode::SyscallLinux.to_byte());
            encode_reg(*dst, output);
            encode_reg(*num, output);
            encode_reg(*a1, output);
            encode_reg(*a2, output);
            encode_reg(*a3, output);
            encode_reg(*a4, output);
            encode_reg(*a5, output);
            encode_reg(*a6, output);
        }

        Instruction::Mmap {
            dst,
            addr,
            len,
            prot,
            flags,
            fd,
            offset,
        } => {
            output.push(Opcode::Mmap.to_byte());
            encode_reg(*dst, output);
            encode_reg(*addr, output);
            encode_reg(*len, output);
            encode_reg(*prot, output);
            encode_reg(*flags, output);
            encode_reg(*fd, output);
            encode_reg(*offset, output);
        }

        Instruction::Munmap { dst, addr, len } => {
            output.push(Opcode::Munmap.to_byte());
            encode_reg(*dst, output);
            encode_reg(*addr, output);
            encode_reg(*len, output);
        }

        Instruction::AtomicLoad {
            dst,
            ptr,
            ordering,
            size,
        } => {
            output.push(Opcode::AtomicLoad.to_byte());
            encode_reg(*dst, output);
            encode_reg(*ptr, output);
            output.push(*ordering);
            output.push(*size);
        }

        Instruction::AtomicStore {
            ptr,
            val,
            ordering,
            size,
        } => {
            output.push(Opcode::AtomicStore.to_byte());
            encode_reg(*ptr, output);
            encode_reg(*val, output);
            output.push(*ordering);
            output.push(*size);
        }

        Instruction::AtomicCas {
            dst,
            ptr,
            expected,
            desired,
            ordering,
            size,
        } => {
            output.push(Opcode::AtomicCas.to_byte());
            encode_reg(*dst, output);
            encode_reg(*ptr, output);
            encode_reg(*expected, output);
            encode_reg(*desired, output);
            output.push(*ordering);
            output.push(*size);
        }

        Instruction::AtomicFence { ordering } => {
            output.push(Opcode::AtomicFence.to_byte());
            output.push(*ordering);
        }

        Instruction::IoSubmit { dst, engine, ops } => {
            output.push(Opcode::IoSubmit.to_byte());
            encode_reg(*dst, output);
            encode_reg(*engine, output);
            encode_reg(*ops, output);
        }

        Instruction::IoPoll {
            dst,
            engine,
            timeout,
        } => {
            output.push(Opcode::IoPoll.to_byte());
            encode_reg(*dst, output);
            encode_reg(*engine, output);
            encode_reg(*timeout, output);
        }

        Instruction::TlsGet { dst, slot } => {
            output.push(Opcode::TlsGet.to_byte());
            encode_reg(*dst, output);
            encode_reg(*slot, output);
        }

        Instruction::TlsSet { slot, val } => {
            output.push(Opcode::TlsSet.to_byte());
            encode_reg(*slot, output);
            encode_reg(*val, output);
        }

        // ====================================================================
        // Extended-opcode encoding: opcode + sub_op + varint(operand_len)
        // + operand_bytes.
        //
        // Pre-fix the encoder emitted just `opcode + sub_op +
        // operands` with no length prefix.  The interpreter dispatch
        // path read operands lazily per sub_op, but any sequential
        // decoder (the linker's `rewrite_function_bytecode`,
        // bytecode validators, the disassembler) had no way to know
        // where the operand bytes ended and the next instruction
        // began — `decode_instruction` left `*offset` pointing into
        // the operand bytes, then read garbage as the next opcode.
        // Empirical impact: `linker_round_trip_through_embedded_archive`
        // failed on every function whose body contained a CBGR / Text
        // / Math / etc. extended op.
        //
        // The varint length prefix is consumed by the interpreter's
        // `handle_*_extended` dispatch (one read_varint after read_u8
        // for sub_op) — see crates/verum_vbc/src/interpreter/
        // dispatch_table/handlers/{cbgr,text,math,...}_extended.rs.
        // ====================================================================
        Instruction::ArithExtended { sub_op, operands } => {
            output.push(Opcode::ArithExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::TensorExtended { sub_op, operands } => {
            // TensorExtended carrier — emitted by
            // `emit_intrinsic_tensor_extended` for the 114
            // `TensorExtendedOpcode`-strategy intrinsics.  Operand
            // bytes pack `[dst:1-2b][arg0:1-2b]…` per the codegen-side
            // helper.
            //
            // Wire format aligned with every other extended carrier
            // (Arith/Math/Simd/Char/Cbgr/Text/Mem/Log):
            // `opcode + sub_op + varint(operand_byte_count) + operand_bytes`.
            // The varint length prefix makes the format self-describing
            // and immune to the registry-driven arity table getting out
            // of sync (which it had — TENSOR_UNOP at param_count=2 and
            // TENSOR_SIGMOID at param_count=1 both shared sub_op
            // UnopFromArgs, so any single-arity decoder mis-decoded
            // one of them).  See the registry-driven decoder dispatch
            // at `Opcode::TensorExtended` for the unified read path.
            output.push(Opcode::TensorExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::MathExtended { sub_op, operands } => {
            output.push(Opcode::MathExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::SimdExtended { sub_op, operands } => {
            output.push(Opcode::SimdExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::CharExtended { sub_op, operands } => {
            output.push(Opcode::CharExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::CbgrExtended { sub_op, operands } => {
            output.push(Opcode::CbgrExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::TextExtended { sub_op, operands } => {
            output.push(Opcode::TextExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::GpuExtended { sub_op, operands } => {
            // GpuExtended carrier uses the same length-prefix convention as all
            // other extended families (Ffi/Math/Arith/Text/…) so the linker,
            // disassembler, and validator can round-trip it without knowing
            // per-sub_op operand schemas.  The interpreter skips the length byte
            // before dispatching on sub_op.
            output.push(Opcode::GpuExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::FfiExtended { sub_op, operands } => {
            output.push(Opcode::FfiExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        // Family gateways (T0852) — same envelope as FfiExtended.
        Instruction::TimeExtended { sub_op, operands } => {
            output.push(Opcode::TimeExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::SysExtended { sub_op, operands } => {
            output.push(Opcode::SysExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::MachExtended { sub_op, operands } => {
            output.push(Opcode::MachExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::SyncExtended { sub_op, operands } => {
            output.push(Opcode::SyncExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::DerefWideRef { dst, reference } => {
            let mut operands = Vec::new();
            encode_reg(*dst, &mut operands);
            encode_reg(*reference, &mut operands);
            output.push(Opcode::MemExtended.to_byte());
            output.push(MemSubOpcode::DerefWideRef.to_byte());
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(&operands);
        }
        Instruction::PtrWriteRecord { address, value, type_ref, unaligned } => {
            let mut operands = Vec::new();
            encode_reg(*address, &mut operands);
            encode_reg(*value, &mut operands);
            encode_type_ref(type_ref, &mut operands);
            output.push(Opcode::MemExtended.to_byte());
            let opcode = if *unaligned {
                MemSubOpcode::PtrWriteUnalignedRecord
            } else {
                MemSubOpcode::PtrWriteRecord
            };
            output.push(opcode.to_byte());
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(&operands);
        }
        Instruction::HeapSlot { dst, address, action, type_ref } => {
            let operation = match action {
                HeapSlotAction::Init(_) => MemSubOpcode::HeapSlotInit,
                HeapSlotAction::Take => MemSubOpcode::HeapSlotTake,
                HeapSlotAction::Drop => MemSubOpcode::HeapSlotDrop,
                HeapSlotAction::SharedInit(_) => MemSubOpcode::SharedSlotInit,
                HeapSlotAction::SharedTake => MemSubOpcode::SharedSlotTake,
                HeapSlotAction::SharedDrop => MemSubOpcode::SharedSlotDrop,
                HeapSlotAction::TryReleaseCallable => MemSubOpcode::HeapSlotTryReleaseCallable,
                HeapSlotAction::Borrow { mutable: false } => MemSubOpcode::HeapSlotBorrow,
                HeapSlotAction::Borrow { mutable: true } => MemSubOpcode::HeapSlotBorrowMut,
            };
            let mut operands = Vec::new();
            encode_reg(*dst, &mut operands);
            encode_reg(*address, &mut operands);
            if let Some(value) = action.initializer() { encode_reg(value, &mut operands); }
            encode_type_ref(type_ref, &mut operands);
            output.push(Opcode::MemExtended.to_byte());
            output.push(operation.to_byte());
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(&operands);
        }
        Instruction::MemExtended { sub_op, operands } => {
            output.push(Opcode::MemExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }
        Instruction::Extended { sub_op, operands } => {
            // NOTE: this generic Extended carrier does NOT use the
            // length-prefixed format the other extended opcodes do
            // — it shares the wire format with structural typed
            // siblings like `MakeVariantTyped`, where the sub_op
            // alone determines how many operand bytes follow.  The
            // sequential decoder (decode_instruction) routes typed
            // sub-ops to their dedicated parsers and falls back to
            // the opaque path only for known-zero-operand sub-ops
            // (Reserved=0x00, ProcessExit=0x10).
            output.push(Opcode::Extended.to_byte());
            output.push(*sub_op);
            output.extend_from_slice(operands);
        }
        Instruction::LogExtended { sub_op, operands } => {
            output.push(Opcode::LogExtended.to_byte());
            output.push(*sub_op);
            encode_varint(operands.len() as u64, output);
            output.extend_from_slice(operands);
        }

        // ====================================================================
        // Meta-Programming
        // ====================================================================
        Instruction::MetaQuote {
            dst,
            bytes_const_id,
        } => {
            output.push(Opcode::MetaQuote.to_byte());
            encode_reg(*dst, output);
            encode_varint(*bytes_const_id as u64, output);
        }

        Instruction::MetaSplice { src } => {
            output.push(Opcode::MetaSplice.to_byte());
            encode_reg(*src, output);
        }

        Instruction::MetaEval { dst, expr } => {
            output.push(Opcode::MetaEval.to_byte());
            encode_reg(*dst, output);
            encode_reg(*expr, output);
        }

        Instruction::MetaReflect { dst, type_id } => {
            output.push(Opcode::MetaReflect.to_byte());
            encode_reg(*dst, output);
            encode_varint(*type_id as u64, output);
        }

        // ====================================================================
        // Optimization hint instructions (metadata-only, encode as Nop)
        // ====================================================================
        Instruction::LoopHint { .. }
        | Instruction::BranchHint { .. }
        | Instruction::PrefetchHint { .. }
        | Instruction::OptBarrier { .. } => {
            output.push(Opcode::Nop.to_byte());
        }

        // ====================================================================
        // Raw (passthrough)
        // ====================================================================
        Instruction::Raw { opcode, data } => {
            output.push(opcode.to_byte());
            output.extend_from_slice(data);
        }

        // ====================================================================
        // Cubical type theory (CubicalExtended = 0xDE)
        // ====================================================================
        Instruction::CubicalExtended { sub_op, dst, args } => {
            output.push(Opcode::CubicalExtended.to_byte());
            output.push(*sub_op);
            // Canonical variable-width registers (T0420). The interpreter reads
            // these through `read_reg`, which spends TWO bytes on any register
            // >= 128, so the previous `dst.0 as u8` truncation disagreed with
            // its own reader: it corrupted the register value, and whenever the
            // truncated byte happened to land >= 128 `read_reg` also consumed a
            // following byte that was never a register, desynchronising the
            // stream. `args.len()` stays a plain u8 — it is a small count, not
            // a register, and all three sides already agree on that width.
            encode_reg(*dst, output);
            output.push(args.len() as u8);
            for arg in args {
                encode_reg(*arg, output);
            }
        }
    }

    output.len() - start_len
}

/// Use the existing escaped extended carrier for structured operations too.
/// Length includes the extended opcode; registers retain their variable width.
fn encode_escaped_tensor_header(
    sub_op: TensorExtSubOpcode,
    operand_size: usize,
    output: &mut Vec<u8>,
) {
    output.push(Opcode::TensorExtended.to_byte());
    output.push(crate::instruction::TENSOR_EXT_ESCAPE_SUB_OP);
    encode_varint((1 + operand_size) as u64, output);
    output.push(sub_op.to_byte());
}

/// Recover typed escaped tensor-extended instructions (`Permission*`,
/// `RandomU64`, `RandomFloat`) from both historical bare operands and the
/// canonical `0xFF`-escaped carrier. The caller owns the operand boundary.
fn decode_escaped_tensor_ext_instruction(
    sub_op: u8,
    data: &[u8],
    offset: &mut usize,
) -> Option<VbcResult<Instruction>> {
    match TensorExtSubOpcode::from_byte(sub_op) {
        Some(TensorExtSubOpcode::RandomU64) => Some((|| {
            Ok(Instruction::RandomU64 {
                dst: decode_reg(data, offset)?,
            })
        })()),
        Some(TensorExtSubOpcode::RandomFloat) => Some((|| {
            Ok(Instruction::RandomFloat {
                dst: decode_reg(data, offset)?,
                low: decode_reg(data, offset)?,
                high: decode_reg(data, offset)?,
            })
        })()),
        Some(TensorExtSubOpcode::PermissionCheckWire) => Some((|| {
            Ok(Instruction::PermissionCheckWire {
                dst: decode_reg(data, offset)?,
                scope_tag: decode_reg(data, offset)?,
                target_id: decode_reg(data, offset)?,
            })
        })()),
        Some(TensorExtSubOpcode::PermissionAssert) => Some((|| {
            Ok(Instruction::PermissionAssert {
                scope_tag: decode_u8(data, offset)?,
                target_id: decode_reg(data, offset)?,
            })
        })()),
        Some(TensorExtSubOpcode::PermissionStatsRead) => Some((|| {
            Ok(Instruction::PermissionStatsRead {
                dst: decode_reg(data, offset)?,
                selector: decode_reg(data, offset)?,
            })
        })()),
        Some(TensorExtSubOpcode::PermissionStatsClear) => Some((|| {
            Ok(Instruction::PermissionStatsClear {
                dst: decode_reg(data, offset)?,
            })
        })()),
        _ => None,
    }
}

/// Encodes a vector of registers.
#[inline]
fn encode_reg_vec(regs: &[Reg], output: &mut Vec<u8>) {
    encode_varint(regs.len() as u64, output);
    for r in regs {
        encode_reg(*r, output);
    }
}

/// Encodes an optional register.
#[inline]
fn encode_optional_reg(reg: Option<Reg>, output: &mut Vec<u8>) {
    match reg {
        Some(r) => {
            output.push(1);
            encode_reg(r, output);
        }
        None => {
            output.push(0);
        }
    }
}

/// Wire tag shared by the full type codec and the bounded scalar reader.
pub(crate) const CONCRETE_TYPE_TAG: u8 = 0x00;

/// Encodes a TypeRef.
///
/// Encoding format matches the actual TypeRef enum variants:
/// - 0x00: Concrete(TypeId)
/// - 0x01: Generic(TypeParamId)
/// - 0x02: Instantiated { base, args }
/// - 0x03: Function { params, return_type, contexts }
/// - 0x04: Reference { inner, mutability, tier }
/// - 0x05: Tuple(elems)
/// - 0x06: Array { element, length }
/// - 0x07: Slice(inner)
/// - 0x08: rejected legacy unscoped rank-2 function
/// - 0x0C: scoped Rank2Function { type_param_count, params, return_type, contexts }
/// - 0x09: Legacy plain associated projection (read-only)
/// - 0x0E: AssociatedProjection { base, qualifier, assoc, args }
/// - 0x0A: ConstValue(i64) — const-generic value argument
#[inline]
pub(crate) fn encode_type_ref(type_ref: &TypeRef, output: &mut Vec<u8>) {
    match type_ref {
        TypeRef::Concrete(type_id) => {
            output.push(CONCRETE_TYPE_TAG);
            encode_varint(type_id.0 as u64, output);
        }
        TypeRef::Generic(type_param_id) => {
            output.push(0x01);
            encode_varint(type_param_id.0 as u64, output);
        }
        TypeRef::Instantiated { base, args } => {
            output.push(0x02);
            encode_varint(base.0 as u64, output);
            encode_varint(args.len() as u64, output);
            for arg in args {
                encode_type_ref(arg, output);
            }
        }
        TypeRef::Function {
            is_async,
            params,
            return_type,
            contexts,
        } => {
            output.push(0x03 | (u8::from(*is_async) << 4));
            encode_varint(params.len() as u64, output);
            for p in params {
                encode_type_ref(p, output);
            }
            encode_type_ref(return_type, output);
            encode_varint(contexts.len() as u64, output);
            for ctx in contexts {
                encode_varint(ctx.0 as u64, output);
            }
        }
        TypeRef::Reference {
            inner,
            mutability,
            tier,
        } => {
            output.push(0x04);
            encode_type_ref(inner, output);
            output.push(*mutability as u8);
            output.push(*tier as u8);
        }
        TypeRef::Tuple(elems) => {
            output.push(0x05);
            encode_varint(elems.len() as u64, output);
            for e in elems {
                encode_type_ref(e, output);
            }
        }
        TypeRef::Array { element, length } => {
            output.push(0x06);
            encode_type_ref(element, output);
            encode_varint(*length, output);
        }
        TypeRef::Slice(inner) => {
            output.push(0x07);
            encode_type_ref(inner, output);
        }
        TypeRef::Rank2Function {
            is_async,
            type_param_count,
            params,
            return_type,
            contexts,
        } => {
            output.push(0x0C | (u8::from(*is_async) << 4));
            encode_varint(*type_param_count as u64, output);
            encode_varint(params.len() as u64, output);
            for p in params {
                encode_type_ref(p, output);
            }
            encode_type_ref(return_type, output);
            encode_varint(contexts.len() as u64, output);
            for ctx in contexts {
                encode_varint(ctx.0 as u64, output);
            }
        }
        TypeRef::AssociatedProjection { base, qualifier, assoc, args } => {
            output.push(0x0E);
            encode_type_ref(base, output);
            output.push(u8::from(qualifier.is_some()));
            if let Some(application) = qualifier {
                encode_varint(u64::from(application.protocol.0), output);
                encode_varint(application.args.len() as u64, output);
                for argument in &application.args { encode_type_ref(argument, output); }
            }
            let bytes = assoc.as_bytes();
            encode_varint(bytes.len() as u64, output);
            output.extend_from_slice(bytes);
            encode_varint(args.len() as u64, output);
            for argument in args { encode_type_ref(argument, output); }
        }
        TypeRef::Dynamic(object) => {
            output.push(0x10);
            encode_varint(object.bounds.len() as u64, output);
            for bound in &object.bounds { encode_protocol_application(bound, output); }
            encode_varint(object.bindings.len() as u64, output);
            for binding in &object.bindings {
                encode_protocol_application(&binding.owner, output);
                encode_varint(binding.member.len() as u64, output);
                output.extend_from_slice(binding.member.as_bytes());
                encode_type_ref(&binding.value, output);
            }
        }
        TypeRef::ConstSequence(values) => {
            output.push(0x0F);
            values.encode(output);
        }
        TypeRef::ConstValue(v) => {
            // CONST-GENERIC-VALUE-CARRY-1: const-generic value argument.
            // Two's-complement round-trip through u64 (negatives take the
            // 10-byte varint form; lossless).
            output.push(0x0A);
            encode_varint(*v as u64, output);
        }
        TypeRef::RecordFieldProjection { owner, ordinal } => {
            output.push(0x0D);
            encode_varint(u64::from(owner.0), output);
            encode_varint(u64::from(*ordinal), output);
        }
    }
}

fn encode_protocol_application(
    application: &crate::types::ProtocolApplication,
    output: &mut Vec<u8>,
) {
    encode_varint(u64::from(application.protocol.0), output);
    encode_varint(application.args.len() as u64, output);
    for argument in &application.args {
        encode_type_ref(argument, output);
    }
}

// ============================================================================
// Instruction Decoding
// ============================================================================

/// Read the exact register layout of a tensor storage query.
pub fn decode_tensor_geometry_operands(bytes: &[u8]) -> VbcResult<(Reg, crate::instruction::TensorGeometryField, Reg, Option<Reg>)> {
    use crate::instruction::TensorGeometryField;
    let mut offset = 0;
    let destination = decode_reg(bytes, &mut offset)?;
    let code = decode_u8(bytes, &mut offset)?;
    let field = TensorGeometryField::from_byte(code).ok_or_else(|| VbcError::InvalidInstructionEncoding {
        offset: offset - 1, reason: "unknown tensor geometry field".into(),
    })?;
    let source = decode_reg(bytes, &mut offset)?;
    let axis = field.needs_axis().then(|| decode_reg(bytes, &mut offset)).transpose()?;
    if offset != bytes.len() {
        return Err(VbcError::InvalidInstructionEncoding { offset, reason: "unexpected tensor geometry operands".into() });
    }
    Ok((destination, field, source, axis))
}

/// Registry-driven `TensorExtended` operand arity for sub-ops emitted
/// by `emit_intrinsic_tensor_extended` (registry strategy
/// `TensorExtendedOpcode(...)`).  The arity is `param_count + 1`
/// (the leading `dst` register slot).  Returns `None` for sub-ops
/// not in the register-encoded list — the decoder then dispatches
/// to the structured per-sub_op arms.
///
/// Source of truth: `crates/verum_vbc/src/intrinsics/registry.rs`.
/// When a new `TensorExtendedOpcode`-strategy intrinsic lands, add
/// (sub_op_byte, param_count + 1) here.  Without the entry, the
/// linker round trip surfaces it as `InvalidOpcode` against the
/// structured arms.
fn registry_driven_tensor_arity(sub_op: u8) -> Option<usize> {
    use crate::instruction::TensorSubOpcode as T;
    let kind = T::from_byte(sub_op)?;
    Some(match kind {
        // Tensor creation (registry param_count + 1 dst).
        T::NewFromArgs => 3,
        T::FillFromArgs => 4,
        T::FromSliceArgs => 4,
        T::Arange => 5,
        T::ArangeUsize => 4,
        T::Linspace => 5,
        T::Rand => 4,
        T::RandomFloat01 => 1,
        T::Identity => 3,
        T::Clone => 2,
        T::Uniform => 4,
        T::FromArray => 2,
        T::TensorFromSliceUsize => 2,
        // Reshape / view ops.
        T::ReshapeFromArgs => 3,
        T::TransposeFromArgs => 2,
        T::Permute => 3,
        T::SliceFromArgs => 3,
        T::Index => 3,
        T::Squeeze => 3,
        T::Broadcast => 3,
        T::Repeat => 3,
        T::Stack => 3,
        T::Concat => 3,
        T::ToDevice => 3,
        T::Contiguous => 2,
        // Element access.
        T::GetElementFromArgs | T::IndexValue => 3,
        T::SetElementFromArgs => 4,
        T::GetScalar => 3,
        T::SetScalar => 4,
        T::Gather => 4,
        T::GatherNd => 3,
        T::MaskedSelect => 3,
        T::MaskedFill => 4,
        T::Nonzero => 2,
        T::Where => 4,
        T::Cast => 3,
        T::Lerp => 4,
        T::Clamp => 4,
        T::Cmp => 4,
        T::Bincount => 3,
        T::OneHot => 4,
        T::Split => 4,
        T::SplitAt => 4,
        T::Diag => 2,
        // Element-wise / unary ops.
        T::UnopFromArgs => 2,
        T::BinopFromArgs => 4,
        T::Tanh => 2,
        T::LeakyRelu => 3,
        T::Expm => 2,
        T::Inverse => 2,
        T::Tril => 2,
        T::Triu => 2,
        T::IsTraining => 1,
        T::Unsqueeze => 3,
        T::FormatValue => 2,
        T::FunctionSchemaToJson => 2,
        T::JsonSchemaToJson => 2,
        T::ParseFunctionCalls => 2,
        T::ParseToolCall => 2,
        T::Cumulative => 4,
        // Reductions.
        T::ReduceFromArgs => 3,
        T::Argmax => 3,
        T::Topk => 3,
        T::Trace => 2,
        T::TensorNorm => 2,
        // Linear algebra.
        T::MatmulFromArgs => 3,
        T::BatchMatmul => 3,
        T::Dot => 3,
        T::Outer => 3,
        T::Einsum => 3,
        T::Conv => 3,
        T::Solve => 3,
        T::TriSolve => 3,
        T::QR => 2,
        T::SVD => 2,
        T::LU => 2,
        T::Eig => 2,
        T::EigSymmetric => 2,
        T::Cholesky => 2,
        T::Det => 2,
        T::QuantizedMatmul => 5,
        // ML / neural-net layer ops.
        T::Softmax => 3,
        T::LayerNorm => 5,
        T::BatchNorm => 6,
        T::PagedAttention => 5,
        // FFT / signal.
        T::Rfft => 3,
        T::Irfft => 3,
        T::ComplexMul => 3,
        T::ComplexPow => 3,
        T::SsmScan => 5,
        // Distribution / parallelism.
        T::AllReduce => 4,
        T::AllGather => 3,
        T::ReduceScatter => 4,
        T::Barrier => 2,
        T::DistGetRank => 2,
        T::DistNewGroup => 2,
        T::DistWorldGroup => 1,
        T::CollectiveGather => 4,
        T::CollectiveScatter => 3,
        T::P2PSend => 3,
        T::P2PRecv => 2,
        T::MeshSelect => 3,
        T::PmapTransform => 5,
        T::PmapAllGather => 3,
        T::PmapPmax => 3,
        T::PmapPmean => 3,
        T::PmapPsum => 3,
        T::VmapTransform => 4,
        // Sampling.
        T::SampleTemperature => 3,
        T::SampleTopP => 3,
        T::GenerateRequestId => 1,
        // Tokenizer.
        T::TokenizerEncode => 3,
        T::TokenizerDecode => 3,
        T::TokenizerLoadBpe => 3,
        T::TokenizerLoadPretrained => 2,
        T::TokenizerLoadSpm => 2,
        T::TokenizerSpmEncode => 3,
        T::TokenizerSpmDecode => 3,
        op if let Some(layout) = crate::encoding::RdmaLayout::tensor(op) => layout.registers,
        // Autodiff / actor.
        T::GetGrad => 2,
        T::SetGrad => 3,
        // GRAD_BACKWARD: dst + tape handle + cotangent seed.
        T::ModuleBackward => 3,
        T::BucketGradients => 3,
        T::ActorNewId => 1,
        // Regex (under tensor sub-op space).
        T::RegexFindAll => 3,
        T::RegexIsMatch => 3,
        T::RegexReplaceAll => 4,
        T::RegexSplit => 3,
        // Anything else: fall through to structured arms.
        _ => return None,
    })
}

/// The instruction, planner and table handler must agree on the same slot,
/// including when the host can address more than 32 bits.
#[inline]
pub(crate) fn decode_field_index(data: &[u8], offset: &mut usize) -> VbcResult<u32> {
    u32::try_from(decode_varint(data, offset)?)
        .map_err(|_| VbcError::Deserialization("field index exceeds its wire bound".into()))
}

/// A wire delta is a signed i32, even if its low bits would name a valid
/// target. Share the width check across admission, scalar and table dispatch.
#[inline]
pub(crate) fn decode_branch_offset(data: &[u8], offset: &mut usize) -> VbcResult<i32> {
    i32::try_from(decode_signed_varint(data, offset)?)
        .map_err(|_| VbcError::Deserialization("branch offset exceeds its wire bound".into()))
}

/// Consume all arms before applying any delta. The wire carries explicit u32
/// keys, not positional indices. A duplicate has no unique native switch target.
/// Track the current operand for the VM's error PC, including unselected arms.
pub(crate) fn decode_switch_table(
    data: &[u8],
    offset: &mut usize,
    operand_pc: &mut usize,
    mut visit: impl FnMut(u32, i32),
) -> VbcResult<i32> {
    *operand_pc = *offset;
    let default_offset = decode_branch_offset(data, offset)?;
    *operand_pc = *offset;
    let count = decode_varint(data, offset)?;
    // Small switches are common in loops. Keep their keys inline. For larger
    // tables grow only for the entries read, never for the claimed count.
    let mut inline = [0_u32; 8];
    let mut seen = (count > inline.len() as u64).then(verum_common::Set::new);
    for index in 0..count {
        *operand_pc = *offset;
        let key = u32::try_from(decode_varint(data, offset)?)
            .map_err(|_| VbcError::Deserialization("switch key exceeds its wire bound".into()))?;
        let unique = if let Some(keys) = &mut seen {
            keys.insert(key)
        } else {
            let slot = index as usize;
            let fresh = !inline[..slot].contains(&key);
            inline[slot] = key;
            fresh
        };
        if !unique {
            return Err(VbcError::Deserialization("duplicate switch key".into()));
        }
        *operand_pc = *offset;
        let delta = decode_branch_offset(data, offset)?;
        visit(key, delta);
    }
    Ok(default_offset)
}

/// A wider key must never select an existing lexical or named slot by its
/// low bits. Raw VM dispatch uses these same decoders before slot lookup.
#[inline]
pub(crate) fn decode_context_key(data: &[u8], offset: &mut usize) -> VbcResult<u32> {
    u32::try_from(decode_varint(data, offset)?)
        .map_err(|_| VbcError::Deserialization("context key exceeds its wire bound".into()))
}

#[inline]
pub(crate) fn decode_context_offset(data: &[u8], offset: &mut usize) -> VbcResult<i32> {
    i32::try_from(decode_signed_varint(data, offset)?)
        .map_err(|_| VbcError::Deserialization("context scope offset exceeds its wire bound".into()))
}

#[inline]
pub(crate) fn decode_context_member(data: &[u8], offset: &mut usize) -> VbcResult<u16> {
    u16::try_from(decode_varint(data, offset)?)
        .map_err(|_| VbcError::Deserialization("structural context operand exceeds its wire bound".into()))
}

/// A function id or method selector is a wire u32. Reject high bits before
/// looking up local declarations, cross-module symbols or cached call sites.
#[inline]
pub(crate) fn decode_call_target(data: &[u8], offset: &mut usize) -> VbcResult<u32> {
    u32::try_from(decode_varint(data, offset)?)
        .map_err(|_| VbcError::Deserialization("call target exceeds its wire bound".into()))
}

#[inline]
pub(crate) fn decode_spawn_target(data: &[u8], offset: &mut usize) -> VbcResult<u32> {
    u32::try_from(decode_varint(data, offset)?)
        .map_err(|_| VbcError::Deserialization("invalid spawn target".into()))
}

/// Decodes an instruction from bytecode.
///
/// Updates `offset` to point past the decoded instruction.
pub fn decode_instruction(data: &[u8], offset: &mut usize) -> VbcResult<Instruction> {
    let opcode_byte = decode_u8(data, offset)?;

    let opcode = Opcode::from_byte(opcode_byte).ok_or(VbcError::InvalidOpcode(opcode_byte))?;

    match opcode {
        // ====================================================================
        // Data Movement
        // ====================================================================
        Opcode::Mov => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::Mov { dst, src })
        }

        Opcode::LoadK => {
            let dst = decode_reg(data, offset)?;
            let const_id = decode_varint(data, offset)? as u32;
            Ok(Instruction::LoadK { dst, const_id })
        }

        Opcode::LoadI => {
            let dst = decode_reg(data, offset)?;
            let value = decode_signed_varint(data, offset)?;
            Ok(Instruction::LoadI { dst, value })
        }

        Opcode::LoadF => {
            let dst = decode_reg(data, offset)?;
            let value = decode_f64(data, offset)?;
            Ok(Instruction::LoadF { dst, value })
        }

        Opcode::LoadTrue => {
            let dst = decode_reg(data, offset)?;
            Ok(Instruction::LoadTrue { dst })
        }

        Opcode::LoadFalse => {
            let dst = decode_reg(data, offset)?;
            Ok(Instruction::LoadFalse { dst })
        }

        Opcode::LoadUnit => {
            let dst = decode_reg(data, offset)?;
            Ok(Instruction::LoadUnit { dst })
        }

        Opcode::LoadT => {
            let dst = decode_reg(data, offset)?;
            let type_ref = decode_type_ref(data, offset)?;
            Ok(Instruction::LoadT { dst, type_ref })
        }

        Opcode::LoadSmallI => {
            let dst = decode_reg(data, offset)?;
            let value = decode_u8(data, offset)? as i8;
            Ok(Instruction::LoadSmallI { dst, value })
        }

        Opcode::LoadNil => {
            let dst = decode_reg(data, offset)?;
            Ok(Instruction::LoadNil { dst })
        }

        // ====================================================================
        // Type Conversions
        // ====================================================================
        Opcode::CvtIF => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::CvtIF { dst, src })
        }

        Opcode::CvtFI => {
            let mode_byte = decode_u8(data, offset)?;
            let mode = FloatToIntMode::from_byte(mode_byte).unwrap_or(FloatToIntMode::Trunc);
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::CvtFI { mode, dst, src })
        }

        Opcode::CvtIC => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::CvtIC { dst, src })
        }

        Opcode::CvtCI => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::CvtCI { dst, src })
        }

        Opcode::CvtBI => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::CvtBI { dst, src })
        }

        Opcode::CvtToI => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::CvtToI { dst, src })
        }

        Opcode::CvtToF => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::CvtToF { dst, src })
        }

        // ====================================================================
        // Integer Arithmetic
        // ====================================================================
        Opcode::AddI => decode_binary_i(data, offset, BinaryIntOp::Add),
        Opcode::SubI => decode_binary_i(data, offset, BinaryIntOp::Sub),
        Opcode::MulI => decode_binary_i(data, offset, BinaryIntOp::Mul),
        Opcode::DivI => decode_binary_i(data, offset, BinaryIntOp::Div),
        Opcode::ModI => decode_binary_i(data, offset, BinaryIntOp::Mod),
        Opcode::PowI => decode_binary_i(data, offset, BinaryIntOp::Pow),
        Opcode::UDivI => decode_binary_i(data, offset, BinaryIntOp::UDiv),
        Opcode::UModI => decode_binary_i(data, offset, BinaryIntOp::UMod),

        // ====================================================================
        // Float Arithmetic
        // ====================================================================
        Opcode::AddF => decode_binary_f(data, offset, BinaryFloatOp::Add),
        Opcode::SubF => decode_binary_f(data, offset, BinaryFloatOp::Sub),
        Opcode::MulF => decode_binary_f(data, offset, BinaryFloatOp::Mul),
        Opcode::DivF => decode_binary_f(data, offset, BinaryFloatOp::Div),
        Opcode::PowF => decode_binary_f(data, offset, BinaryFloatOp::Pow),
        Opcode::ModF => decode_binary_f(data, offset, BinaryFloatOp::Mod),

        // ====================================================================
        // Generic Arithmetic
        // ====================================================================
        Opcode::AddG => decode_binary_g(data, offset, BinaryGenericOp::Add),
        Opcode::SubG => decode_binary_g(data, offset, BinaryGenericOp::Sub),
        Opcode::MulG => decode_binary_g(data, offset, BinaryGenericOp::Mul),
        Opcode::DivG => decode_binary_g(data, offset, BinaryGenericOp::Div),

        // ====================================================================
        // Unary Operations
        // ====================================================================
        Opcode::NegI => decode_unary_i(data, offset, UnaryIntOp::Neg),
        Opcode::NegF => {
            // NegF carries a mandatory operation byte. AbsF and the unary
            // integer opcodes below go straight to the register pair.
            let sub_offset = *offset;
            let sub_op = decode_u8(data, offset)?;
            let op = UnaryFloatOp::try_from(sub_op).map_err(|()| {
                VbcError::InvalidInstructionEncoding {
                    offset: sub_offset,
                    reason: format!("unknown UnaryF sub-opcode {sub_op:#04x}"),
                }
            })?;
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::UnaryF { op, dst, src })
        }
        Opcode::AbsI => decode_unary_i(data, offset, UnaryIntOp::Abs),
        Opcode::AbsF => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::UnaryF {
                op: UnaryFloatOp::Abs,
                dst,
                src,
            })
        }
        Opcode::Inc => decode_unary_i(data, offset, UnaryIntOp::Inc),
        Opcode::Dec => decode_unary_i(data, offset, UnaryIntOp::Dec),
        Opcode::Not => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::Not { dst, src })
        }

        // ====================================================================
        // Bitwise Operations
        // ====================================================================
        Opcode::Band => decode_bitwise(data, offset, BitwiseOp::And),
        Opcode::Bor => decode_bitwise(data, offset, BitwiseOp::Or),
        Opcode::Bxor => decode_bitwise(data, offset, BitwiseOp::Xor),
        Opcode::Bnot => decode_bitwise(data, offset, BitwiseOp::Not),
        Opcode::Shl => decode_bitwise(data, offset, BitwiseOp::Shl),
        Opcode::Shr => decode_bitwise(data, offset, BitwiseOp::Shr),
        Opcode::Ushr => decode_bitwise(data, offset, BitwiseOp::Ushr),

        // ====================================================================
        // Integer Comparison
        // ====================================================================
        Opcode::EqI => decode_cmp_i(data, offset, CompareOp::Eq),
        Opcode::NeI => decode_cmp_i(data, offset, CompareOp::Ne),
        Opcode::LtI => decode_cmp_i(data, offset, CompareOp::Lt),
        Opcode::LeI => decode_cmp_i(data, offset, CompareOp::Le),
        Opcode::GtI => decode_cmp_i(data, offset, CompareOp::Gt),
        Opcode::GeI => decode_cmp_i(data, offset, CompareOp::Ge),

        // ====================================================================
        // Float Comparison
        // ====================================================================
        Opcode::EqF => decode_cmp_f(data, offset, CompareOp::Eq),
        Opcode::NeF => decode_cmp_f(data, offset, CompareOp::Ne),
        Opcode::LtF => decode_cmp_f(data, offset, CompareOp::Lt),
        Opcode::LeF => decode_cmp_f(data, offset, CompareOp::Le),
        Opcode::GtF => decode_cmp_f(data, offset, CompareOp::Gt),
        Opcode::GeF => decode_cmp_f(data, offset, CompareOp::Ge),

        // ====================================================================
        // Generic Comparison
        // ====================================================================
        Opcode::EqG => {
            let dst = decode_reg(data, offset)?;
            let a = decode_reg(data, offset)?;
            let b = decode_reg(data, offset)?;
            let protocol_id = decode_varint(data, offset)? as u32;
            Ok(Instruction::CmpG {
                eq: true,
                dst,
                a,
                b,
                protocol_id,
            })
        }
        Opcode::CmpG => {
            let dst = decode_reg(data, offset)?;
            let a = decode_reg(data, offset)?;
            let b = decode_reg(data, offset)?;
            let protocol_id = decode_varint(data, offset)? as u32;
            Ok(Instruction::CmpG {
                eq: false,
                dst,
                a,
                b,
                protocol_id,
            })
        }
        Opcode::EqRef => {
            // Reference equality - decode as CmpI with Eq op
            let dst = decode_reg(data, offset)?;
            let a = decode_reg(data, offset)?;
            let b = decode_reg(data, offset)?;
            Ok(Instruction::CmpI {
                op: CompareOp::Eq,
                dst,
                a,
                b,
            })
        }

        Opcode::CmpExtended => {
            let sub_byte = decode_u8(data, offset)?;
            let sub_op =
                CmpSubOpcode::from_byte(sub_byte).ok_or(VbcError::InvalidOpcode(sub_byte))?;
            let dst = decode_reg(data, offset)?;
            let a = decode_reg(data, offset)?;
            let b = decode_reg(data, offset)?;
            Ok(Instruction::CmpU { sub_op, dst, a, b })
        }

        // ====================================================================
        // Logic Operations
        // ====================================================================
        Opcode::And | Opcode::Or | Opcode::Xor => {
            // These are boolean logic, treat as bitwise for now
            let op = match opcode {
                Opcode::And => BitwiseOp::And,
                Opcode::Or => BitwiseOp::Or,
                Opcode::Xor => BitwiseOp::Xor,
                _ => unreachable!(),
            };
            decode_bitwise(data, offset, op)
        }

        // ====================================================================
        // Control Flow
        // ====================================================================
        Opcode::Jmp => {
            let offset_val = decode_branch_offset(data, offset)?;
            Ok(Instruction::Jmp { offset: offset_val })
        }

        Opcode::JmpIf => {
            let cond = decode_reg(data, offset)?;
            let offset_val = decode_branch_offset(data, offset)?;
            Ok(Instruction::JmpIf {
                cond,
                offset: offset_val,
            })
        }

        Opcode::JmpNot => {
            let cond = decode_reg(data, offset)?;
            let offset_val = decode_branch_offset(data, offset)?;
            Ok(Instruction::JmpNot {
                cond,
                offset: offset_val,
            })
        }

        Opcode::JmpEq => decode_jmp_cmp(data, offset, CompareOp::Eq),
        Opcode::JmpNe => decode_jmp_cmp(data, offset, CompareOp::Ne),
        Opcode::JmpLt => decode_jmp_cmp(data, offset, CompareOp::Lt),
        Opcode::JmpLe => decode_jmp_cmp(data, offset, CompareOp::Le),
        Opcode::JmpGt => decode_jmp_cmp(data, offset, CompareOp::Gt),
        Opcode::JmpGe => decode_jmp_cmp(data, offset, CompareOp::Ge),

        Opcode::Ret => {
            let value = decode_reg(data, offset)?;
            Ok(Instruction::Ret { value })
        }

        Opcode::RetV => Ok(Instruction::RetV),

        Opcode::Call => {
            let dst = decode_reg(data, offset)?;
            let func_id = decode_call_target(data, offset)?;
            let args = decode_reg_range(data, offset)?;
            Ok(Instruction::Call { dst, func_id, args })
        }

        Opcode::TailCall => {
            let func_id = decode_call_target(data, offset)?;
            let args = decode_reg_range(data, offset)?;
            Ok(Instruction::TailCall { func_id, args })
        }

        Opcode::CallM => {
            let dst = decode_reg(data, offset)?;
            let receiver = decode_reg(data, offset)?;
            let method_id = decode_call_target(data, offset)?;
            let args = decode_reg_range(data, offset)?;
            Ok(Instruction::CallM {
                dst,
                receiver,
                method_id,
                args,
            })
        }

        Opcode::CallClosure => {
            let dst = decode_reg(data, offset)?;
            let closure = decode_reg(data, offset)?;
            let args = decode_reg_range(data, offset)?;
            Ok(Instruction::CallClosure { dst, closure, args })
        }

        Opcode::NewClosure => {
            let dst = decode_reg(data, offset)?;
            let func_id = decode_call_target(data, offset)?;
            let captures = decode_reg_vec(data, offset)?;
            Ok(Instruction::NewClosure {
                owns_captures: false,
                lexical_types: Vec::new(),
                dst,
                func_id,
                captures,
                capture_types: None,
            })
        }

        // ====================================================================
        // Memory Operations
        // ====================================================================
        Opcode::New => {
            let dst = decode_reg(data, offset)?;
            let type_id = decode_varint(data, offset)? as u32;
            let field_count = decode_varint(data, offset)? as u32;
            Ok(Instruction::New {
                dst,
                type_id,
                field_count,
            })
        }

        Opcode::NewG => {
            let dst = decode_reg(data, offset)?;
            let type_id = decode_varint(data, offset)? as u32;
            let type_args = decode_reg_vec(data, offset)?;
            Ok(Instruction::NewG {
                dst,
                type_id,
                type_args,
            })
        }

        Opcode::GetF => {
            let dst = decode_reg(data, offset)?;
            let obj = decode_reg(data, offset)?;
            let field_idx = decode_field_index(data, offset)?;
            Ok(Instruction::GetF {
                dst,
                obj,
                field_idx,
            })
        }

        Opcode::SetF => {
            let obj = decode_reg(data, offset)?;
            let field_idx = decode_field_index(data, offset)?;
            let value = decode_reg(data, offset)?;
            Ok(Instruction::SetF {
                obj,
                field_idx,
                value,
            })
        }

        Opcode::GetE => {
            let dst = decode_reg(data, offset)?;
            let arr = decode_reg(data, offset)?;
            let idx = decode_reg(data, offset)?;
            Ok(Instruction::GetE { dst, arr, idx })
        }

        Opcode::SetE => {
            let arr = decode_reg(data, offset)?;
            let idx = decode_reg(data, offset)?;
            let value = decode_reg(data, offset)?;
            Ok(Instruction::SetE { arr, idx, value })
        }

        Opcode::Len => {
            let dst = decode_reg(data, offset)?;
            let arr = decode_reg(data, offset)?;
            let type_hint = if *offset < data.len() {
                let b = data[*offset];
                *offset += 1;
                b
            } else {
                0 // backward compatibility
            };
            Ok(Instruction::Len {
                dst,
                arr,
                type_hint,
            })
        }

        Opcode::NewArray => {
            // NewArray not in Instruction enum, use Raw
            Ok(Instruction::Raw {
                opcode,
                data: vec![],
            })
        }

        Opcode::NewList => {
            // Encoder for `Instruction::NewList { dst, .. }` writes
            // Wire format: opcode + dst + varint(capacity_hint).
            // capacity_hint == 0 → empty list (former NewList variant).
            // capacity_hint  > 0 → pre-allocated (former MakeList variant).
            let dst = decode_reg(data, offset)?;
            let capacity_hint = decode_varint(data, offset)? as u16;
            Ok(Instruction::NewList { dst, capacity_hint })
        }

        Opcode::ListPush => {
            let list = decode_reg(data, offset)?;
            let val = decode_reg(data, offset)?;
            Ok(Instruction::ListPush { list, val })
        }

        Opcode::ListPop => {
            let dst = decode_reg(data, offset)?;
            let list = decode_reg(data, offset)?;
            Ok(Instruction::ListPop { dst, list })
        }

        Opcode::NewMap => {
            // See NewList — encoder writes capacity_hint varint after dst.
            let dst = decode_reg(data, offset)?;
            let capacity = decode_varint(data, offset)? as u16;
            Ok(Instruction::NewMap { dst, capacity_hint: capacity })
        }

        Opcode::MapGet => {
            let dst = decode_reg(data, offset)?;
            let map = decode_reg(data, offset)?;
            let key = decode_reg(data, offset)?;
            Ok(Instruction::MapGet { dst, map, key })
        }

        Opcode::MapSet => {
            let map = decode_reg(data, offset)?;
            let key = decode_reg(data, offset)?;
            let val = decode_reg(data, offset)?;
            Ok(Instruction::MapSet { map, key, val })
        }

        Opcode::MapContains => {
            let dst = decode_reg(data, offset)?;
            let map = decode_reg(data, offset)?;
            let key = decode_reg(data, offset)?;
            Ok(Instruction::MapContains { dst, map, key })
        }

        // ====================================================================
        // CBGR Operations
        // ====================================================================
        Opcode::Ref => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::Ref { dst, src })
        }

        Opcode::RefMut => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::RefMut { dst, src })
        }

        // Typed reference splits (Pillar 1) — same operand shape as RefMut.
        Opcode::RefLocal => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::RefLocal { dst, src })
        }

        Opcode::RefObj => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::RefObj { dst, src })
        }

        Opcode::Deref => {
            let dst = decode_reg(data, offset)?;
            let ref_reg = decode_reg(data, offset)?;
            Ok(Instruction::Deref { dst, ref_reg })
        }

        Opcode::DerefMut => {
            let ref_reg = decode_reg(data, offset)?;
            let value = decode_reg(data, offset)?;
            Ok(Instruction::DerefMut { ref_reg, value })
        }

        Opcode::ChkRef => {
            let ref_reg = decode_reg(data, offset)?;
            Ok(Instruction::ChkRef { ref_reg })
        }

        Opcode::RefChecked | Opcode::RefCheckedMut => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::RefChecked { dst, src, mutable: opcode == Opcode::RefCheckedMut })
        }

        Opcode::RefUnsafe | Opcode::RefUnsafeMut => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::RefUnsafe { dst, src, mutable: opcode == Opcode::RefUnsafeMut })
        }

        Opcode::DropRef => {
            let src = decode_reg(data, offset)?;
            Ok(Instruction::DropRef { src })
        }

        Opcode::Clone => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::Clone { dst, src })
        }

        // ====================================================================
        // Generic Operations
        // ====================================================================
        Opcode::CallG => {
            let dst = decode_reg(data, offset)?;
            let func_id = decode_call_target(data, offset)?;
            // Type args are static TypeRefs (see `Instruction::CallG` doc).
            let type_arg_count = crate::mono::checked_witness_count(decode_varint(data, offset)?)
                .map_err(|error| VbcError::Deserialization(error.to_string()))?;
            let mut type_args = decode_vec_with_capacity(type_arg_count, data, *offset);
            for _ in 0..type_arg_count {
                type_args.push(decode_type_ref(data, offset)?);
            }
            let args = decode_reg_range(data, offset)?;
            Ok(Instruction::CallG {
                dst,
                func_id,
                type_args,
                args,
            })
        }

        Opcode::CallV => {
            let dst = decode_reg(data, offset)?;
            let receiver = decode_reg(data, offset)?;
            let vtable_slot = decode_call_target(data, offset)?;
            let args = decode_reg_range(data, offset)?;
            Ok(Instruction::CallV {
                dst,
                receiver,
                vtable_slot,
                args,
            })
        }

        Opcode::SizeOfG | Opcode::AlignOfG | Opcode::Instantiate => {
            // These opcodes are never emitted by the current codegen
            // (size_of/align_of resolve at compile time).  The old arm
            // returned `Raw { data: vec![] }` WITHOUT consuming any
            // operand bytes — a silent stream desync for any body that
            // did carry them.  Fail loudly instead: structural
            // consumers (mono specializer, merger L1 re-encode,
            // archive body import) treat a decode error as
            // "leave this body untransformed", which is safe; a silent
            // desync is not.
            Err(VbcError::Deserialization(format!(
                "decode_instruction: opcode {:?} has no canonical wire decoding (never emitted); refusing to guess",
                opcode
            )))
        }

        // ====================================================================
        // Pattern Matching
        // ====================================================================
        Opcode::IsVar => {
            let dst = decode_reg(data, offset)?;
            let value = decode_reg(data, offset)?;
            let tag = decode_varint(data, offset)? as u32;
            Ok(Instruction::IsVar { dst, value, tag })
        }

        Opcode::IsType => {
            let dst = decode_reg(data, offset)?;
            let value = decode_reg(data, offset)?;
            let type_id = decode_varint(data, offset)? as u32;
            Ok(Instruction::IsType {
                dst,
                value,
                type_id,
            })
        }

        Opcode::AsVar => {
            let dst = decode_reg(data, offset)?;
            let value = decode_reg(data, offset)?;
            let tag = decode_varint(data, offset)? as u32;
            Ok(Instruction::AsVar { dst, value, tag })
        }

        Opcode::Unpack => {
            let dst_start = decode_reg(data, offset)?;
            let tuple = decode_reg(data, offset)?;
            let count = decode_u8(data, offset)?;
            Ok(Instruction::Unpack {
                dst_start,
                tuple,
                count,
            })
        }

        Opcode::Pack => {
            let dst = decode_reg(data, offset)?;
            let src_start = decode_reg(data, offset)?;
            let count = decode_u8(data, offset)?;
            Ok(Instruction::Pack {
                dst,
                src_start,
                count,
            })
        }

        Opcode::Switch => {
            let value = decode_reg(data, offset)?;
            let mut cases = vec![];
            let default_offset = decode_switch_table(data, offset, &mut 0, |key, delta| {
                cases.push((key, delta));
            })?;
            Ok(Instruction::Switch {
                value,
                default_offset,
                cases,
            })
        }

        Opcode::MatchGuard => Ok(Instruction::Raw {
            opcode,
            data: vec![],
        }),

        // ====================================================================
        // Generator Operations: decoding for GenCreate/GenNext/GenHasNext/Yield opcodes.
        // ====================================================================
        Opcode::GenCreate => {
            let dst = decode_reg(data, offset)?;
            let func_id = decode_call_target(data, offset)?;
            let args = decode_reg_range(data, offset)?;
            Ok(Instruction::GenCreate { dst, func_id, args })
        }

        Opcode::GenNext => {
            let dst = decode_reg(data, offset)?;
            let generator = decode_reg(data, offset)?;
            Ok(Instruction::GenNext { dst, generator })
        }

        Opcode::GenHasNext => {
            let dst = decode_reg(data, offset)?;
            let generator = decode_reg(data, offset)?;
            Ok(Instruction::GenHasNext { dst, generator })
        }

        // ====================================================================
        // Async Operations
        // ====================================================================
        Opcode::Spawn => {
            let dst = decode_reg(data, offset)?;
            let func_id = decode_spawn_target(data, offset)?;
            let args = decode_reg_range(data, offset)?;
            Ok(Instruction::Spawn { dst, func_id, lexical_types: Vec::new(), args })
        }

        Opcode::Await => {
            let dst = decode_reg(data, offset)?;
            let task = decode_reg(data, offset)?;
            Ok(Instruction::Await { dst, task })
        }

        Opcode::Yield => {
            let value = decode_reg(data, offset)?;
            Ok(Instruction::Yield { value })
        }

        Opcode::AsyncYield => Ok(Instruction::AsyncYield),

        Opcode::Select => {
            let dst = decode_reg(data, offset)?;
            let futures = decode_reg_vec(data, offset)?;
            let handler_count = decode_varint(data, offset)? as usize;
            let mut handlers = decode_vec_with_capacity(handler_count, data, *offset);
            for _ in 0..handler_count {
                handlers.push(decode_branch_offset(data, offset)?);
            }
            Ok(Instruction::Select {
                dst,
                futures,
                handlers,
            })
        }

        Opcode::Join => {
            // Map to Raw for now
            Ok(Instruction::Raw {
                opcode,
                data: vec![],
            })
        }

        // ====================================================================
        // Autodiff Operations
        // ====================================================================
        Opcode::GradBegin => {
            let scope_id = decode_varint(data, offset)? as u32;
            let mode_byte = decode_u8(data, offset)?;
            let mode = match mode_byte {
                0 => GradMode::Reverse,
                1 => GradMode::Forward,
                _ => GradMode::Auto,
            };
            let wrt = decode_reg_vec(data, offset)?;
            Ok(Instruction::GradBegin {
                scope_id,
                mode,
                wrt,
            })
        }

        Opcode::GradEnd => {
            let scope_id = decode_varint(data, offset)? as u32;
            let output = decode_reg(data, offset)?;
            let grad_out = decode_reg(data, offset)?;
            let grad_regs = decode_reg_vec(data, offset)?;
            Ok(Instruction::GradEnd {
                scope_id,
                output,
                grad_out,
                grad_regs,
            })
        }

        Opcode::GradCheckpoint => {
            let id = decode_varint(data, offset)? as u32;
            let tensors = decode_reg_vec(data, offset)?;
            Ok(Instruction::GradCheckpoint { id, tensors })
        }

        Opcode::GradAccumulate => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::GradAccumulate { dst, src })
        }

        Opcode::GradStop => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::GradStop { dst, src })
        }

        // ====================================================================
        // Context Operations
        // ====================================================================
        Opcode::CtxGet => {
            let dst = decode_reg(data, offset)?;
            let ctx_type = decode_context_key(data, offset)?;
            Ok(Instruction::CtxGet { dst, ctx_type })
        }

        Opcode::CtxProvide => {
            let ctx_type = decode_context_key(data, offset)?;
            let value = decode_reg(data, offset)?;
            let body_offset = decode_context_offset(data, offset)?;
            Ok(Instruction::CtxProvide {
                ctx_type,
                value,
                body_offset,
            })
        }

        Opcode::CtxEnd => Ok(Instruction::CtxEnd),

        // ====================================================================
        // Debug/Verify Operations
        // ====================================================================
        Opcode::Spec => {
            let reg = decode_reg(data, offset)?;
            let expected_type = decode_varint(data, offset)? as u32;
            Ok(Instruction::Spec { reg, expected_type })
        }

        Opcode::Guard => {
            let reg = decode_reg(data, offset)?;
            let expected_type = decode_varint(data, offset)? as u32;
            let deopt_offset = decode_branch_offset(data, offset)?;
            Ok(Instruction::Guard {
                reg,
                expected_type,
                deopt_offset,
            })
        }

        Opcode::Assert => {
            let cond = decode_reg(data, offset)?;
            let message_id = decode_varint(data, offset)? as u32;
            Ok(Instruction::Assert { cond, message_id })
        }

        Opcode::Panic => {
            let message_id = decode_varint(data, offset)? as u32;
            Ok(Instruction::Panic { message_id })
        }

        Opcode::Unreachable => Ok(Instruction::Unreachable),

        Opcode::Requires | Opcode::Ensures | Opcode::Invariant => Ok(Instruction::Raw {
            opcode,
            data: vec![],
        }),

        // ====================================================================
        // Tensor Operations
        // ====================================================================
        // Phase 4: decoder arms for the ten legacy top-level Tensor*
        // opcodes were deleted along with their Opcode bytes (0xF0-0xF7,
        // 0xFE, 0xFF).  Decoded bytecode flows through TensorExtended.

        Opcode::TensorExtended => {
            let sub_opcode_byte = decode_u8(data, offset)?;
            if sub_opcode_byte == crate::instruction::RETIRED_TENSOR_SUM_SUB_OP {
                return Err(VbcError::InvalidInstructionEncoding {
                    offset: *offset - 1,
                    reason: "retired tensor SUM operation. Recompile with TENSOR_REDUCE_ALL and TENSOR_GET_SCALAR".into(),
                });
            }
            let sub_opcode = TensorSubOpcode::from_byte(sub_opcode_byte);

            // Self-describing wire format: encoder writes
            // `varint(operand_byte_count) + operand_bytes` after the
            // sub_op byte.  Reading the length first makes sequential
            // decoding immune to registry-driven arity drift
            // (TENSOR_UNOP and TENSOR_SIGMOID share sub_op
            // UnopFromArgs but with different param_counts; same for
            // 7 other shared sub_ops — any single-arity table goes
            // out of sync the moment the registry adds an entry).
            //
            // Registry-driven dispatch is now used only by the
            // structured `Instruction::Tensor*` arms below (Pool,
            // Argmin, Solve, BatchNorm, SVD, …) which still encode
            // their own per-sub-op operand layouts without a length
            // prefix.  Those arms are dead code at the codegen level
            // (verified across `crates/verum_vbc/src/codegen/`) but
            // are preserved for backwards compatibility with archives
            // produced by tooling that may exercise them directly.
            // Carrier gate = registry-DERIVED sub-op set (T0219:
            // single source, no drift) UNION the legacy hand table
            // (still covers InlineSequence-routed sub-ops that do
            // not appear as registry strategies).
            if sub_opcode_byte == crate::instruction::TENSOR_EXT_ESCAPE_SUB_OP
                || crate::intrinsics::registry::tensor_carrier_sub_ops().contains(&sub_opcode_byte)
                || registry_driven_tensor_arity(sub_opcode_byte).is_some()
            {
                let operands = decode_bytes(data, offset)?;
                match sub_opcode {
                    Some(TensorSubOpcode::StorageGeometry) => {
                        decode_tensor_geometry_operands(&operands)?;
                    }
                    Some(TensorSubOpcode::ReduceFromArgs) => {
                        crate::encoding::decode_tensor_reduction_operands(&operands, &mut 0)?;
                    }
                    Some(TensorSubOpcode::GetElementFromArgs) => {
                        crate::encoding::decode_tensor_scalar_operands(&operands, &mut 0)?;
                    }
                    Some(TensorSubOpcode::Arange | TensorSubOpcode::Linspace) => {
                        crate::encoding::decode_tensor_range_operands(&operands, &mut 0)?;
                    }
                    Some(op) if let Some(layout) = crate::encoding::RdmaLayout::tensor(op) => {
                        layout.decode(&operands, &mut 0)?;
                    }
                    _ => {}
                }
                if sub_opcode_byte == crate::instruction::TENSOR_EXT_ESCAPE_SUB_OP
                    && let Some(&extended) = operands.first()
                {
                    let mut operand_offset = 1;
                    if let Some(decoded) = decode_escaped_tensor_ext_instruction(
                        extended,
                        &operands,
                        &mut operand_offset,
                    ) {
                        let decoded = decoded?;
                        if operand_offset != operands.len() {
                            return Err(VbcError::InvalidInstructionEncoding {
                                offset: *offset,
                                reason: "escaped tensor-extended instruction has trailing operands"
                                    .into(),
                            });
                        }
                        return Ok(decoded);
                    }
                }
                return Ok(Instruction::TensorExtended {
                    sub_op: sub_opcode_byte,
                    operands,
                });
            }

            match sub_opcode {
                Some(TensorSubOpcode::Pool) => {
                    // Pool sub-opcode: decode pool-specific operands
                    let op_byte = decode_u8(data, offset)?;
                    let op = TensorPoolOp::from_byte(op_byte);
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let kernel_size_len = decode_varint(data, offset)? as usize;
                    let mut kernel_size = decode_vec_with_capacity(kernel_size_len, data, *offset);
                    for _ in 0..kernel_size_len {
                        kernel_size.push(decode_u8(data, offset)?);
                    }
                    let stride_len = decode_varint(data, offset)? as usize;
                    let mut stride = decode_vec_with_capacity(stride_len, data, *offset);
                    for _ in 0..stride_len {
                        stride.push(decode_u8(data, offset)?);
                    }
                    let padding_len = decode_varint(data, offset)? as usize;
                    let mut padding = decode_vec_with_capacity(padding_len, data, *offset);
                    for _ in 0..padding_len {
                        padding.push(decode_u8(data, offset)?);
                    }
                    Ok(Instruction::TensorPool {
                        op,
                        dst,
                        src,
                        kernel_size,
                        stride,
                        padding,
                    })
                }
                // Register-based tensor ops emitted via
                // `emit_intrinsic_tensor_extended` — operands packed as
                // `[dst:1-2b][arg0:1-2b][arg1:1-2b]…` variable-width.
                // The decoder reads exactly N register-encoded operands
                // (1 dst + arity args) per the intrinsic registry's
                // `param_count`.  Pre-fix this match covered ~12
                // sub-ops; uncovered sub-ops fell through to the
                // wildcard `Err(InvalidOpcode)` and broke sequential
                // decode for any module emitting them (Split, OneHot,
                // Repeat, Tanh, …).
                //
                // The full set comes from
                // `crates/verum_vbc/src/intrinsics/registry.rs` —
                // every `Intrinsic` whose strategy is
                // `InlineSequence(InlineSequenceId::Tensor*)` (which
                // maps to `emit_intrinsic_tensor_extended`) lands
                // here.  When a new sub-op is added to the registry
                // with an `InlineSequence` tensor strategy, ITS arity
                // MUST be added here too — otherwise the linker round
                // trip surfaces it as `InvalidOpcode`.
                Some(TensorSubOpcode::NewFromArgs)
                | Some(TensorSubOpcode::FillFromArgs)
                | Some(TensorSubOpcode::FromSliceArgs)
                | Some(TensorSubOpcode::BinopFromArgs)
                | Some(TensorSubOpcode::UnopFromArgs)
                | Some(TensorSubOpcode::MatmulFromArgs)
                | Some(TensorSubOpcode::ReduceFromArgs)
                | Some(TensorSubOpcode::ReshapeFromArgs)
                | Some(TensorSubOpcode::TransposeFromArgs)
                | Some(TensorSubOpcode::SliceFromArgs)
                | Some(TensorSubOpcode::GetElementFromArgs)
                | Some(TensorSubOpcode::IndexValue)
                | Some(TensorSubOpcode::SetElementFromArgs)
                | Some(TensorSubOpcode::OneHot)
                | Some(TensorSubOpcode::Split)
                | Some(TensorSubOpcode::SplitAt)
                | Some(TensorSubOpcode::Bincount)
                | Some(TensorSubOpcode::Tanh)
                | Some(TensorSubOpcode::Repeat)
                | Some(TensorSubOpcode::ToDevice)
                | Some(TensorSubOpcode::Diag)
                | Some(TensorSubOpcode::Expm)
                | Some(TensorSubOpcode::Inverse)
                | Some(TensorSubOpcode::Tril)
                | Some(TensorSubOpcode::Triu)
                | Some(TensorSubOpcode::Uniform)
                | Some(TensorSubOpcode::Contiguous)
                | Some(TensorSubOpcode::Unsqueeze)
                | Some(TensorSubOpcode::IsTraining)
                | Some(TensorSubOpcode::LeakyRelu)
                | Some(TensorSubOpcode::GatherNd)
                | Some(TensorSubOpcode::GetScalar)
                | Some(TensorSubOpcode::SetScalar)
                | Some(TensorSubOpcode::MaskedSelect)
                | Some(TensorSubOpcode::Nonzero)
                | Some(TensorSubOpcode::ArangeUsize)
                | Some(TensorSubOpcode::ComplexMul)
                | Some(TensorSubOpcode::ComplexPow)
                | Some(TensorSubOpcode::Rfft)
                | Some(TensorSubOpcode::Irfft)
                | Some(TensorSubOpcode::FromArray)
                | Some(TensorSubOpcode::RegexFindAll)
                | Some(TensorSubOpcode::RegexIsMatch)
                | Some(TensorSubOpcode::RegexReplaceAll)
                | Some(TensorSubOpcode::RegexSplit)
                | Some(TensorSubOpcode::SsmScan)
                | Some(TensorSubOpcode::BatchNorm) => {
                    let param_count = match sub_opcode.unwrap() {
                        // Original 12 — kept verbatim for clarity.
                        TensorSubOpcode::NewFromArgs => 3,        // dst, shape, dtype
                        TensorSubOpcode::FillFromArgs => 4,       // dst, shape, value, dtype
                        TensorSubOpcode::FromSliceArgs => 4,      // dst, data, shape, dtype
                        TensorSubOpcode::BinopFromArgs => 4,      // dst, a, b, op
                        TensorSubOpcode::UnopFromArgs => 3,       // dst, src, op
                        TensorSubOpcode::MatmulFromArgs => 3,     // dst, a, b
                        TensorSubOpcode::ReduceFromArgs => 4,     // dst, src, op, axis
                        TensorSubOpcode::ReshapeFromArgs => 3,    // dst, src, shape
                        TensorSubOpcode::TransposeFromArgs => 2,  // dst, src
                        TensorSubOpcode::SliceFromArgs => 3,      // dst, src, ranges
                        TensorSubOpcode::GetElementFromArgs | TensorSubOpcode::IndexValue => 3,
                        TensorSubOpcode::SetElementFromArgs => 4, // dst, src, index, value
                        // Added — registry param_count + 1 (dst).
                        TensorSubOpcode::OneHot => 4,             // dst, indices, num_classes, dtype
                        TensorSubOpcode::Split => 4,              // dst, tensor, chunks, axis
                        TensorSubOpcode::SplitAt => 4,            // dst, tensor, indices, axis
                        TensorSubOpcode::Bincount => 3,           // dst, tensor, weights
                        TensorSubOpcode::Tanh => 2,               // dst, tensor
                        TensorSubOpcode::Repeat => 3,             // dst, tensor, repeats
                        TensorSubOpcode::ToDevice => 3,           // dst, tensor, device
                        TensorSubOpcode::Diag => 2,               // dst, tensor
                        TensorSubOpcode::Expm => 2,               // dst, tensor
                        TensorSubOpcode::Inverse => 2,            // dst, tensor
                        TensorSubOpcode::Tril => 2,               // dst, tensor
                        TensorSubOpcode::Triu => 2,               // dst, tensor
                        TensorSubOpcode::Uniform => 4,            // dst, shape, low, high
                        TensorSubOpcode::Contiguous => 2,         // dst, tensor
                        TensorSubOpcode::Unsqueeze => 3,          // dst, tensor, axis
                        TensorSubOpcode::IsTraining => 1,         // dst
                        TensorSubOpcode::LeakyRelu => 3,          // dst, tensor, negative_slope
                        TensorSubOpcode::GatherNd => 3,           // dst, tensor, indices
                        TensorSubOpcode::GetScalar => 3,          // dst, tensor, index
                        TensorSubOpcode::SetScalar => 4,          // dst, tensor, index, value
                        TensorSubOpcode::MaskedSelect => 3,       // dst, tensor, mask
                        TensorSubOpcode::Nonzero => 2,            // dst, tensor
                        TensorSubOpcode::ArangeUsize => 4,        // dst, start, end, step
                        TensorSubOpcode::ComplexMul => 3,         // dst, a, b
                        TensorSubOpcode::ComplexPow => 3,         // dst, base, exponent
                        TensorSubOpcode::Rfft => 3,               // dst, tensor, n
                        TensorSubOpcode::Irfft => 3,              // dst, tensor, n
                        TensorSubOpcode::FromArray => 2,          // dst, array
                        TensorSubOpcode::RegexFindAll => 3,       // dst, pattern, text
                        TensorSubOpcode::RegexIsMatch => 3,       // dst, pattern, text
                        TensorSubOpcode::RegexReplaceAll => 4,    // dst, pattern, text, replacement
                        TensorSubOpcode::RegexSplit => 3,         // dst, pattern, text
                        TensorSubOpcode::SsmScan => 5,            // dst, tensor, A, B, C
                        TensorSubOpcode::BatchNorm => 6,          // dst, tensor, mean, var, weight, bias
                        _ => 0,
                    };
                    let mut operands = Vec::new();
                    for _ in 0..param_count {
                        let b = decode_u8(data, offset)?;
                        if b & 0x80 != 0 {
                            let lo = decode_u8(data, offset)?;
                            operands.push(b);
                            operands.push(lo);
                        } else {
                            operands.push(b);
                        }
                    }
                    Ok(Instruction::TensorExtended {
                        sub_op: sub_opcode_byte,
                        operands,
                    })
                }
                Some(TensorSubOpcode::Argmin) => {
                    // Argmin: dst, src, axis, keepdim
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let axis = decode_u8(data, offset)? as i8;
                    let keepdim = decode_u8(data, offset)? != 0;
                    Ok(Instruction::TensorArgmin {
                        dst,
                        src,
                        axis,
                        keepdim,
                    })
                }
                Some(TensorSubOpcode::Solve) => {
                    // Solve: dst, a, b
                    let dst = decode_reg(data, offset)?;
                    let a = decode_reg(data, offset)?;
                    let b = decode_reg(data, offset)?;
                    Ok(Instruction::TensorSolve { dst, a, b })
                }
                Some(TensorSubOpcode::Gather) => {
                    // Gather: dst, src, index, axis
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let index = decode_reg(data, offset)?;
                    let axis = decode_u8(data, offset)? as i8;
                    Ok(Instruction::TensorGather {
                        dst,
                        src,
                        index,
                        axis,
                    })
                }
                Some(TensorSubOpcode::Permute) => {
                    // Permute: dst, src, axes
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let axes_len = decode_varint(data, offset)? as usize;
                    let mut axes = decode_vec_with_capacity(axes_len, data, *offset);
                    for _ in 0..axes_len {
                        axes.push(decode_u8(data, offset)?);
                    }
                    Ok(Instruction::TensorPermute { dst, src, axes })
                }
                Some(TensorSubOpcode::QR) => {
                    // QR: q, r, src, mode
                    let q = decode_reg(data, offset)?;
                    let r = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let mode = decode_u8(data, offset)?;
                    Ok(Instruction::TensorQR { q, r, src, mode })
                }
                Some(TensorSubOpcode::SVD) => {
                    // SVD: u, s, vh, src, full_matrices, compute_uv
                    let u = decode_reg(data, offset)?;
                    let s = decode_reg(data, offset)?;
                    let vh = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let full_matrices = decode_u8(data, offset)? != 0;
                    let compute_uv = decode_u8(data, offset)? != 0;
                    Ok(Instruction::TensorSVD {
                        u,
                        s,
                        vh,
                        src,
                        full_matrices,
                        compute_uv,
                    })
                }
                Some(TensorSubOpcode::LU) => {
                    // LU: p, l, u, src
                    let p = decode_reg(data, offset)?;
                    let l = decode_reg(data, offset)?;
                    let u = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    Ok(Instruction::TensorLU { p, l, u, src })
                }
                Some(TensorSubOpcode::Eig) => {
                    // Eig: eigenvalues, eigenvectors, src, compute_v
                    let eigenvalues = decode_reg(data, offset)?;
                    let eigenvectors = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let compute_v = decode_u8(data, offset)? != 0;
                    Ok(Instruction::TensorEig {
                        eigenvalues,
                        eigenvectors,
                        src,
                        compute_v,
                    })
                }
                Some(TensorSubOpcode::EigSymmetric) => {
                    // EigSymmetric: eigenvalues, eigenvectors, src, upper
                    let eigenvalues = decode_reg(data, offset)?;
                    let eigenvectors = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let upper = decode_u8(data, offset)? != 0;
                    Ok(Instruction::TensorEigSymmetric {
                        eigenvalues,
                        eigenvectors,
                        src,
                        upper,
                    })
                }
                Some(TensorSubOpcode::Lstsq) => {
                    // Lstsq: x, residuals, rank, s, a, b, rcond
                    let x = decode_reg(data, offset)?;
                    let residuals = decode_reg(data, offset)?;
                    let rank_reg = decode_reg(data, offset)?;
                    let s = decode_reg(data, offset)?;
                    let a = decode_reg(data, offset)?;
                    let b = decode_reg(data, offset)?;
                    let rcond = decode_f64(data, offset)?;
                    Ok(Instruction::TensorLstsq {
                        x,
                        residuals,
                        rank: rank_reg,
                        s,
                        a,
                        b,
                        rcond,
                    })
                }
                Some(TensorSubOpcode::Det) => {
                    // Det: dst, src
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    Ok(Instruction::TensorDet { dst, src })
                }
                Some(TensorSubOpcode::Trace) => {
                    // Trace: dst, src
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    Ok(Instruction::TensorTrace { dst, src })
                }
                Some(TensorSubOpcode::Norm) => {
                    // Norm: dst, src, ord
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let ord = decode_u8(data, offset)? as i8;
                    Ok(Instruction::TensorNorm { dst, src, ord })
                }

                // Tensor creation operations
                Some(TensorSubOpcode::Arange) => {
                    let dst = decode_reg(data, offset)?;
                    let start = decode_reg(data, offset)?;
                    let end = decode_reg(data, offset)?;
                    let step = decode_reg(data, offset)?;
                    let dtype = TensorDType::from_byte(decode_u8(data, offset)?);
                    Ok(Instruction::TensorArange {
                        dst,
                        start,
                        end,
                        step,
                        dtype,
                    })
                }
                Some(TensorSubOpcode::Linspace) => {
                    let dst = decode_reg(data, offset)?;
                    let start = decode_reg(data, offset)?;
                    let end = decode_reg(data, offset)?;
                    let num = decode_reg(data, offset)?;
                    let dtype = TensorDType::from_byte(decode_u8(data, offset)?);
                    Ok(Instruction::TensorLinspace {
                        dst,
                        start,
                        end,
                        num,
                        dtype,
                    })
                }
                Some(TensorSubOpcode::Rand) => {
                    let dst = decode_reg(data, offset)?;
                    let shape = decode_reg_vec(data, offset)?;
                    let dtype = TensorDType::from_byte(decode_u8(data, offset)?);
                    Ok(Instruction::TensorRand { dst, shape, dtype })
                }
                Some(TensorSubOpcode::Clone) => {
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    Ok(Instruction::TensorClone { dst, src })
                }
                Some(TensorSubOpcode::Identity) => {
                    let dst = decode_reg(data, offset)?;
                    let size = decode_reg(data, offset)?;
                    let dtype = TensorDType::from_byte(decode_u8(data, offset)?);
                    Ok(Instruction::TensorIdentity { dst, size, dtype })
                }

                // Tensor manipulation operations
                Some(TensorSubOpcode::Index) => {
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let indices = decode_reg(data, offset)?;
                    let axis = decode_u8(data, offset)?;
                    Ok(Instruction::TensorIndex {
                        dst,
                        src,
                        indices,
                        axis,
                    })
                }
                Some(TensorSubOpcode::Concat) => {
                    let dst = decode_reg(data, offset)?;
                    let tensors = decode_reg_vec(data, offset)?;
                    let axis = decode_u8(data, offset)?;
                    Ok(Instruction::TensorConcat { dst, tensors, axis })
                }
                Some(TensorSubOpcode::Stack) => {
                    let dst = decode_reg(data, offset)?;
                    let tensors = decode_reg_vec(data, offset)?;
                    let axis = decode_u8(data, offset)?;
                    Ok(Instruction::TensorStack { dst, tensors, axis })
                }
                Some(TensorSubOpcode::BroadcastToShape) => {
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let shape = decode_reg_vec(data, offset)?;
                    Ok(Instruction::TensorBroadcast { dst, src, shape })
                }
                Some(TensorSubOpcode::Squeeze) => {
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let axes_len = decode_varint(data, offset)? as usize;
                    let mut axes = decode_vec_with_capacity(axes_len, data, *offset);
                    for _ in 0..axes_len {
                        axes.push(decode_u8(data, offset)?);
                    }
                    Ok(Instruction::TensorSqueeze { dst, src, axes })
                }

                // Element-wise operations
                Some(TensorSubOpcode::Cmp) => {
                    let op = CompareOp::from_byte(decode_u8(data, offset)?);
                    let dst = decode_reg(data, offset)?;
                    let a = decode_reg(data, offset)?;
                    let b = decode_reg(data, offset)?;
                    Ok(Instruction::TensorCmp { op, dst, a, b })
                }
                Some(TensorSubOpcode::Where) => {
                    let dst = decode_reg(data, offset)?;
                    let cond = decode_reg(data, offset)?;
                    let x = decode_reg(data, offset)?;
                    let y = decode_reg(data, offset)?;
                    Ok(Instruction::TensorWhere { dst, cond, x, y })
                }
                Some(TensorSubOpcode::Clamp) => {
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let min = decode_reg(data, offset)?;
                    let max = decode_reg(data, offset)?;
                    Ok(Instruction::TensorClamp { dst, src, min, max })
                }
                Some(TensorSubOpcode::Cast) => {
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let dtype = TensorDType::from_byte(decode_u8(data, offset)?);
                    Ok(Instruction::TensorCast { dst, src, dtype })
                }
                Some(TensorSubOpcode::MaskedFill) => {
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let mask = decode_reg(data, offset)?;
                    let value = decode_reg(data, offset)?;
                    Ok(Instruction::TensorMaskedFill {
                        dst,
                        src,
                        mask,
                        value,
                    })
                }
                Some(TensorSubOpcode::Lerp) => {
                    let dst = decode_reg(data, offset)?;
                    let a = decode_reg(data, offset)?;
                    let b = decode_reg(data, offset)?;
                    let t = decode_reg(data, offset)?;
                    Ok(Instruction::TensorLerp { dst, a, b, t })
                }

                // Computation operations
                Some(TensorSubOpcode::Dot) => {
                    let dst = decode_reg(data, offset)?;
                    let a = decode_reg(data, offset)?;
                    let b = decode_reg(data, offset)?;
                    let axes_a_len = decode_varint(data, offset)? as usize;
                    let mut axes_a = decode_vec_with_capacity(axes_a_len, data, *offset);
                    for _ in 0..axes_a_len {
                        axes_a.push(decode_u8(data, offset)?);
                    }
                    let axes_b_len = decode_varint(data, offset)? as usize;
                    let mut axes_b = decode_vec_with_capacity(axes_b_len, data, *offset);
                    for _ in 0..axes_b_len {
                        axes_b.push(decode_u8(data, offset)?);
                    }
                    Ok(Instruction::TensorDot {
                        dst,
                        a,
                        b,
                        axes_a,
                        axes_b,
                    })
                }
                Some(TensorSubOpcode::Conv) => {
                    let dst = decode_reg(data, offset)?;
                    let input = decode_reg(data, offset)?;
                    let kernel = decode_reg(data, offset)?;
                    let bias = decode_optional_reg(data, offset)?;
                    let stride_len = decode_varint(data, offset)? as usize;
                    let mut stride = decode_vec_with_capacity(stride_len, data, *offset);
                    for _ in 0..stride_len {
                        stride.push(decode_u8(data, offset)?);
                    }
                    let padding_len = decode_varint(data, offset)? as usize;
                    let mut padding = decode_vec_with_capacity(padding_len, data, *offset);
                    for _ in 0..padding_len {
                        padding.push(decode_u8(data, offset)?);
                    }
                    let dilation_len = decode_varint(data, offset)? as usize;
                    let mut dilation = decode_vec_with_capacity(dilation_len, data, *offset);
                    for _ in 0..dilation_len {
                        dilation.push(decode_u8(data, offset)?);
                    }
                    let groups = decode_varint(data, offset)? as u8;
                    Ok(Instruction::TensorConv {
                        dst,
                        input,
                        kernel,
                        bias,
                        stride,
                        padding,
                        dilation,
                        groups,
                    })
                }
                Some(TensorSubOpcode::BatchMatmul) => {
                    let dst = decode_reg(data, offset)?;
                    let a = decode_reg(data, offset)?;
                    let b = decode_reg(data, offset)?;
                    Ok(Instruction::TensorBatchMatmul { dst, a, b })
                }
                Some(TensorSubOpcode::Einsum) => {
                    let dst = decode_reg(data, offset)?;
                    let inputs = decode_reg_vec(data, offset)?;
                    let equation_id = decode_varint(data, offset)? as u32;
                    Ok(Instruction::TensorEinsum {
                        dst,
                        inputs,
                        equation_id,
                    })
                }
                Some(TensorSubOpcode::Outer) => {
                    let dst = decode_reg(data, offset)?;
                    let a = decode_reg(data, offset)?;
                    let b = decode_reg(data, offset)?;
                    Ok(Instruction::TensorOuter { dst, a, b })
                }

                // Linear algebra operations (moved from old opcodes)
                Some(TensorSubOpcode::TriSolve) => {
                    let dst = decode_reg(data, offset)?;
                    let a = decode_reg(data, offset)?;
                    let b = decode_reg(data, offset)?;
                    let upper = decode_u8(data, offset)? != 0;
                    Ok(Instruction::TensorTriSolve { dst, a, b, upper })
                }
                Some(TensorSubOpcode::Cholesky) => {
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let upper = decode_u8(data, offset)? != 0;
                    Ok(Instruction::TensorCholesky { dst, src, upper })
                }

                // Statistics operations (moved from old opcodes)
                Some(TensorSubOpcode::Argmax) => {
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let axis = decode_u8(data, offset)? as i8;
                    let keepdim = decode_u8(data, offset)? != 0;
                    Ok(Instruction::TensorArgmax {
                        dst,
                        src,
                        axis,
                        keepdim,
                    })
                }
                Some(TensorSubOpcode::Topk) => {
                    let values = decode_reg(data, offset)?;
                    let indices = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let k = decode_reg(data, offset)?;
                    let axis = decode_u8(data, offset)? as i8;
                    let largest = decode_u8(data, offset)? != 0;
                    Ok(Instruction::TensorTopk {
                        values,
                        indices,
                        src,
                        k,
                        axis,
                        largest,
                    })
                }
                Some(TensorSubOpcode::Cumulative) => {
                    let op_byte = decode_u8(data, offset)?;
                    let op = TensorCumulativeOp::from_byte(op_byte);
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let axis = decode_u8(data, offset)? as i8;
                    Ok(Instruction::TensorCumulative { op, dst, src, axis })
                }

                // Neural network operations (moved from old opcodes)
                Some(TensorSubOpcode::Softmax) => {
                    let dst = decode_reg(data, offset)?;
                    let src = decode_reg(data, offset)?;
                    let axis = decode_u8(data, offset)? as i8;
                    Ok(Instruction::TensorSoftmax { dst, src, axis })
                }
                Some(TensorSubOpcode::LayerNorm) => {
                    let dst = decode_reg(data, offset)?;
                    let input = decode_reg(data, offset)?;
                    let gamma = decode_optional_reg(data, offset)?;
                    let beta = decode_optional_reg(data, offset)?;
                    let normalized_shape = decode_varint(data, offset)? as u32;
                    let eps = decode_f32(data, offset)?;
                    Ok(Instruction::TensorLayerNorm {
                        dst,
                        input,
                        gamma,
                        beta,
                        normalized_shape,
                        eps,
                    })
                }
                // BatchNorm — disabled structured decoder arm.
                //
                // The structured `Instruction::TensorBatchNorm` IR
                // variant is never emitted by codegen (verified across
                // `crates/verum_vbc/src/codegen/`).  Real bytecode for
                // the BatchNorm intrinsic (registry strategy
                // `TensorExtendedOpcode(TensorSubOpcode::BatchNorm)`,
                // sub_op = 0xB9) flows through
                // `emit_intrinsic_tensor_extended`, which packs the
                // operands as `[dst][args:5]` register-encoded bytes —
                // not the `[dst][input][4× optional_reg][training_byte]
                // [momentum:f32][eps:f32]` shape this structured arm
                // expects.  Letting the structured arm match first
                // caused the linker round-trip to read past the actual
                // operand bytes and bail with TruncatedBytecode.
                //
                // Sub_op 0xB9 is handled by the length-prefixed carrier
                // arm above (and listed below with `param_count = 6` for
                // historical bare bytecode compatibility).

                // Try TensorExtSubOpcode for overflow operations
                None => {
                    let ext_sub_opcode = TensorExtSubOpcode::from_byte(sub_opcode_byte);
                    match ext_sub_opcode {
                        Some(TensorExtSubOpcode::RmsNorm) => {
                            let dst = decode_reg(data, offset)?;
                            let input = decode_reg(data, offset)?;
                            let gamma = decode_optional_reg(data, offset)?;
                            let eps = decode_f32(data, offset)?;
                            Ok(Instruction::TensorRmsNorm {
                                dst,
                                input,
                                gamma,
                                eps,
                            })
                        }
                        Some(TensorExtSubOpcode::Fft) => {
                            let dst = decode_reg(data, offset)?;
                            let src = decode_reg(data, offset)?;
                            let dim = decode_u8(data, offset)? as i8;
                            let inverse = decode_u8(data, offset)? != 0;
                            Ok(Instruction::TensorFft {
                                dst,
                                src,
                                dim,
                                inverse,
                            })
                        }
                        Some(TensorExtSubOpcode::Scatter) => {
                            let dst = decode_reg(data, offset)?;
                            let src = decode_reg(data, offset)?;
                            let index = decode_reg(data, offset)?;
                            let values = decode_reg(data, offset)?;
                            let axis = decode_u8(data, offset)? as i8;
                            let mode = decode_u8(data, offset)?;
                            Ok(Instruction::TensorScatter {
                                dst,
                                src,
                                index,
                                values,
                                axis,
                                mode,
                            })
                        }
                        Some(TensorExtSubOpcode::FlashAttention) => {
                            // FlashAttention: dst, q, k, v, mask?, scale, causal
                            let dst = decode_reg(data, offset)?;
                            let q = decode_reg(data, offset)?;
                            let k = decode_reg(data, offset)?;
                            let v = decode_reg(data, offset)?;
                            let mask = decode_optional_reg(data, offset)?;
                            let scale = decode_reg(data, offset)?;
                            let causal = decode_u8(data, offset)? != 0;
                            Ok(Instruction::TensorFlashAttention {
                                dst,
                                q,
                                k,
                                v,
                                mask,
                                scale,
                                causal,
                            })
                        }
                        Some(TensorExtSubOpcode::ContiguousView) => {
                            let dst = decode_reg(data, offset)?;
                            let src = decode_reg(data, offset)?;
                            Ok(Instruction::TensorContiguousView { dst, src })
                        }
                        Some(TensorExtSubOpcode::GlobalAllocator) => {
                            let dst = decode_reg(data, offset)?;
                            Ok(Instruction::GlobalAllocator { dst })
                        }
                        Some(TensorExtSubOpcode::MemNewId) => {
                            let dst = decode_reg(data, offset)?;
                            Ok(Instruction::MemNewId { dst })
                        }
                        Some(TensorExtSubOpcode::MemAllocTensor) => {
                            let dst = decode_reg(data, offset)?;
                            let shape = decode_reg(data, offset)?;
                            let dtype = decode_u8(data, offset)?;
                            Ok(Instruction::MemAllocTensor { dst, shape, dtype })
                        }
                        // Regex sub-opcodes — bytecode shape parked until
                        // the regex extended-tensor pass lands. Match
                        // exhaustively so `cargo build` doesn't fail; the
                        // arms reject as InvalidOpcode at decode time
                        // since no codegen path emits them yet.
                        Some(TensorExtSubOpcode::RegexFind)
                        | Some(TensorExtSubOpcode::RegexReplace)
                        | Some(TensorExtSubOpcode::RegexCaptures) => {
                            Err(VbcError::InvalidOpcode(sub_opcode_byte))
                        }
                        // Read historical bare encodings, then canonicalize on re-encode.
                        Some(TensorExtSubOpcode::RandomU64)
                        | Some(TensorExtSubOpcode::RandomFloat)
                        | Some(TensorExtSubOpcode::PermissionCheckWire)
                        | Some(TensorExtSubOpcode::PermissionAssert)
                        | Some(TensorExtSubOpcode::PermissionStatsRead)
                        | Some(TensorExtSubOpcode::PermissionStatsClear) => {
                            decode_escaped_tensor_ext_instruction(sub_opcode_byte, data, offset)
                                .expect("escaped tensor-extended opcode selected above")
                        }
                        None => Err(VbcError::InvalidOpcode(sub_opcode_byte)),
                    }
                }
                _ => Err(VbcError::InvalidOpcode(sub_opcode_byte)),
            }
        }

        // ====================================================================
        // GPU Operations - Fast Path
        // ====================================================================
        Opcode::GpuSync => {
            let stream = decode_reg(data, offset)?;
            Ok(Instruction::GpuSync { stream })
        }

        Opcode::GpuMemcpy => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            let direction = decode_u8(data, offset)?;
            Ok(Instruction::GpuMemcpy {
                dst,
                src,
                direction,
            })
        }

        Opcode::GpuAlloc => {
            let dst = decode_reg(data, offset)?;
            let size = decode_reg(data, offset)?;
            let device = decode_reg(data, offset)?;
            Ok(Instruction::GpuAlloc { dst, size, device })
        }

        // ====================================================================
        // GPU Extended Operations
        // ====================================================================
        // The GpuExtended carrier uses length-prefix encoding (same as all
        // other extended families) so the linker/disassembler can round-trip
        // it without knowing per-sub_op operand schemas.  The interpreter
        // skips the length prefix in handle_gpu_extended before dispatching.
        //
        // Structured per-sub_op decode (previously here) was removed because
        // the intrinsic codegen (emit_intrinsic_gpu_extended) writes only
        // register operands while many structured decoders expected extra
        // non-register fields (direction bytes, kernel_id varints, etc.),
        // causing systematic TruncatedBytecode failures in the linker.
        Opcode::GpuExtended => {
            let sub_op_byte = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            Ok(Instruction::GpuExtended { sub_op: sub_op_byte, operands })
        }
        // ====================================================================
        // Meta Operations — explicit per-opcode decoders so the linker /
        // disassembler / validator stay in sync with the byte stream.
        // The previous catch-all returned `Raw` without consuming any
        // operand bytes, leaving `*offset` pointing into the operand
        // stream and corrupting every subsequent instruction decode.
        // ====================================================================
        Opcode::MetaQuote => {
            let dst = decode_reg(data, offset)?;
            let bytes_const_id = decode_varint(data, offset)? as u32;
            Ok(Instruction::MetaQuote { dst, bytes_const_id })
        }
        Opcode::MetaSplice => {
            let src = decode_reg(data, offset)?;
            Ok(Instruction::MetaSplice { src })
        }
        Opcode::MetaEval => {
            let dst = decode_reg(data, offset)?;
            let expr = decode_reg(data, offset)?;
            Ok(Instruction::MetaEval { dst, expr })
        }
        Opcode::MetaReflect => {
            let dst = decode_reg(data, offset)?;
            let type_id = decode_varint(data, offset)? as u32;
            Ok(Instruction::MetaReflect { dst, type_id })
        }

        // ====================================================================
        // Memory Extended Operations
        // ====================================================================
        Opcode::MemExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            if sub_op == MemSubOpcode::DerefWideRef.to_byte() {
                let mut cursor = 0;
                let dst = decode_reg(&operands, &mut cursor)?;
                let reference = decode_reg(&operands, &mut cursor)?;
                if cursor != operands.len() {
                    return Err(VbcError::InvalidInstructionEncoding { offset: *offset, reason: "trailing wide reference operands".into() });
                }
                Ok(Instruction::DerefWideRef { dst, reference })
            } else if let Some(operation @ (MemSubOpcode::HeapSlotInit | MemSubOpcode::HeapSlotTake
                | MemSubOpcode::SharedSlotInit | MemSubOpcode::SharedSlotTake | MemSubOpcode::SharedSlotDrop
                | MemSubOpcode::HeapSlotBorrow | MemSubOpcode::HeapSlotBorrowMut
                | MemSubOpcode::HeapSlotTryReleaseCallable | MemSubOpcode::HeapSlotDrop)) = MemSubOpcode::from_byte(sub_op)
            {
                let mut cursor = 0;
                let dst = decode_reg(&operands, &mut cursor)?;
                let address = decode_reg(&operands, &mut cursor)?;
                let action = match operation {
                    MemSubOpcode::HeapSlotInit => HeapSlotAction::Init(decode_reg(&operands, &mut cursor)?),
                    MemSubOpcode::HeapSlotTake => HeapSlotAction::Take,
                    MemSubOpcode::HeapSlotDrop => HeapSlotAction::Drop,
                    MemSubOpcode::SharedSlotInit => HeapSlotAction::SharedInit(decode_reg(&operands, &mut cursor)?),
                    MemSubOpcode::SharedSlotTake => HeapSlotAction::SharedTake,
                    MemSubOpcode::SharedSlotDrop => HeapSlotAction::SharedDrop,
                    MemSubOpcode::HeapSlotTryReleaseCallable => HeapSlotAction::TryReleaseCallable,
                    other => HeapSlotAction::Borrow { mutable: other == MemSubOpcode::HeapSlotBorrowMut },
                };
                let type_ref = decode_type_ref(&operands, &mut cursor)?;
                if cursor != operands.len() {
                    return Err(VbcError::InvalidInstructionEncoding { offset: *offset, reason: "trailing Heap slot operands".into() });
                }
                Ok(Instruction::HeapSlot { dst, address, action, type_ref })
            } else if matches!(MemSubOpcode::from_byte(sub_op),
                Some(MemSubOpcode::PtrWriteRecord | MemSubOpcode::PtrWriteUnalignedRecord))
            {
                let unaligned = sub_op == MemSubOpcode::PtrWriteUnalignedRecord.to_byte();
                let mut cursor = 0;
                let address = decode_reg(&operands, &mut cursor)?;
                let value = decode_reg(&operands, &mut cursor)?;
                let type_ref = decode_type_ref(&operands, &mut cursor)?;
                if cursor != operands.len() {
                    return Err(VbcError::InvalidInstructionEncoding {
                        offset: *offset, reason: "trailing PtrWriteRecord operands".into(),
                    });
                }
                Ok(Instruction::PtrWriteRecord { address, value, type_ref, unaligned })
            } else {
                Ok(Instruction::MemExtended { sub_op, operands })
            }
        }

        // ML carrier (0xFD). Codegen emits it as `Instruction::Raw` rather than
        // a typed variant, but the BYTES are the standard envelope
        // `[sub_op][varint len][operands]` (T0419). Without an arm here it fell
        // to the trailing wildcard, which returns `Raw { data: vec![] }` WITHOUT
        // advancing past the operands — desynchronising sequential decode for
        // the linker and disassembler on any module containing one. Re-emitting
        // the consumed bytes keeps encode/decode a faithful round-trip.
        Opcode::MlExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            if let Some(op) = crate::instruction::MlSubOpcode::from_byte(sub_op)
                && op.meta().category == crate::instruction::MlCategory::Rdma
            {
                crate::encoding::RdmaLayout::ml(op).decode(&operands, &mut 0)?;
            }
            let mut raw = vec![sub_op];
            crate::encoding::encode_varint(operands.len() as u64, &mut raw);
            raw.extend_from_slice(&operands);
            Ok(Instruction::Raw {
                opcode,
                data: raw,
            })
        }

        // ====================================================================
        // Generic Extended Operations (#167 Part A)
        // ====================================================================
        Opcode::Extended => {
            // Sub-op byte selects the extended-instruction kind. For
            // typed sub-ops (MakeVariantTyped, …) we decode the
            // operands into the dedicated `Instruction::*` variant so
            // the validator + disassembler get a structural view.
            // For opaque sub-ops we keep the legacy contract:
            // operands are consumed by the dispatch handler at
            // execution time and decode returns
            // `Instruction::Extended { sub_op, operands: vec![] }`.
            let sub_op = decode_u8(data, offset)?;
            match ExtendedSubOpcode::from_byte(sub_op) {
                Some(ExtendedSubOpcode::SpawnWitnessed) => {
                    let dst = decode_reg(data, offset)?;
                    let func_id = decode_spawn_target(data, offset)?;
                    let count = decode_varint(data, offset)?;
                    if !(1..=u64::from(u16::MAX)).contains(&count) {
                        return Err(VbcError::Deserialization("invalid spawn witness count".into()));
                    }
                    let mut lexical_types = decode_vec_with_capacity(count as usize, data, *offset);
                    for _ in 0..count { lexical_types.push(decode_type_ref(data, offset)?); }
                    let args = decode_reg_range(data, offset)?;
                    Ok(Instruction::Spawn { dst, func_id, lexical_types, args })
                }
                Some(kind @ (ExtendedSubOpcode::NewClosureTyped | ExtendedSubOpcode::NewClosureWitnessed)) => {
                    let dst = decode_reg(data, offset)?;
                    let func_id = decode_call_target(data, offset)?;
                    let captures = decode_reg_vec(data, offset)?;
                    let witnessed = kind == ExtendedSubOpcode::NewClosureWitnessed;
                    let flags = if witnessed { decode_u8(data, offset)? } else { 1 };
                    if flags > 3 {
                        return Err(VbcError::Deserialization("invalid closure capture declaration flags".into()));
                    }
                    let present = flags & 1 != 0;
                    let count = if present { decode_varint(data, offset)? } else { 0 };
                    if count > u16::MAX as u64 {
                        return Err(VbcError::Deserialization("excessive closure capture type count".into()));
                    }
                    let count = count as usize;
                    let mut types = Vec::with_capacity(count.min(16));
                    for _ in 0..count {
                        types.push(match decode_u8(data, offset)? {
                            0 => None,
                            1 => Some(decode_type_ref(data, offset)?),
                            _ => return Err(VbcError::Deserialization("invalid closure capture type presence".into())),
                        });
                    }
                    let mut lexical_types = Vec::new();
                    if witnessed {
                        let count = decode_varint(data, offset)?;
                        if count > u16::MAX as u64 {
                            return Err(VbcError::Deserialization("excessive closure lexical type count".into()));
                        }
                        for _ in 0..count { lexical_types.push(decode_type_ref(data, offset)?); }
                    }
                    Ok(Instruction::NewClosure {
                        owns_captures: flags & 2 != 0, dst, func_id, captures,
                        capture_types: present.then_some(types), lexical_types })
                }
                Some(ExtendedSubOpcode::TypeResource) => {
                    let dst = decode_reg(data, offset)?;
                    let type_ref = decode_type_ref(data, offset)?;
                    Ok(Instruction::TypeResource { dst, type_ref })
                }
                Some(ExtendedSubOpcode::TargetHasAtomic) => Ok(Instruction::TargetHasAtomic {
                    dst: decode_reg(data, offset)?, type_ref: decode_type_ref(data, offset)?,
                }),
                Some(ExtendedSubOpcode::TargetHasFeature) => Ok(Instruction::TargetHasFeature {
                    dst: decode_reg(data, offset)?, feature: decode_reg(data, offset)?,
                }),
                Some(ExtendedSubOpcode::ProvideContextMethods) => {
                    let bad = || VbcError::Deserialization("structural context operand exceeds its wire bound".into());
                    let ctx_type = u32::try_from(decode_varint(data, offset)?).map_err(|_| bad())?;
                    let value = decode_reg(data, offset)?;
                    let body_offset = decode_context_offset(data, offset)?;
                    let receiver = decode_type_ref(data, offset)?;
                    let count = decode_varint(data, offset)?;
                    if count > crate::module::MAX_CONTEXT_METHODS as u64 { return Err(bad()); }
                    let mut methods = verum_common::List::with_capacity(count as usize);
                    for _ in 0..count {
                        let id = u32::try_from(decode_varint(data, offset)?).map_err(|_| bad())?;
                        methods.push(crate::module::FunctionId(id));
                    }
                    Ok(Instruction::ProvideContextMethods { ctx_type, value, body_offset, receiver, methods })
                }
                Some(ExtendedSubOpcode::CallContextMethod) => {
                    let bad = || VbcError::Deserialization("structural context operand exceeds its wire bound".into());
                    Ok(Instruction::CallContextMethod {
                        dst: decode_reg(data, offset)?, receiver: decode_reg(data, offset)?,
                        ctx_type: u32::try_from(decode_varint(data, offset)?).map_err(|_| bad())?,
                        member: decode_context_member(data, offset)?,
                        args: decode_reg_range(data, offset)?,
                    })
                }
                Some(ExtendedSubOpcode::CtxCheckNegative) => {
                    let bad = || VbcError::Deserialization("negative context operand exceeds its wire bound".into());
                    Ok(Instruction::CtxCheckNegative {
                        ctx_type: u32::try_from(decode_varint(data, offset)?).map_err(|_| bad())?,
                        func_name: u32::try_from(decode_varint(data, offset)?).map_err(|_| bad())?,
                    })
                }
                Some(ExtendedSubOpcode::BindProtocolReceiver) => Ok(Instruction::BindProtocolReceiver {
                    receiver: decode_type_ref(data, offset)?,
                    application: decode_type_ref(data, offset)?,
                }),
                Some(ExtendedSubOpcode::BindMethodReceiver) => Ok(Instruction::BindMethodReceiver {
                    type_ref: decode_type_ref(data, offset)?,
                }),
                Some(ExtendedSubOpcode::Exp10) => Ok(Instruction::Exp10 {
                    dst: decode_reg(data, offset)?,
                    src: decode_reg(data, offset)?,
                    type_ref: decode_type_ref(data, offset)?,
                }),
                Some(ExtendedSubOpcode::BoundedInteger) => Ok(Instruction::BoundedInteger {
                    op: crate::instruction::BoundedIntegerOp::from_byte(decode_u8(data, offset)?)
                        .ok_or_else(|| VbcError::Deserialization("invalid bounded integer operation".into()))?,
                    dst: decode_reg(data, offset)?,
                    a: decode_reg(data, offset)?,
                    b: decode_reg(data, offset)?,
                    type_ref: decode_type_ref(data, offset)?,
                }),
                Some(ExtendedSubOpcode::RemQuo) => Ok(Instruction::RemQuo {
                    dst: decode_reg(data, offset)?,
                    a: decode_reg(data, offset)?,
                    b: decode_reg(data, offset)?,
                    type_ref: decode_type_ref(data, offset)?,
                }),
                Some(ExtendedSubOpcode::ScalarBitcast) => Ok(Instruction::ScalarBitcast {
                    dst: decode_reg(data, offset)?,
                    src: decode_reg(data, offset)?,
                    source: decode_type_ref(data, offset)?,
                    target: decode_type_ref(data, offset)?,
                }),
                Some(ExtendedSubOpcode::InitMemory) => {
                    let dst = decode_reg(data, offset)?;
                    let zeroed = match decode_u8(data, offset)? {
                        0 => false,
                        1 => true,
                        other => {
                            return Err(VbcError::Deserialization(format!(
                                "invalid InitMemory zeroed flag {other}"
                            )));
                        }
                    };
                    let type_ref = decode_type_ref(data, offset)?;
                    Ok(Instruction::InitMemory { dst, type_ref, zeroed })
                }
                Some(ExtendedSubOpcode::CloneTyped) => Ok(Instruction::CloneTyped {
                    dst: decode_reg(data, offset)?, src: decode_reg(data, offset)?,
                    type_ref: decode_type_ref(data, offset)?,
                }),
                Some(ExtendedSubOpcode::RetainCopy) => Ok(Instruction::RetainCopy {
                    dst: decode_reg(data, offset)?, src: decode_reg(data, offset)?,
                    counter: decode_reg(data, offset)?, type_ref: decode_type_ref(data, offset)?,
                }),
                Some(ExtendedSubOpcode::DropTyped) => {
                    let src = decode_reg(data, offset)?;
                    let type_ref = decode_type_ref(data, offset)?;
                    Ok(Instruction::DropTyped { src, type_ref })
                }
                Some(ExtendedSubOpcode::DiscardException) => Ok(Instruction::DiscardException {
                    dst: decode_reg(data, offset)?,
                }),
                Some(ExtendedSubOpcode::RethrowException) => Ok(Instruction::RethrowException),
                Some(ExtendedSubOpcode::PanicAt) => Ok(Instruction::PanicAt {
                    message: decode_reg(data, offset)?, file: decode_reg(data, offset)?,
                    line: decode_reg(data, offset)?, column: decode_reg(data, offset)?,
                }),
                Some(ExtendedSubOpcode::CallClosureTyped) => {
                    let dst = decode_reg(data, offset)?;
                    let closure = decode_reg(data, offset)?;
                    let args = decode_reg_range(data, offset)?;
                    let type_ref = decode_type_ref(data, offset)?;
                    Ok(Instruction::CallClosureTyped { dst, closure, args, type_ref })
                }
                Some(ExtendedSubOpcode::TakePanic) => Ok(Instruction::TakePanic {
                    message: decode_reg(data, offset)?, file: decode_reg(data, offset)?, line: decode_reg(data, offset)?, column: decode_reg(data, offset)?,
                }),
                Some(ExtendedSubOpcode::Trap) => Ok(Instruction::Trap),
                Some(ExtendedSubOpcode::DebugTrap) => Ok(Instruction::DebugTrap),
                Some(ExtendedSubOpcode::Assume) => Ok(Instruction::Assume {
                    cond: decode_reg(data, offset)?,
                }),
                Some(op @ (ExtendedSubOpcode::PrefetchRead | ExtendedSubOpcode::PrefetchWrite)) => {
                    Ok(Instruction::Prefetch {
                        addr: decode_reg(data, offset)?,
                        is_read: op == ExtendedSubOpcode::PrefetchRead,
                        locality: decode_reg(data, offset)?,
                    })
                }
                Some(ExtendedSubOpcode::PanicValue) => Ok(Instruction::PanicValue {
                    message: decode_reg(data, offset)?,
                }),
                Some(ExtendedSubOpcode::TypeIdentity) => {
                    let dst = decode_reg(data, offset)?;
                    let type_ref = decode_type_ref(data, offset)?;
                    Ok(Instruction::TypeIdentity { dst, type_ref })
                }
                Some(ExtendedSubOpcode::TypeInspect) => {
                    let dst = decode_reg(data, offset)?;
                    let raw = decode_u8(data, offset)?;
                    let query = crate::instruction::TypeInspection::from_byte(raw)
                        .ok_or_else(|| VbcError::Deserialization(format!("invalid type inspection {raw}")))?;
                    let type_ref = decode_type_ref(data, offset)?;
                    Ok(Instruction::TypeInspect { dst, type_ref, query })
                }
                Some(ExtendedSubOpcode::LocalStorage) => {
                    let local = decode_reg(data, offset)?;
                    let type_ref = decode_type_ref(data, offset)?;
                    Ok(Instruction::LocalStorage { local, type_ref })
                }
                Some(ExtendedSubOpcode::StaticSlotRef) => {
                    let dst = decode_reg(data, offset)?;
                    let slot = crate::encoding::decode_u16(data, offset)?;
                    let type_ref = decode_type_ref(data, offset)?;
                    let flags = decode_u8(data, offset)?;
                    if flags > 3 {
                        return Err(VbcError::InvalidInstructionEncoding {
                            offset: *offset - 1, reason: "invalid static borrow flags".into(),
                        });
                    }
                    Ok(Instruction::StaticSlotRef { dst, slot, type_ref, mutable: flags & 1 != 0, thread_local: flags & 2 != 0 })
                }
                Some(ExtendedSubOpcode::ProgramStaticGet) => {
                    let dst = decode_reg(data, offset)?;
                    let slot = crate::encoding::decode_u16(data, offset)?;
                    Ok(Instruction::ProgramStaticGet { dst, slot })
                }
                Some(ExtendedSubOpcode::ProgramStaticSet) => {
                    let value = decode_reg(data, offset)?;
                    let slot = crate::encoding::decode_u16(data, offset)?;
                    Ok(Instruction::ProgramStaticSet { slot, value })
                }
                Some(ExtendedSubOpcode::TypeLayout) => {
                    let dst = decode_reg(data, offset)?;
                    let raw_property = decode_u8(data, offset)?;
                    let property = crate::instruction::LayoutProperty::from_byte(raw_property)
                        .ok_or_else(|| VbcError::Deserialization(format!("invalid layout property {raw_property}")))?;
                    let type_ref = decode_type_ref(data, offset)?;
                    Ok(Instruction::TypeLayout { dst, type_ref, property })
                }
                Some(ExtendedSubOpcode::SetCallWitness) => {
                    // `[varint:count][TypeRef * count]` — structural decode
                    // so the validator / disassembler / AOT lowering see the
                    // typed variant.
                    let count = crate::mono::checked_witness_count(decode_varint(data, offset)?)
                        .map_err(|error| VbcError::Deserialization(error.to_string()))?;
                    let mut type_args = Vec::with_capacity(count.min(16));
                    for _ in 0..count {
                        type_args.push(decode_type_ref(data, offset)?);
                    }
                    Ok(Instruction::SetCallWitness { type_args })
                }
                Some(ExtendedSubOpcode::MakeVariantTyped) => {
                    // #146 Phase 3a — `[reg:dst][varint:type_id]
                    // [varint:tag][varint:field_count]`.
                    let dst = decode_reg(data, offset)?;
                    let type_id = decode_varint(data, offset)? as u32;
                    let tag = decode_varint(data, offset)? as u32;
                    let field_count = decode_varint(data, offset)? as u32;
                    Ok(Instruction::MakeVariantTyped {
                        dst,
                        type_id,
                        tag,
                        field_count,
                    })
                }
                // FIELD-ACCESS-BYNAME-1 — structural decode so the
                // string-id remap boundaries (build_module,
                // archive-load) and the Tier-1 lowering see the typed
                // variant; `name` is a STRING id and must survive
                // every string-table rebase.
                Some(ExtendedSubOpcode::GetFieldNamed) => {
                    let dst = decode_reg(data, offset)?;
                    let obj = decode_reg(data, offset)?;
                    let name = decode_varint(data, offset)? as u32;
                    Ok(Instruction::GetFieldNamed { dst, obj, name })
                }
                Some(ExtendedSubOpcode::SetFieldNamed) => {
                    let obj = decode_reg(data, offset)?;
                    let name = decode_varint(data, offset)? as u32;
                    let value = decode_reg(data, offset)?;
                    Ok(Instruction::SetFieldNamed { obj, name, value })
                }
                // ProcessExit (0x10) carries one register operand (the
                // i64 exit code), encoded with the standard short/long
                // reg scheme: one byte when the top bit is clear, two
                // otherwise.  The Tier-0 interpreter reads that byte
                // inline from the stream at execution time, but the
                // ahead-of-time AOT lowering consumes the DECODED
                // `operands`, so the decoder must capture the raw reg
                // byte(s) here AND advance past them to keep the stream
                // in sync.  Without this, AOT lowering of any function
                // ending in ProcessExit (core.base.panic.abort /
                // .exit_process) failed with "ProcessExit: missing
                // register operand" and the function was silently
                // skipped from the native image.
                Some(ExtendedSubOpcode::ProcessExit) => {
                    let first = decode_u8(data, offset)?;
                    let mut operands = vec![first];
                    if first & 0x80 != 0 {
                        operands.push(decode_u8(data, offset)?);
                    }
                    Ok(Instruction::Extended { sub_op, operands })
                }
                // Embedded scripting sub-ops (0x20-0x5C, `core.script`) carry
                // register operands (dest-first for value-returning ops). Like
                // ProcessExit, decode them here so the operands survive the
                // archive round-trip and reach the dispatch handler intact.
                // Counts mirror the emit in
                // `codegen::expressions::emit_intrinsic_instructions`:
                //   new / engine_free / outcome_free → 1 reg,
                //   outcome accessors (is_ok/kind/as_*) → 2 regs (dst, outcome),
                //   eval → 3 regs (dst, engine, source).
                Some(ExtendedSubOpcode::ScriptEngineNew)
                | Some(ExtendedSubOpcode::ScriptEngineFree)
                | Some(ExtendedSubOpcode::ScriptOutcomeFree)
                | Some(ExtendedSubOpcode::ScriptWorldNew)
                | Some(ExtendedSubOpcode::ScriptWorldFree)
                | Some(ExtendedSubOpcode::ScriptSessionFree)
                | Some(ExtendedSubOpcode::WriteStderr) => {
                    let operands = decode_extended_reg_operands(data, offset, 1)?;
                    Ok(Instruction::Extended { sub_op, operands })
                }
                Some(operation @ (ExtendedSubOpcode::ScriptOutcomeKind | ExtendedSubOpcode::ScriptOutcomeAsInt
                    | ExtendedSubOpcode::ScriptGlobalKind | ExtendedSubOpcode::ScriptGlobalInt
                    | ExtendedSubOpcode::ScriptOutcomeListLen | ExtendedSubOpcode::ScriptOutcomeMapLen
                    | ExtendedSubOpcode::ScriptEngineLastErrorKind | ExtendedSubOpcode::ScriptOutcomeIsOk
                    | ExtendedSubOpcode::ScriptOutcomeAsBool | ExtendedSubOpcode::ScriptGlobalBool
                    | ExtendedSubOpcode::ScriptOutcomeAsFloat | ExtendedSubOpcode::ScriptGlobalFloat
                    | ExtendedSubOpcode::ScriptOutcomeAsText | ExtendedSubOpcode::ScriptOutcomeError
                    | ExtendedSubOpcode::ScriptOutcomeStdout | ExtendedSubOpcode::ScriptGlobalText
                    | ExtendedSubOpcode::ScriptEngineStdout | ExtendedSubOpcode::ScriptEngineLastError
                    | ExtendedSubOpcode::ScriptHostCallInt | ExtendedSubOpcode::ScriptOutcomeListElemKind
                    | ExtendedSubOpcode::ScriptOutcomeListElemInt | ExtendedSubOpcode::ScriptOutcomeMapKeyKind
                    | ExtendedSubOpcode::ScriptOutcomeMapKeyInt | ExtendedSubOpcode::ScriptOutcomeMapValueKind
                    | ExtendedSubOpcode::ScriptOutcomeMapValueInt | ExtendedSubOpcode::ScriptOutcomeListElemBool
                    | ExtendedSubOpcode::ScriptOutcomeMapKeyBool | ExtendedSubOpcode::ScriptOutcomeMapValueBool
                    | ExtendedSubOpcode::ScriptOutcomeListElemFloat
                    | ExtendedSubOpcode::ScriptOutcomeMapKeyFloat
                    | ExtendedSubOpcode::ScriptOutcomeMapValueFloat
                    | ExtendedSubOpcode::ScriptOutcomeListElemText | ExtendedSubOpcode::ScriptOutcomeMapKeyText
                    | ExtendedSubOpcode::ScriptOutcomeMapValueText)) => {
                    let (inputs, _) = operation.script_value_signature().ok_or_else(|| {
                        VbcError::Deserialization("missing script value operation signature".into())
                    })?;
                    let operands = decode_extended_reg_operands(data, offset, inputs + 1)?;
                    Ok(Instruction::Extended { sub_op, operands })
                }
                Some(ExtendedSubOpcode::ScriptSetInt)
                | Some(ExtendedSubOpcode::ScriptSetText)
                | Some(ExtendedSubOpcode::ScriptSetBool)
                | Some(ExtendedSubOpcode::ScriptSetFloat)
                | Some(ExtendedSubOpcode::ScriptGlobalList)
                | Some(ExtendedSubOpcode::ScriptGlobalMap)
                | Some(ExtendedSubOpcode::ScriptSetList)
                | Some(ExtendedSubOpcode::ScriptSetMap) => {
                    let operands = decode_extended_reg_operands(data, offset, 2)?;
                    Ok(Instruction::Extended { sub_op, operands })
                }
                // 3 regs: eval (dst, engine, source) and the host set-global
                // ops (engine, name, value).
                Some(ExtendedSubOpcode::ScriptEngineEval)
                | Some(ExtendedSubOpcode::ScriptEngineSetGlobalInt)
                | Some(ExtendedSubOpcode::ScriptEngineSetGlobalText)
                | Some(ExtendedSubOpcode::ScriptEngineSetGlobalBool)
                | Some(ExtendedSubOpcode::ScriptEngineSetGlobalFloat)
                | Some(ExtendedSubOpcode::ScriptEngineSetGlobalValue)
                | Some(ExtendedSubOpcode::ScriptEngineRegister)
                | Some(ExtendedSubOpcode::ScriptWorldEval)
                | Some(ExtendedSubOpcode::ScriptOutcomeListElemSub)
                | Some(ExtendedSubOpcode::ScriptOutcomeMapKeySub)
                | Some(ExtendedSubOpcode::ScriptOutcomeMapValueSub)
                | Some(ExtendedSubOpcode::ScriptSessionCall)
                | Some(ExtendedSubOpcode::ScriptEngineLink) => {
                    let operands = decode_extended_reg_operands(data, offset, 3)?;
                    Ok(Instruction::Extended { sub_op, operands })
                }
                // 4 regs: dst, mem, instr, time (sandboxed) / dst, engine,
                // source, fn_name (named call).
                Some(ExtendedSubOpcode::ScriptEngineNewSandboxed)
                | Some(ExtendedSubOpcode::ScriptEngineCall)
                | Some(ExtendedSubOpcode::ScriptEngineLink2) => {
                    let operands = decode_extended_reg_operands(data, offset, 4)?;
                    Ok(Instruction::Extended { sub_op, operands })
                }
                // 5 regs: dst, engine, source, fn_name, args (named call w/ args).
                Some(ExtendedSubOpcode::ScriptEngineCallArgs) => {
                    let operands = decode_extended_reg_operands(data, offset, 5)?;
                    Ok(Instruction::Extended { sub_op, operands })
                }
                // `Reserved` (0x00) is the forward-compat anchor: encoders MUST
                // NOT emit it and it carries no operands, so decoding it as a
                // zero-operand carrier keeps sequential decode exact.
                Some(ExtendedSubOpcode::Reserved) => Ok(Instruction::Extended {
                    sub_op,
                    operands: vec![],
                }),
                // No wildcard, deliberately (T0430). The DISPATCHER is already
                // exhaustive, so rustc forces an arm there for every new
                // sub-op — but this decoder used to end in `_ => operands:
                // vec![]`, which meant a sub-op could be wired correctly into
                // the dispatcher (required to compile) while its decode arm was
                // forgotten (not required). The linker, disassembler and
                // archive round-trip would then decode it with zero operands
                // and leave `*offset` INSIDE its operand bytes, corrupting
                // every subsequent instruction — the same failure already
                // documented for TypeRef tag 0x08 in this file. Making the
                // match exhaustive turns a forgotten arm into a compile error;
                // an unknown BYTE stays a loud decode error, never a silent
                // zero-operand guess.
                None => Err(VbcError::InvalidOpcode(sub_op)),
            }
        }

        // ====================================================================
        // Arithmetic Extended Operations
        // ====================================================================
        // ====================================================================
        // Extended-opcode decoding: opcode + sub_op + varint(operand_len)
        // + operand_bytes — see the symmetric encoder above.  Reading
        // the operand bytes preserves them for the linker /
        // disassembler / validator (which can't dispatch per-sub_op
        // operand readers).  The interpreter dispatches via
        // `handle_*_extended` which reads bytecode inline — those
        // handlers skip the length varint after `sub_op` to land on
        // the operand bytes for per-sub_op decoding.
        // ====================================================================
        Opcode::ArithExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            Ok(Instruction::ArithExtended { sub_op, operands })
        }
        Opcode::FfiExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            Ok(Instruction::FfiExtended { sub_op, operands })
        }
        // Family gateways (T0852) — same blob envelope as FfiExtended.
        Opcode::TimeExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            Ok(Instruction::TimeExtended { sub_op, operands })
        }
        Opcode::SysExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            Ok(Instruction::SysExtended { sub_op, operands })
        }
        Opcode::MachExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            Ok(Instruction::MachExtended { sub_op, operands })
        }
        Opcode::SyncExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            if sub_op == crate::instruction::SyncSubOpcode::AtomicRmw as u8 {
                crate::atomic_rmw::decode(&operands, crate::format::VERSION_MINOR)?;
            }
            Ok(Instruction::SyncExtended { sub_op, operands })
        }
        Opcode::MathExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            Ok(Instruction::MathExtended { sub_op, operands })
        }
        Opcode::SimdExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            Ok(Instruction::SimdExtended { sub_op, operands })
        }
        Opcode::CharExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            Ok(Instruction::CharExtended { sub_op, operands })
        }
        Opcode::CbgrExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            Ok(Instruction::CbgrExtended { sub_op, operands })
        }
        Opcode::TextExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            Ok(Instruction::TextExtended { sub_op, operands })
        }
        Opcode::LogExtended => {
            let sub_op = decode_u8(data, offset)?;
            let operands = decode_bytes(data, offset)?;
            Ok(Instruction::LogExtended { sub_op, operands })
        }

        // ====================================================================
        // Iterator Operations
        // ====================================================================
        Opcode::IterNew => {
            let dst = decode_reg(data, offset)?;
            let iterable = decode_reg(data, offset)?;
            Ok(Instruction::IterNew { dst, iterable })
        }

        Opcode::IterNext => {
            let dst = decode_reg(data, offset)?;
            let has_next = decode_reg(data, offset)?;
            let iter = decode_reg(data, offset)?;
            Ok(Instruction::IterNext {
                dst,
                has_next,
                iter,
            })
        }

        // ====================================================================
        // Atomic Operations
        // ====================================================================
        Opcode::AtomicLoad => {
            let dst = decode_reg(data, offset)?;
            let ptr = decode_reg(data, offset)?;
            let ordering = decode_u8(data, offset)?;
            let size = decode_u8(data, offset)?;
            Ok(Instruction::AtomicLoad {
                dst,
                ptr,
                ordering,
                size,
            })
        }

        Opcode::AtomicStore => {
            let ptr = decode_reg(data, offset)?;
            let val = decode_reg(data, offset)?;
            let ordering = decode_u8(data, offset)?;
            let size = decode_u8(data, offset)?;
            Ok(Instruction::AtomicStore {
                ptr,
                val,
                ordering,
                size,
            })
        }

        Opcode::AtomicCas => {
            let dst = decode_reg(data, offset)?;
            let ptr = decode_reg(data, offset)?;
            let expected = decode_reg(data, offset)?;
            let desired = decode_reg(data, offset)?;
            let ordering = decode_u8(data, offset)?;
            let size = decode_u8(data, offset)?;
            Ok(Instruction::AtomicCas {
                dst,
                ptr,
                expected,
                desired,
                ordering,
                size,
            })
        }

        Opcode::AtomicFence => {
            let ordering = decode_u8(data, offset)?;
            Ok(Instruction::AtomicFence { ordering })
        }

        // ====================================================================
        // Miscellaneous Operations
        // ====================================================================
        Opcode::Nop => Ok(Instruction::Nop),

        Opcode::DebugPrint => {
            let value = decode_reg(data, offset)?;
            Ok(Instruction::DebugPrint { value })
        }

        // ====================================================================
        // Dependent-type runtime packaging (T1-H)
        // ====================================================================
        Opcode::MakePi => {
            let dst = decode_reg(data, offset)?;
            let param = decode_reg(data, offset)?;
            let return_type_id = decode_varint(data, offset)? as u32;
            Ok(Instruction::MakePi {
                dst,
                param,
                return_type_id,
            })
        }

        Opcode::MakeSigma => {
            let dst = decode_reg(data, offset)?;
            let witness = decode_reg(data, offset)?;
            let payload = decode_reg(data, offset)?;
            Ok(Instruction::MakeSigma {
                dst,
                witness,
                payload,
            })
        }

        Opcode::MakeWitness => {
            let dst = decode_reg(data, offset)?;
            let value = decode_reg(data, offset)?;
            let proof_hash = decode_varint(data, offset)? as u32;
            Ok(Instruction::MakeWitness {
                dst,
                value,
                proof_hash,
            })
        }

        // ====================================================================
        // TLS (Thread-Local Storage) + Variant Data Access
        // ====================================================================
        // Several instructions were encoded but missing decoder arms,
        // leaving sequential decoders (linker / disassembler /
        // validator) at the wildcard `Raw` arm which doesn't consume
        // operand bytes — `*offset` then pointed into the operand
        // sequence and corrupted subsequent decode.  Each arm below
        // mirrors the encoder at bytecode.rs:2402-2700.
        Opcode::TlsGet => {
            let dst = decode_reg(data, offset)?;
            let slot = decode_reg(data, offset)?;
            Ok(Instruction::TlsGet { dst, slot })
        }
        Opcode::TlsSet => {
            let slot = decode_reg(data, offset)?;
            let val = decode_reg(data, offset)?;
            Ok(Instruction::TlsSet { slot, val })
        }
        Opcode::GetVariantData => {
            let dst = decode_reg(data, offset)?;
            let variant = decode_reg(data, offset)?;
            let field = decode_field_index(data, offset)?;
            Ok(Instruction::GetVariantData {
                dst,
                variant,
                field,
            })
        }
        Opcode::GetVariantDataRef => {
            let dst = decode_reg(data, offset)?;
            let variant = decode_reg(data, offset)?;
            let field = decode_field_index(data, offset)?;
            Ok(Instruction::GetVariantDataRef {
                dst,
                variant,
                field,
            })
        }

        // ====================================================================
        // Linker / disassembler decoder arms — sequential decode parity
        //
        // Each arm here mirrors a SymmetricMembership encoder above so the
        // linker's `decode_instructions` walker stays in sync with the
        // byte stream.  A missing arm here would land in the wildcard
        // (`Raw`) which doesn't consume operand bytes — leaving `*offset`
        // pointing into the operand stream and corrupting every later
        // instruction decode (the architectural failure mode tracked at
        // commit 5f25a7bc).  Keep encoder-decoder pairs adjacent (or
        // explicitly cross-referenced) when adding new instructions.
        // ====================================================================

        // ---------- String operations ----------
        Opcode::Concat => {
            let dst = decode_reg(data, offset)?;
            let a = decode_reg(data, offset)?;
            let b = decode_reg(data, offset)?;
            Ok(Instruction::Concat { dst, a, b })
        }
        Opcode::ToString => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::ToString { dst, src })
        }
        Opcode::CharToStr => {
            let dst = decode_reg(data, offset)?;
            let src = decode_reg(data, offset)?;
            Ok(Instruction::CharToStr { dst, src })
        }

        // ---------- Variants ----------
        Opcode::MakeVariant => {
            let dst = decode_reg(data, offset)?;
            let tag = decode_varint(data, offset)? as u32;
            let field_count = decode_varint(data, offset)? as u32;
            Ok(Instruction::MakeVariant {
                dst,
                tag,
                field_count,
            })
        }
        Opcode::SetVariantData => {
            let variant = decode_reg(data, offset)?;
            let field = decode_varint(data, offset)? as u32;
            let value = decode_reg(data, offset)?;
            Ok(Instruction::SetVariantData {
                variant,
                field,
                value,
            })
        }
        Opcode::GetTag => {
            let dst = decode_reg(data, offset)?;
            let variant = decode_reg(data, offset)?;
            Ok(Instruction::GetTag { dst, variant })
        }

        // ---------- Stack ----------
        Opcode::Push => {
            let src = decode_reg(data, offset)?;
            Ok(Instruction::Push { src })
        }
        Opcode::Pop => {
            let dst = decode_reg(data, offset)?;
            Ok(Instruction::Pop { dst })
        }

        // ---------- Indirect call ----------
        Opcode::CallR => {
            let dst = decode_reg(data, offset)?;
            let func = decode_reg(data, offset)?;
            let argc = decode_u8(data, offset)?;
            Ok(Instruction::CallR { dst, func, argc })
        }

        // ---------- Exception handling ----------
        Opcode::Throw => {
            let error = decode_reg(data, offset)?;
            Ok(Instruction::Throw { error })
        }
        Opcode::TryBegin => {
            let handler_offset = decode_branch_offset(data, offset)?;
            Ok(Instruction::TryBegin { handler_offset })
        }
        Opcode::TryEnd => Ok(Instruction::TryEnd),
        Opcode::GetException => {
            let dst = decode_reg(data, offset)?;
            Ok(Instruction::GetException { dst })
        }

        // ---------- Future / Async ----------
        Opcode::FutureReady => {
            let dst = decode_reg(data, offset)?;
            let future = decode_reg(data, offset)?;
            Ok(Instruction::FutureReady { dst, future })
        }
        Opcode::FutureGet => {
            let dst = decode_reg(data, offset)?;
            let future = decode_reg(data, offset)?;
            Ok(Instruction::FutureGet { dst, future })
        }
        Opcode::AsyncNext => {
            let dst = decode_reg(data, offset)?;
            let iter = decode_reg(data, offset)?;
            Ok(Instruction::AsyncNext { dst, iter })
        }

        // ---------- Context (extended) ----------
        Opcode::PushContext => {
            let name = decode_context_key(data, offset)?;
            let handler = decode_reg(data, offset)?;
            Ok(Instruction::PushContext { name, handler })
        }
        Opcode::PopContext => {
            let name = decode_context_key(data, offset)?;
            Ok(Instruction::PopContext { name })
        }
        Opcode::Attenuate => {
            let instr_offset = (*offset).saturating_sub(1);
            let dst = decode_reg(data, offset)?;
            let context = decode_reg(data, offset)?;
            let capabilities = decode_varint(data, offset)? as u32;
            crate::instruction::validate_attenuate_mask(capabilities).map_err(|reason| {
                VbcError::InvalidInstructionEncoding {
                    offset: instr_offset,
                    reason: reason.into_string(),
                }
            })?;
            Ok(Instruction::Attenuate {
                dst,
                context,
                capabilities,
            })
        }

        // ---------- Set / Deque / Range ----------
        Opcode::NewSet => {
            // Encoder writes `dst + varint(capacity_hint)` — handler
            // reads the varint regardless of which IR variant produced
            // it, so decoder always consumes both.  Decode to MakeSet
            // (NewSet ↔ MakeSet { capacity: 0 }).
            let dst = decode_reg(data, offset)?;
            let capacity = decode_varint(data, offset)? as u16;
            Ok(Instruction::NewSet { dst, capacity_hint: capacity })
        }
        Opcode::NewDeque => {
            let dst = decode_reg(data, offset)?;
            let capacity_hint = decode_varint(data, offset)? as u16;
            Ok(Instruction::NewDeque { dst, capacity_hint })
        }
        Opcode::NewRange => {
            let dst = decode_reg(data, offset)?;
            let start = decode_reg(data, offset)?;
            let end = decode_reg(data, offset)?;
            let inclusive = decode_u8(data, offset)? != 0;
            Ok(Instruction::NewRange {
                dst,
                start,
                end,
                inclusive,
            })
        }
        Opcode::SetInsert => {
            let set = decode_reg(data, offset)?;
            let elem = decode_reg(data, offset)?;
            Ok(Instruction::SetInsert { set, elem })
        }
        Opcode::SetContains => {
            let dst = decode_reg(data, offset)?;
            let set = decode_reg(data, offset)?;
            let elem = decode_reg(data, offset)?;
            Ok(Instruction::SetContains { dst, set, elem })
        }
        Opcode::SetRemove => {
            let set = decode_reg(data, offset)?;
            let elem = decode_reg(data, offset)?;
            Ok(Instruction::SetRemove { set, elem })
        }

        // ---------- V-LLSI system ----------
        Opcode::SyscallLinux => {
            let dst = decode_reg(data, offset)?;
            let num = decode_reg(data, offset)?;
            let a1 = decode_reg(data, offset)?;
            let a2 = decode_reg(data, offset)?;
            let a3 = decode_reg(data, offset)?;
            let a4 = decode_reg(data, offset)?;
            let a5 = decode_reg(data, offset)?;
            let a6 = decode_reg(data, offset)?;
            Ok(Instruction::SyscallLinux {
                dst,
                num,
                a1,
                a2,
                a3,
                a4,
                a5,
                a6,
            })
        }
        Opcode::Mmap => {
            let dst = decode_reg(data, offset)?;
            let addr = decode_reg(data, offset)?;
            let len = decode_reg(data, offset)?;
            let prot = decode_reg(data, offset)?;
            let flags = decode_reg(data, offset)?;
            let fd = decode_reg(data, offset)?;
            let mmap_offset = decode_reg(data, offset)?;
            Ok(Instruction::Mmap {
                dst,
                addr,
                len,
                prot,
                flags,
                fd,
                offset: mmap_offset,
            })
        }
        Opcode::Munmap => {
            let dst = decode_reg(data, offset)?;
            let addr = decode_reg(data, offset)?;
            let len = decode_reg(data, offset)?;
            Ok(Instruction::Munmap { dst, addr, len })
        }
        Opcode::IoSubmit => {
            let dst = decode_reg(data, offset)?;
            let engine = decode_reg(data, offset)?;
            let ops = decode_reg(data, offset)?;
            Ok(Instruction::IoSubmit { dst, engine, ops })
        }
        Opcode::IoPoll => {
            let dst = decode_reg(data, offset)?;
            let engine = decode_reg(data, offset)?;
            let timeout = decode_reg(data, offset)?;
            Ok(Instruction::IoPoll {
                dst,
                engine,
                timeout,
            })
        }

        // ---------- Structured concurrency (Nursery) ----------
        Opcode::NurseryInit => {
            let dst = decode_reg(data, offset)?;
            Ok(Instruction::NurseryInit { dst })
        }
        Opcode::NurseryConfig => {
            // NurseryConfig wire format:
            //   `[opcode][reg:nursery][varint:config_type][reg:value]`
            // config_type (0=Timeout, 1=MaxTasks, 2=ErrorBehavior,
            // 3=Enter, 4=Exit) selects which IR variant the bytes
            // round-trip back into.  Enter/Exit ignore the value reg
            // (encoder writes the nursery reg as a placeholder) so we
            // accept and discard it during decode.
            let nursery = decode_reg(data, offset)?;
            let config_type = decode_varint(data, offset)?;
            let value = decode_reg(data, offset)?;
            match config_type {
                0 => Ok(Instruction::NurserySetTimeout {
                    nursery,
                    timeout: value,
                }),
                1 => Ok(Instruction::NurserySetMaxTasks {
                    nursery,
                    max_tasks: value,
                }),
                2 => Ok(Instruction::NurserySetErrorBehavior {
                    nursery,
                    behavior: value,
                }),
                3 => Ok(Instruction::NurseryEnter { nursery }),
                4 => Ok(Instruction::NurseryExit { nursery }),
                _ => Ok(Instruction::Raw {
                    opcode,
                    data: vec![],
                }),
            }
        }
        Opcode::NurserySpawn => {
            let dst = decode_reg(data, offset)?;
            let nursery = decode_reg(data, offset)?;
            let task = decode_reg(data, offset)?;
            Ok(Instruction::NurserySpawn { dst, nursery, task })
        }
        Opcode::NurseryAwait => {
            // Encoder order: success-reg first, then nursery.
            let success = decode_reg(data, offset)?;
            let nursery = decode_reg(data, offset)?;
            Ok(Instruction::NurseryAwaitAll { nursery, success })
        }
        Opcode::NurseryError => {
            let dst = decode_reg(data, offset)?;
            let nursery = decode_reg(data, offset)?;
            Ok(Instruction::NurseryGetError { nursery, dst })
        }
        Opcode::NurseryCancel => {
            let nursery = decode_reg(data, offset)?;
            Ok(Instruction::NurseryCancel { nursery })
        }

        // ---------- Cubical type theory (0xDE) ----------
        // Format: `opcode + sub_op:u8 + dst:reg + args_len:u8 + args:reg[N]`.
        // Registers use the canonical variable-width encoding (T0420) — the
        // same one the interpreter's `read_cubical_args` has always read with.
        // The family is not length-prefixed by design: all its arms funnel
        // through that single helper, so no arm can miscount relative to
        // another, and this decoder mirrors the layout exactly to keep
        // sequential decoding through the linker in sync.
        Opcode::CubicalExtended => {
            let sub_op = decode_u8(data, offset)?;
            let dst = decode_reg(data, offset)?;
            let args_len = decode_u8(data, offset)? as usize;
            let mut args = decode_vec_with_capacity(args_len, data, *offset);
            for _ in 0..args_len {
                args.push(decode_reg(data, offset)?);
            }
            Ok(Instruction::CubicalExtended { sub_op, dst, args })
        }


        // ====================================================================
        // Reserved Opcodes
        // ====================================================================
        _ => Ok(Instruction::Raw {
            opcode,
            data: vec![],
        }),
    }
}

// ============================================================================
// Decoding Helpers
// ============================================================================

/// Allocate a decode buffer for a length that came OUT OF THE BYTE
/// STREAM — i.e. one an attacker (or a corrupt archive) chooses.
///
/// Reserving directly on such a length lets a handful of bytes request
/// a multi-terabyte allocation: the process dies in
/// `handle_alloc_error` with SIGABRT instead of returning the decode
/// error every caller here is written to handle. Since every element
/// of these vectors occupies at least one byte on the wire, the
/// remaining input is a hard upper bound on how many can actually
/// follow — capping the reservation by it costs nothing for
/// well-formed input (still a single allocation) and makes a lie about
/// the length harmless.
///
/// THE one allocation authority for stream-derived lengths in this
/// decoder; `Vec::with_capacity(<decoded length>)` must not appear
/// again (pinned by `test_overflow_protection_in_vec_decode`).
#[inline]
fn decode_vec_with_capacity<T>(count: usize, data: &[u8], offset: usize) -> Vec<T> {
    let max_possible = data.len().saturating_sub(offset);
    Vec::with_capacity(count.min(max_possible))
}

/// Decodes a vector of registers.
#[inline]
fn decode_reg_vec(data: &[u8], offset: &mut usize) -> VbcResult<Vec<Reg>> {
    let count = decode_varint(data, offset)? as usize;
    let mut regs = decode_vec_with_capacity(count, data, *offset);
    for _ in 0..count {
        regs.push(decode_reg(data, offset)?);
    }
    Ok(regs)
}

/// Decodes an optional register.
#[inline]
fn decode_optional_reg(data: &[u8], offset: &mut usize) -> VbcResult<Option<Reg>> {
    let flag = decode_u8(data, offset)?;
    if flag == 0 {
        Ok(None)
    } else {
        Ok(Some(decode_reg(data, offset)?))
    }
}

/// Decode `n` register operands of a generic `Opcode::Extended` sub-op,
/// capturing their raw short/long bytes and advancing the stream.
///
/// `Instruction::Extended` carries operands with NO length prefix — the sub-op
/// alone determines the count (see the encoder in `encode_instruction`).  So,
/// like the `ProcessExit` arm, any sub-op that carries register operands must
/// decode them explicitly here: this both advances the stream past them and
/// preserves them across the archive decode→re-encode round-trip (and for AOT
/// lowering / disassembly).  Each register is one byte in short form, or two
/// bytes when the high bit of the first byte is set (the same scheme the
/// codegen emits).
fn decode_extended_reg_operands(
    data: &[u8],
    offset: &mut usize,
    n: usize,
) -> VbcResult<Vec<u8>> {
    let mut operands = Vec::with_capacity(n * 2);
    for _ in 0..n {
        let first = decode_u8(data, offset)?;
        operands.push(first);
        if first & 0x80 != 0 {
            operands.push(decode_u8(data, offset)?);
        }
    }
    Ok(operands)
}

/// Decodes a TypeRef.
///
/// Matches the encoding in encode_type_ref:
/// - 0x00: Concrete(TypeId)
/// - 0x01: Generic(TypeParamId)
/// - 0x02: Instantiated { base, args }
/// - 0x03: Function { params, return_type, contexts }
/// - 0x04: Reference { inner, mutability, tier }
/// - 0x05: Tuple(elems)
/// - 0x06: Array { element, length }
/// - 0x07: Slice(inner)
/// - 0x08: rejected legacy unscoped rank-2 function
/// - 0x0C: scoped Rank2Function { type_param_count, params, return_type, contexts }
/// - 0x09: Legacy plain associated projection (read-only)
/// - 0x0E: AssociatedProjection { base, qualifier, assoc, args }
/// - 0x0A: ConstValue(i64) — const-generic value argument
pub(crate) fn decode_type_ref(data: &[u8], offset: &mut usize) -> VbcResult<TypeRef> {
    let mut remaining = crate::types::MAX_TYPE_REF_NODES;
    decode_type_ref_scoped(data, offset, 0, &mut remaining)
}

#[inline]
fn decode_type_id(data: &[u8], offset: &mut usize) -> VbcResult<TypeId> {
    u32::try_from(decode_varint(data, offset)?)
        .map(TypeId)
        .map_err(|_| VbcError::Deserialization("type identity exceeds its wire bound".into()))
}

/// Each child, context key or name byte consumes at least one byte. Bound
/// the count before a host-size conversion, reservation or slice addition.
#[inline]
fn decode_type_count(data: &[u8], offset: &mut usize) -> VbcResult<usize> {
    let count = decode_varint(data, offset)?;
    if count > (data.len() - *offset) as u64 {
        return Err(VbcError::Deserialization("type operand count exceeds available bytes".into()));
    }
    Ok(count as usize)
}

fn decode_type_contexts(
    data: &[u8],
    offset: &mut usize,
) -> VbcResult<smallvec::SmallVec<[ContextRef; 2]>> {
    let count = decode_type_count(data, offset)?;
    let mut contexts = smallvec::SmallVec::with_capacity(count.min(16));
    for _ in 0..count {
        contexts.push(ContextRef(decode_context_key(data, offset)?));
    }
    Ok(contexts)
}

fn decode_type_ref_scoped(
    data: &[u8],
    offset: &mut usize,
    depth: usize,
    remaining: &mut usize,
) -> VbcResult<TypeRef> {
    if depth >= crate::types::MAX_TYPE_REF_DEPTH || *remaining == 0 {
        return Err(VbcError::Deserialization(
            "type reference exceeds structural resource limit".into(),
        ));
    }
    *remaining -= 1;
    let discriminant = decode_u8(data, offset)?;

    match discriminant {
        CONCRETE_TYPE_TAG => Ok(TypeRef::Concrete(decode_type_id(data, offset)?)),
        0x01 => {
            // Generic(TypeParamId)
            let id = u16::try_from(decode_varint(data, offset)?).map_err(|_| VbcError::InvalidTypeRef {
                offset: (*offset - 1) as u32, discriminant,
            })?;
            Ok(TypeRef::Generic(TypeParamId(id)))
        }
        0x02 => {
            // Instantiated { base, args }
            let base = decode_type_id(data, offset)?;
            let arg_count = decode_type_count(data, offset)?;
            let mut args = decode_vec_with_capacity(arg_count.min(*remaining), data, *offset);
            for _ in 0..arg_count {
                args.push(decode_type_ref_scoped(data, offset, depth + 1, remaining)?);
            }
            Ok(TypeRef::Instantiated { base, args })
        }
        0x03 | 0x13 => {
            // Function { params, return_type, contexts }
            let param_count = decode_type_count(data, offset)?;
            let mut params = decode_vec_with_capacity(param_count.min(*remaining), data, *offset);
            for _ in 0..param_count {
                params.push(decode_type_ref_scoped(data, offset, depth + 1, remaining)?);
            }
            let return_type = Box::new(decode_type_ref_scoped(data, offset, depth + 1, remaining)?);
            let contexts = decode_type_contexts(data, offset)?;
            Ok(TypeRef::Function {
                is_async: discriminant & 0x10 != 0,
                params,
                return_type,
                contexts,
            })
        }
        0x04 => {
            // Reference { inner, mutability, tier }
            let inner = Box::new(decode_type_ref_scoped(data, offset, depth + 1, remaining)?);
            let mutability_byte = decode_u8(data, offset)?;
            let tier_byte = decode_u8(data, offset)?;
            let mutability = match mutability_byte {
                0 => Mutability::Immutable,
                1 => Mutability::Mutable,
                _ => return Err(VbcError::Deserialization("invalid reference mutability in type operand".into())),
            };
            let tier = match tier_byte {
                0 => CbgrTier::Tier0,
                1 => CbgrTier::Tier1,
                2 => CbgrTier::Tier2,
                _ => return Err(VbcError::Deserialization("invalid reference tier in type operand".into())),
            };
            Ok(TypeRef::Reference {
                inner,
                mutability,
                tier,
            })
        }
        0x05 => {
            // Tuple(elems)
            let elem_count = decode_type_count(data, offset)?;
            let mut elems = decode_vec_with_capacity(elem_count.min(*remaining), data, *offset);
            for _ in 0..elem_count {
                elems.push(decode_type_ref_scoped(data, offset, depth + 1, remaining)?);
            }
            Ok(TypeRef::Tuple(elems))
        }
        0x06 => {
            // Array { element, length }
            let element = Box::new(decode_type_ref_scoped(data, offset, depth + 1, remaining)?);
            let length = decode_varint(data, offset)?;
            Ok(TypeRef::Array { element, length })
        }
        0x07 => {
            // Slice(inner)
            let inner = Box::new(decode_type_ref_scoped(data, offset, depth + 1, remaining)?);
            Ok(TypeRef::Slice(inner))
        }
        0x0C | 0x1C => {
            // Explicit scoped binders. Legacy 0x08 must never be reinterpreted.
            let type_param_count = u16::try_from(decode_varint(data, offset)?).map_err(|_| VbcError::InvalidTypeRef {
                offset: (*offset - 1) as u32, discriminant,
            })?;
            let param_count = decode_type_count(data, offset)?;
            let mut params = decode_vec_with_capacity(param_count.min(*remaining), data, *offset);
            for _ in 0..param_count {
                params.push(decode_type_ref_scoped(data, offset, depth + 1, remaining)?);
            }
            let return_type = Box::new(decode_type_ref_scoped(data, offset, depth + 1, remaining)?);
            let contexts = decode_type_contexts(data, offset)?;
            Ok(TypeRef::Rank2Function {
                is_async: discriminant & 0x10 != 0,
                type_param_count,
                params,
                return_type,
                contexts,
            })
        }
        0x09 => {
            // AssociatedProjection { base, assoc }
            let base = Box::new(decode_type_ref_scoped(data, offset, depth + 1, remaining)?);
            let len = decode_type_count(data, offset)?;
            let assoc = String::from_utf8_lossy(&data[*offset..*offset + len]).into_owned();
            *offset += len;
            Ok(TypeRef::AssociatedProjection { base, assoc, qualifier: None, args: Vec::new() })
        }
        0x0E => {
            let base = Box::new(decode_type_ref_scoped(data, offset, depth + 1, remaining)?);
            let qualifier = match decode_u8(data, offset)? {
                0 => None,
                1 => {
                    let protocol = u32::try_from(decode_varint(data, offset)?)
                        .map_err(|_| VbcError::InvalidTypeRef { offset: *offset as u32, discriminant })?;
                    Some(crate::types::ProtocolApplication {
                        protocol: crate::types::ProtocolId(protocol),
                        args: decode_application_arguments(data, offset, depth + 1, remaining)?,
                    })
                }
                _ => return Err(VbcError::InvalidTypeRef { offset: *offset as u32, discriminant }),
            };
            let length = usize::try_from(decode_varint(data, offset)?)
                .map_err(|_| VbcError::InvalidTypeRef { offset: *offset as u32, discriminant })?;
            let end = offset.checked_add(length).filter(|end| *end <= data.len())
                .ok_or(VbcError::InvalidTypeRef { offset: *offset as u32, discriminant })?;
            let assoc = std::str::from_utf8(&data[*offset..end])
                .map_err(|_| VbcError::InvalidTypeRef { offset: *offset as u32, discriminant })?.to_owned();
            *offset = end;
            let args = decode_application_arguments(data, offset, depth + 1, remaining)?;
            if assoc.is_empty() { return Err(VbcError::InvalidTypeRef { offset: *offset as u32, discriminant }); }
            Ok(TypeRef::AssociatedProjection { base, qualifier, assoc, args })
        }
        0x10 => {
            let count = decode_dynamic_count(data, offset, remaining)?;
            let bounds = (0..count).map(|_| decode_protocol_application(data, offset, depth + 1, remaining))
                .collect::<VbcResult<_>>()?;
            let count = decode_dynamic_count(data, offset, remaining)?;
            let mut bindings = verum_common::List::new();
            for _ in 0..count {
                let owner = decode_protocol_application(data, offset, depth + 1, remaining)?;
                let length = usize::try_from(decode_varint(data, offset)?)
                    .map_err(|_| VbcError::InvalidTypeRef {offset: *offset as u32, discriminant})?;
                let end = offset.checked_add(length).filter(|end| *end <= data.len())
                    .ok_or(VbcError::InvalidTypeRef {offset: *offset as u32, discriminant})?;
                let member = std::str::from_utf8(&data[*offset..end])
                    .map_err(|_| VbcError::InvalidTypeRef {offset: *offset as u32, discriminant})?.into();
                *offset = end;
                let value = decode_type_ref_scoped(data, offset, depth + 1, remaining)?;
                bindings.push(crate::types::DynamicAssociatedBinding {owner, member, value});
            }
            Ok(TypeRef::Dynamic(crate::types::DynamicProtocolType {bounds, bindings}))
        }
        0x0F => crate::const_sequence::ConstSequence::decode(data, offset).map(TypeRef::ConstSequence),
        0x0A => {
            // ConstValue(i64) — CONST-GENERIC-VALUE-CARRY-1
            let v = decode_varint(data, offset)? as i64;
            Ok(TypeRef::ConstValue(v))
        }
        0x0D => {
            let owner = u32::try_from(decode_varint(data, offset)?)
                .map_err(|_| VbcError::InvalidTypeRef { offset: *offset as u32, discriminant })?;
            let ordinal = u32::try_from(decode_varint(data, offset)?)
                .map_err(|_| VbcError::InvalidTypeRef { offset: *offset as u32, discriminant })?;
            Ok(TypeRef::RecordFieldProjection { owner: TypeId(owner), ordinal })
        }
        _ => Err(VbcError::InvalidTypeRef {
            offset: *offset as u32 - 1,
            discriminant,
        }),
    }
}

fn decode_application_arguments(
    data: &[u8],
    offset: &mut usize,
    depth: usize,
    remaining: &mut usize,
) -> VbcResult<Vec<TypeRef>> {
    let count = decode_varint(data, offset)?;
    if count > crate::types::MAX_TYPE_APPLICATION_ARGUMENTS as u64 {
        return Err(VbcError::TableTooLarge { field: "type_application_args",
            count: count.min(u64::from(u32::MAX)) as u32,
            max: crate::types::MAX_TYPE_APPLICATION_ARGUMENTS as u32 });
    }
    (0..count)
        .map(|_| decode_type_ref_scoped(data, offset, depth, remaining))
        .collect()
}

fn decode_dynamic_count(
    data: &[u8],
    offset: &mut usize,
    remaining: &mut usize,
) -> VbcResult<usize> {
    let count = decode_varint(data, offset)?;
    if count > *remaining as u64 {
        return Err(VbcError::Deserialization(
            "dynamic protocol exceeds structural resource limit".into(),
        ));
    }
    *remaining -= count as usize;
    Ok(count as usize)
}

fn decode_protocol_application(
    data: &[u8],
    offset: &mut usize,
    depth: usize,
    remaining: &mut usize,
) -> VbcResult<crate::types::ProtocolApplication> {
    let protocol = u32::try_from(decode_varint(data, offset)?)
        .map_err(|_| VbcError::Deserialization("invalid protocol identity".into()))?;
    let args = decode_application_arguments(data, offset, depth, remaining)?;
    Ok(crate::types::ProtocolApplication {
        protocol: crate::types::ProtocolId(protocol),
        args,
    })
}

/// Decodes a binary integer instruction.
#[inline]
fn decode_binary_i(data: &[u8], offset: &mut usize, op: BinaryIntOp) -> VbcResult<Instruction> {
    let dst = decode_reg(data, offset)?;
    let a = decode_reg(data, offset)?;
    let b = decode_reg(data, offset)?;
    Ok(Instruction::BinaryI { op, dst, a, b })
}

/// Decodes a binary float instruction.
#[inline]
fn decode_binary_f(data: &[u8], offset: &mut usize, op: BinaryFloatOp) -> VbcResult<Instruction> {
    let dst = decode_reg(data, offset)?;
    let a = decode_reg(data, offset)?;
    let b = decode_reg(data, offset)?;
    Ok(Instruction::BinaryF { op, dst, a, b })
}

/// Decodes a binary generic instruction.
#[inline]
fn decode_binary_g(data: &[u8], offset: &mut usize, op: BinaryGenericOp) -> VbcResult<Instruction> {
    let dst = decode_reg(data, offset)?;
    let a = decode_reg(data, offset)?;
    let b = decode_reg(data, offset)?;
    let protocol_id = decode_varint(data, offset)? as u32;
    Ok(Instruction::BinaryG {
        op,
        dst,
        a,
        b,
        protocol_id,
    })
}

/// Decodes a unary integer instruction.
#[inline]
fn decode_unary_i(data: &[u8], offset: &mut usize, op: UnaryIntOp) -> VbcResult<Instruction> {
    let dst = decode_reg(data, offset)?;
    let src = decode_reg(data, offset)?;
    Ok(Instruction::UnaryI { op, dst, src })
}

/// Decodes a bitwise instruction.
#[inline]
fn decode_bitwise(data: &[u8], offset: &mut usize, op: BitwiseOp) -> VbcResult<Instruction> {
    let dst = decode_reg(data, offset)?;
    let a = decode_reg(data, offset)?;
    let b = decode_reg(data, offset)?;
    Ok(Instruction::Bitwise { op, dst, a, b })
}

/// Decodes an integer comparison instruction.
#[inline]
fn decode_cmp_i(data: &[u8], offset: &mut usize, op: CompareOp) -> VbcResult<Instruction> {
    let dst = decode_reg(data, offset)?;
    let a = decode_reg(data, offset)?;
    let b = decode_reg(data, offset)?;
    Ok(Instruction::CmpI { op, dst, a, b })
}

/// Decodes a float comparison instruction.
#[inline]
fn decode_cmp_f(data: &[u8], offset: &mut usize, op: CompareOp) -> VbcResult<Instruction> {
    let dst = decode_reg(data, offset)?;
    let a = decode_reg(data, offset)?;
    let b = decode_reg(data, offset)?;
    Ok(Instruction::CmpF { op, dst, a, b })
}

/// Decodes a fused compare-and-jump instruction.
#[inline]
fn decode_jmp_cmp(data: &[u8], offset: &mut usize, op: CompareOp) -> VbcResult<Instruction> {
    let a = decode_reg(data, offset)?;
    let b = decode_reg(data, offset)?;
    let offset_val = decode_branch_offset(data, offset)?;
    Ok(Instruction::JmpCmp {
        op,
        a,
        b,
        offset: offset_val,
    })
}

// ============================================================================
// Opcode Mapping Helpers
// ============================================================================

/// Maps BinaryIntOp to Opcode.
fn binary_int_op_to_opcode(op: BinaryIntOp) -> Opcode {
    match op {
        BinaryIntOp::Add => Opcode::AddI,
        BinaryIntOp::Sub => Opcode::SubI,
        BinaryIntOp::Mul => Opcode::MulI,
        BinaryIntOp::Div => Opcode::DivI,
        BinaryIntOp::Mod => Opcode::ModI,
        BinaryIntOp::Pow => Opcode::PowI,
        BinaryIntOp::UDiv => Opcode::UDivI,
        BinaryIntOp::UMod => Opcode::UModI,
    }
}

/// Maps BinaryFloatOp to Opcode.
fn binary_float_op_to_opcode(op: BinaryFloatOp) -> Opcode {
    match op {
        BinaryFloatOp::Add => Opcode::AddF,
        BinaryFloatOp::Sub => Opcode::SubF,
        BinaryFloatOp::Mul => Opcode::MulF,
        BinaryFloatOp::Div => Opcode::DivF,
        BinaryFloatOp::Pow => Opcode::PowF,
        BinaryFloatOp::Mod => Opcode::ModF,
    }
}

/// Maps BinaryGenericOp to Opcode.
fn binary_generic_op_to_opcode(op: BinaryGenericOp) -> Opcode {
    match op {
        BinaryGenericOp::Add => Opcode::AddG,
        BinaryGenericOp::Sub => Opcode::SubG,
        BinaryGenericOp::Mul => Opcode::MulG,
        BinaryGenericOp::Div => Opcode::DivG,
    }
}

/// Maps UnaryIntOp to Opcode.
fn unary_int_op_to_opcode(op: UnaryIntOp) -> Opcode {
    match op {
        UnaryIntOp::Neg => Opcode::NegI,
        UnaryIntOp::Abs => Opcode::AbsI,
        UnaryIntOp::Inc => Opcode::Inc,
        UnaryIntOp::Dec => Opcode::Dec,
    }
}

/// Maps BitwiseOp to Opcode.
fn bitwise_op_to_opcode(op: BitwiseOp) -> Opcode {
    match op {
        BitwiseOp::And => Opcode::Band,
        BitwiseOp::Or => Opcode::Bor,
        BitwiseOp::Xor => Opcode::Bxor,
        BitwiseOp::Not => Opcode::Bnot,
        BitwiseOp::Shl => Opcode::Shl,
        BitwiseOp::Shr => Opcode::Shr,
        BitwiseOp::Ushr => Opcode::Ushr,
    }
}

/// Maps CompareOp for integer comparison to Opcode.
fn cmp_int_op_to_opcode(op: CompareOp) -> Opcode {
    match op {
        CompareOp::Eq => Opcode::EqI,
        CompareOp::Ne => Opcode::NeI,
        CompareOp::Lt => Opcode::LtI,
        CompareOp::Le => Opcode::LeI,
        CompareOp::Gt => Opcode::GtI,
        CompareOp::Ge => Opcode::GeI,
    }
}

/// Maps CompareOp for float comparison to Opcode.
fn cmp_float_op_to_opcode(op: CompareOp) -> Opcode {
    match op {
        CompareOp::Eq => Opcode::EqF,
        CompareOp::Ne => Opcode::NeF,
        CompareOp::Lt => Opcode::LtF,
        CompareOp::Le => Opcode::LeF,
        CompareOp::Gt => Opcode::GtF,
        CompareOp::Ge => Opcode::GeF,
    }
}

/// Maps CompareOp for fused compare-and-jump to Opcode.
fn jmp_cmp_op_to_opcode(op: CompareOp) -> Opcode {
    match op {
        CompareOp::Eq => Opcode::JmpEq,
        CompareOp::Ne => Opcode::JmpNe,
        CompareOp::Lt => Opcode::JmpLt,
        CompareOp::Le => Opcode::JmpLe,
        CompareOp::Gt => Opcode::JmpGt,
        CompareOp::Ge => Opcode::JmpGe,
    }
}

// ============================================================================
// Utility Functions
// ============================================================================

/// Encodes a sequence of instructions.
pub fn encode_instructions(instructions: &[Instruction], output: &mut Vec<u8>) -> usize {
    let start_len = output.len();
    for instr in instructions {
        encode_instruction(instr, output);
    }
    output.len() - start_len
}

/// Decodes a sequence of instructions from bytecode.
pub fn decode_instructions(data: &[u8]) -> VbcResult<Vec<Instruction>> {
    let mut instructions = Vec::new();
    let mut offset = 0;

    while offset < data.len() {
        let instr = decode_instruction(data, &mut offset)?;
        instructions.push(instr);
    }

    Ok(instructions)
}

/// Calculates the encoded size of an instruction without encoding it.
pub fn instruction_size(instr: &Instruction) -> usize {
    // Encode to a temporary buffer and return length
    let mut buf = Vec::with_capacity(32);
    encode_instruction(instr, &mut buf)
}

// One inventory for inspection and relocation. Match ergonomics give the
// visitor a shared or mutable offset as appropriate, including switch arms.
macro_rules! control_offsets {
    ($instruction:expr, $visit:ident) => {
        match $instruction {
            Instruction::Jmp { offset }
            | Instruction::JmpIf { offset, .. }
            | Instruction::JmpNot { offset, .. }
            | Instruction::JmpCmp { offset, .. } => $visit(offset),
            Instruction::TryBegin { handler_offset } => $visit(handler_offset),
            Instruction::Guard { deopt_offset, .. } => $visit(deopt_offset),
            Instruction::CtxProvide { body_offset, .. }
            | Instruction::ProvideContextMethods { body_offset, .. } => $visit(body_offset),
            Instruction::Switch { default_offset, cases, .. } => {
                $visit(default_offset);
                for (_, offset) in cases {
                    $visit(offset);
                }
            }
            _ => {}
        }
    };
}

/// Read destinations in wire order without cloning the instruction or its cases.
pub(crate) fn visit_control_offsets(instruction: &Instruction, mut visit: impl FnMut(i32)) {
    let mut read = |offset: &i32| visit(*offset);
    control_offsets!(instruction, read);
}

/// Transform each relative destination in wire order, including every switch arm.
pub(crate) fn map_control_offsets(instruction: &mut Instruction, mut map: impl FnMut(i32) -> i32) {
    let mut rewrite = |offset: &mut i32| *offset = map(*offset);
    control_offsets!(instruction, rewrite);
}

/// Converts BYTE-level jump offsets back to instruction-INDEX offsets —
/// the exact inverse of [`fixup_jump_offsets`].
///
/// Freshly decoded archive/merged bytecode carries byte-form offsets
/// (that is what was serialised).  Structural rewriting — id remaps
/// that change operand VARINT WIDTHS (mono L1-WIDTH #44, archive body
/// import) — must convert to index form first, transform, then
/// re-encode via [`fixup_jump_offsets`] so byte offsets are recomputed
/// against the NEW widths.  This is the single canonical authority;
/// per-consumer copies are delegates.
///
/// A jump whose byte target does not land exactly on an instruction
/// boundary is left untouched (defensive: the caller's decode already
/// proved boundaries for everything it will re-encode).
pub fn jump_offsets_to_instr_indices(instructions: &mut [Instruction]) {
    // Previously validated bodies already have proven byte destinations.
    let _ = checked_jump_offsets_to_instr_indices(instructions);
}

/// Check every wire target before relocating any operand widths.
pub(crate) fn checked_jump_offsets_to_instr_indices(
    instructions: &mut [Instruction],
) -> Result<(), usize> {

    let mut byte_offsets: Vec<usize> = Vec::with_capacity(instructions.len() + 1);
    let mut scratch = Vec::new();
    let mut cur = 0usize;
    for instr in instructions.iter() {
        byte_offsets.push(cur);
        scratch.clear();
        cur += encode_instruction(instr, &mut scratch);
    }
    byte_offsets.push(cur); // end sentinel: "jump past last instruction"
    resolve_control_targets(instructions, &byte_offsets)
}

/// Decode for relocation from the actual wire boundaries, before changing
/// any variable-width operand. Re-encoding decoded values cannot recover
/// the source widths when a valid operand used a non-minimal spelling.
pub fn decode_relocatable(data: &[u8]) -> VbcResult<Vec<Instruction>> {
    let mut instructions = Vec::new();
    let mut positions = verum_common::List::new();
    let mut offset = 0;
    while offset < data.len() {
        positions.push(offset);
        instructions.push(decode_instruction(data, &mut offset)?);
    }
    positions.push(offset);
    resolve_control_targets(&mut instructions, positions.as_slice())
        .map_err(|offset| VbcError::InvalidInstructionEncoding {
            offset,
            reason: "invalid control target in relocatable body".into(),
        })?;
    Ok(instructions)
}

pub(crate) fn resolve_control_targets(instructions: &mut [Instruction], byte_offsets: &[usize]) -> Result<(), usize> {
    let byte_to_idx = |byte: i64| -> Option<i32> {
        if byte < 0 {
            return None;
        }
        byte_offsets
            .binary_search(&(byte as usize))
            .ok()
            .map(|idx| idx as i32)
    };
    let mut invalid = None;
    for idx in 0..instructions.len() {
        let instr_end = byte_offsets[idx + 1] as i64;
        let convert = |byte_off: i32| -> Option<i32> {
            byte_to_idx(instr_end + byte_off as i64).map(|t| t - idx as i32)
        };
        map_control_offsets(&mut instructions[idx], |offset| {
            convert(offset).unwrap_or_else(|| {
                invalid.get_or_insert(byte_offsets[idx]);
                offset
            })
        });
    }
    invalid.map_or(Ok(()), Err)
}

/// Converts instruction-level jump offsets to byte-level offsets.
///
/// The codegen produces instructions with jump offsets in terms of instruction
/// indices, but the interpreter expects byte offsets. This function converts
/// all jump offsets to byte offsets.
///
/// This uses an iterative approach because changing jump offsets can change
/// instruction sizes (varints), which in turn affects other offsets.
pub fn fixup_jump_offsets(instructions: &mut [Instruction]) {
    // Start valid displacements at their shortest encoding. Increasing any
    // instruction's width can only increase the magnitude of a displacement
    // spanning it. Every signed i32 varint has at most five bytes.
    relocation::apply(instructions);
}

/// Encodes instructions with proper jump offset fixup.
///
/// This is the preferred way to encode instructions as it handles
/// the conversion from instruction-level to byte-level jump offsets.
pub fn encode_instructions_with_fixup(instructions: &[Instruction], output: &mut Vec<u8>) -> usize {
    let start = output.len();
    RelocationLayout::default().append(instructions, output);
    output.len() - start
}

// ============================================================================
// TryFrom implementations for enum conversions
// ============================================================================

impl TryFrom<u8> for UnaryFloatOp {
    type Error = ();

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        match value {
            0 => Ok(UnaryFloatOp::Neg),
            1 => Ok(UnaryFloatOp::Abs),
            2 => Ok(UnaryFloatOp::Sqrt),
            3 => Ok(UnaryFloatOp::Exp),
            4 => Ok(UnaryFloatOp::Log),
            5 => Ok(UnaryFloatOp::Sin),
            6 => Ok(UnaryFloatOp::Cos),
            7 => Ok(UnaryFloatOp::Tan),
            8 => Ok(UnaryFloatOp::Floor),
            9 => Ok(UnaryFloatOp::Ceil),
            10 => Ok(UnaryFloatOp::Round),
            11 => Ok(UnaryFloatOp::Asin),
            12 => Ok(UnaryFloatOp::Acos),
            13 => Ok(UnaryFloatOp::Atan),
            14 => Ok(UnaryFloatOp::Sinh),
            15 => Ok(UnaryFloatOp::Cosh),
            16 => Ok(UnaryFloatOp::Tanh),
            17 => Ok(UnaryFloatOp::Asinh),
            18 => Ok(UnaryFloatOp::Acosh),
            19 => Ok(UnaryFloatOp::Atanh),
            20 => Ok(UnaryFloatOp::Log10),
            21 => Ok(UnaryFloatOp::Log2),
            22 => Ok(UnaryFloatOp::Exp2),
            23 => Ok(UnaryFloatOp::Cbrt),
            24 => Ok(UnaryFloatOp::Expm1),
            25 => Ok(UnaryFloatOp::Ln1p),
            26 => Ok(UnaryFloatOp::Signum),
            27 => Ok(UnaryFloatOp::Trunc),
            28 => Ok(UnaryFloatOp::Fract),
            29 => Ok(UnaryFloatOp::Recip),
            _ => Err(()),
        }
    }
}

impl TryFrom<u8> for TensorDType {
    type Error = ();

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        match value {
            0x00 => Ok(TensorDType::F64),
            0x01 => Ok(TensorDType::F32),
            0x02 => Ok(TensorDType::F16),
            0x03 => Ok(TensorDType::BF16),
            0x04 => Ok(TensorDType::I64),
            0x05 => Ok(TensorDType::I32),
            0x06 => Ok(TensorDType::I16),
            0x07 => Ok(TensorDType::I8),
            0x08 => Ok(TensorDType::U64),
            0x09 => Ok(TensorDType::U32),
            0x0A => Ok(TensorDType::U16),
            0x0B => Ok(TensorDType::U8),
            0x0C => Ok(TensorDType::Bool),
            0x0D => Ok(TensorDType::Complex64),
            0x0E => Ok(TensorDType::Complex128),
            _ => Err(()),
        }
    }
}

impl TryFrom<u8> for TensorBinaryOp {
    type Error = ();

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        match value {
            0x00 => Ok(TensorBinaryOp::Add),
            0x01 => Ok(TensorBinaryOp::Sub),
            0x02 => Ok(TensorBinaryOp::Mul),
            0x03 => Ok(TensorBinaryOp::Div),
            0x04 => Ok(TensorBinaryOp::Pow),
            0x05 => Ok(TensorBinaryOp::Mod),
            0x06 => Ok(TensorBinaryOp::Min),
            0x07 => Ok(TensorBinaryOp::Max),
            _ => Err(()),
        }
    }
}

impl TryFrom<u8> for TensorUnaryOp {
    type Error = ();

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        match value {
            0x00 => Ok(TensorUnaryOp::Neg),
            0x01 => Ok(TensorUnaryOp::Abs),
            0x02 => Ok(TensorUnaryOp::Sqrt),
            0x03 => Ok(TensorUnaryOp::Exp),
            0x04 => Ok(TensorUnaryOp::Log),
            0x05 => Ok(TensorUnaryOp::Sin),
            0x06 => Ok(TensorUnaryOp::Cos),
            0x07 => Ok(TensorUnaryOp::Tan),
            0x08 => Ok(TensorUnaryOp::Tanh),
            0x09 => Ok(TensorUnaryOp::Sigmoid),
            0x0A => Ok(TensorUnaryOp::Relu),
            0x0B => Ok(TensorUnaryOp::Gelu),
            0x0C => Ok(TensorUnaryOp::Silu),
            0x0D => Ok(TensorUnaryOp::Floor),
            0x0E => Ok(TensorUnaryOp::Ceil),
            0x0F => Ok(TensorUnaryOp::Round),
            0x10 => Ok(TensorUnaryOp::Sign),
            0x11 => Ok(TensorUnaryOp::Rsqrt),
            0x12 => Ok(TensorUnaryOp::Erf),
            0x13 => Ok(TensorUnaryOp::Log2),
            0x14 => Ok(TensorUnaryOp::Softplus),
            0x15 => Ok(TensorUnaryOp::Mish),
            0x16 => Ok(TensorUnaryOp::Exp2),
            0x17 => Ok(TensorUnaryOp::Expm1),
            0x18 => Ok(TensorUnaryOp::Log10),
            0x19 => Ok(TensorUnaryOp::Log1p),
            0x1A => Ok(TensorUnaryOp::Square),
            0x1B => Ok(TensorUnaryOp::Asin),
            0x1C => Ok(TensorUnaryOp::Acos),
            0x1D => Ok(TensorUnaryOp::Atan),
            0x1E => Ok(TensorUnaryOp::Sinh),
            0x1F => Ok(TensorUnaryOp::Cosh),
            0x20 => Ok(TensorUnaryOp::Asinh),
            0x21 => Ok(TensorUnaryOp::Acosh),
            0x22 => Ok(TensorUnaryOp::Atanh),
            0x23 => Ok(TensorUnaryOp::Trunc),
            0x24 => Ok(TensorUnaryOp::Erfc),
            _ => Err(()),
        }
    }
}

impl TryFrom<u8> for TensorReduceOp {
    type Error = ();

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        match value {
            0x00 => Ok(TensorReduceOp::Sum),
            0x01 => Ok(TensorReduceOp::Prod),
            0x02 => Ok(TensorReduceOp::Max),
            0x03 => Ok(TensorReduceOp::Min),
            0x04 => Ok(TensorReduceOp::Mean),
            0x05 => Ok(TensorReduceOp::Var),
            0x06 => Ok(TensorReduceOp::Std),
            0x07 => Ok(TensorReduceOp::Norm),
            0x08 => Ok(TensorReduceOp::LogSumExp),
            0x09 => Ok(TensorReduceOp::All),
            0x0A => Ok(TensorReduceOp::Any),
            _ => Err(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // ========================================================================
    // Roundtrip Tests
    // ========================================================================

    /// Test helper for roundtrip verification.
    fn test_roundtrip(instr: &Instruction) {
        let mut encoded = Vec::new();
        encode_instruction(instr, &mut encoded);

        let mut offset = 0;
        let decoded = decode_instruction(&encoded, &mut offset).expect("Failed to decode");

        assert_eq!(
            offset,
            encoded.len(),
            "Didn't consume all bytes for {:?}",
            instr
        );
        assert_eq!(
            &decoded, instr,
            "Roundtrip failed for {:?}\nEncoded: {:?}\nDecoded: {:?}",
            instr, encoded, decoded
        );
    }

    #[test]
    fn test_mov_roundtrip() {
        test_roundtrip(&Instruction::Mov {
            dst: Reg(0),
            src: Reg(1),
        });
        test_roundtrip(&Instruction::Mov {
            dst: Reg(127),
            src: Reg(128),
        });
        test_roundtrip(&Instruction::Mov {
            dst: Reg(16383),
            src: Reg(0),
        });
    }

    #[test]
    fn test_load_k_roundtrip() {
        test_roundtrip(&Instruction::LoadK {
            dst: Reg(0),
            const_id: 0,
        });
        test_roundtrip(&Instruction::LoadK {
            dst: Reg(5),
            const_id: 12345,
        });
        test_roundtrip(&Instruction::LoadK {
            dst: Reg(100),
            const_id: u32::MAX,
        });
    }

    #[test]
    fn test_load_i_roundtrip() {
        test_roundtrip(&Instruction::LoadI {
            dst: Reg(0),
            value: 0,
        });
        test_roundtrip(&Instruction::LoadI {
            dst: Reg(0),
            value: 42,
        });
        test_roundtrip(&Instruction::LoadI {
            dst: Reg(0),
            value: -42,
        });
        test_roundtrip(&Instruction::LoadI {
            dst: Reg(0),
            value: i64::MAX,
        });
        test_roundtrip(&Instruction::LoadI {
            dst: Reg(0),
            value: i64::MIN,
        });
    }

    #[test]
    fn test_load_f_roundtrip() {
        test_roundtrip(&Instruction::LoadF {
            dst: Reg(0),
            value: 0.0,
        });
        test_roundtrip(&Instruction::LoadF {
            dst: Reg(0),
            value: 3.14159265358979,
        });
        test_roundtrip(&Instruction::LoadF {
            dst: Reg(0),
            value: -1e100,
        });
        test_roundtrip(&Instruction::LoadF {
            dst: Reg(0),
            value: f64::INFINITY,
        });
    }

    #[test]
    fn test_load_bool_roundtrip() {
        test_roundtrip(&Instruction::LoadTrue { dst: Reg(0) });
        test_roundtrip(&Instruction::LoadFalse { dst: Reg(5) });
    }

    #[test]
    fn test_load_unit_roundtrip() {
        test_roundtrip(&Instruction::LoadUnit { dst: Reg(10) });
    }

    #[test]
    fn test_load_small_i_roundtrip() {
        test_roundtrip(&Instruction::LoadSmallI {
            dst: Reg(0),
            value: 0,
        });
        test_roundtrip(&Instruction::LoadSmallI {
            dst: Reg(0),
            value: 63,
        });
        test_roundtrip(&Instruction::LoadSmallI {
            dst: Reg(0),
            value: -64,
        });
    }

    #[test]
    fn test_binary_i_roundtrip() {
        for op in [
            BinaryIntOp::Add,
            BinaryIntOp::Sub,
            BinaryIntOp::Mul,
            BinaryIntOp::Div,
            BinaryIntOp::Mod,
            BinaryIntOp::Pow,
        ] {
            test_roundtrip(&Instruction::BinaryI {
                op,
                dst: Reg(0),
                a: Reg(1),
                b: Reg(2),
            });
        }
    }

    #[test]
    fn test_binary_f_roundtrip() {
        for op in [
            BinaryFloatOp::Add,
            BinaryFloatOp::Sub,
            BinaryFloatOp::Mul,
            BinaryFloatOp::Div,
            BinaryFloatOp::Pow,
            BinaryFloatOp::Mod,
        ] {
            test_roundtrip(&Instruction::BinaryF {
                op,
                dst: Reg(0),
                a: Reg(1),
                b: Reg(2),
            });
        }
    }

    #[test]
    fn test_binary_g_roundtrip() {
        // Test all generic binary operations with various protocol IDs
        for op in [
            BinaryGenericOp::Add,
            BinaryGenericOp::Sub,
            BinaryGenericOp::Mul,
            BinaryGenericOp::Div,
        ] {
            // Basic test with protocol ID 0
            test_roundtrip(&Instruction::BinaryG {
                op,
                dst: Reg(0),
                a: Reg(1),
                b: Reg(2),
                protocol_id: 0,
            });
            // Test with non-zero protocol ID
            test_roundtrip(&Instruction::BinaryG {
                op,
                dst: Reg(5),
                a: Reg(10),
                b: Reg(15),
                protocol_id: 42,
            });
            // Test with large register numbers
            test_roundtrip(&Instruction::BinaryG {
                op,
                dst: Reg(200),
                a: Reg(300),
                b: Reg(400),
                protocol_id: 1000,
            });
        }
    }

    #[test]
    fn test_binary_g_edge_cases() {
        // Test with maximum register values
        for op in [
            BinaryGenericOp::Add,
            BinaryGenericOp::Sub,
            BinaryGenericOp::Mul,
            BinaryGenericOp::Div,
        ] {
            test_roundtrip(&Instruction::BinaryG {
                op,
                dst: Reg(Reg::MAX),
                a: Reg(Reg::MAX - 1),
                b: Reg(Reg::MAX - 2),
                protocol_id: u32::MAX,
            });
        }
    }

    #[test]
    fn test_cmp_g_roundtrip() {
        // Test EqG (eq = true)
        test_roundtrip(&Instruction::CmpG {
            eq: true,
            dst: Reg(0),
            a: Reg(1),
            b: Reg(2),
            protocol_id: 0,
        });
        test_roundtrip(&Instruction::CmpG {
            eq: true,
            dst: Reg(10),
            a: Reg(20),
            b: Reg(30),
            protocol_id: 100,
        });

        // Test CmpG (eq = false, for Ord protocol)
        test_roundtrip(&Instruction::CmpG {
            eq: false,
            dst: Reg(0),
            a: Reg(1),
            b: Reg(2),
            protocol_id: 0,
        });
        test_roundtrip(&Instruction::CmpG {
            eq: false,
            dst: Reg(5),
            a: Reg(6),
            b: Reg(7),
            protocol_id: 50,
        });
    }

    #[test]
    fn test_cmp_g_edge_cases() {
        // Test with maximum values
        test_roundtrip(&Instruction::CmpG {
            eq: true,
            dst: Reg(Reg::MAX),
            a: Reg(Reg::MAX - 1),
            b: Reg(Reg::MAX - 2),
            protocol_id: u32::MAX,
        });
        test_roundtrip(&Instruction::CmpG {
            eq: false,
            dst: Reg(Reg::MAX),
            a: Reg(Reg::MAX - 1),
            b: Reg(Reg::MAX - 2),
            protocol_id: u32::MAX,
        });
    }

    #[test]
    fn test_unary_i_roundtrip() {
        for op in [
            UnaryIntOp::Neg,
            UnaryIntOp::Abs,
            UnaryIntOp::Inc,
            UnaryIntOp::Dec,
        ] {
            test_roundtrip(&Instruction::UnaryI {
                op,
                dst: Reg(0),
                src: Reg(1),
            });
        }
    }

    #[test]
    fn test_not_roundtrip() {
        test_roundtrip(&Instruction::Not {
            dst: Reg(0),
            src: Reg(1),
        });
    }

    #[test]
    fn test_bitwise_roundtrip() {
        for op in [
            BitwiseOp::And,
            BitwiseOp::Or,
            BitwiseOp::Xor,
            BitwiseOp::Not,
            BitwiseOp::Shl,
            BitwiseOp::Shr,
            BitwiseOp::Ushr,
        ] {
            test_roundtrip(&Instruction::Bitwise {
                op,
                dst: Reg(0),
                a: Reg(1),
                b: Reg(2),
            });
        }
    }

    #[test]
    fn test_cmp_i_roundtrip() {
        for op in [
            CompareOp::Eq,
            CompareOp::Ne,
            CompareOp::Lt,
            CompareOp::Le,
            CompareOp::Gt,
            CompareOp::Ge,
        ] {
            test_roundtrip(&Instruction::CmpI {
                op,
                dst: Reg(0),
                a: Reg(1),
                b: Reg(2),
            });
        }
    }

    #[test]
    fn test_cmp_f_roundtrip() {
        for op in [
            CompareOp::Eq,
            CompareOp::Ne,
            CompareOp::Lt,
            CompareOp::Le,
            CompareOp::Gt,
            CompareOp::Ge,
        ] {
            test_roundtrip(&Instruction::CmpF {
                op,
                dst: Reg(0),
                a: Reg(1),
                b: Reg(2),
            });
        }
    }

    #[test]
    fn test_jmp_roundtrip() {
        test_roundtrip(&Instruction::Jmp { offset: 0 });
        test_roundtrip(&Instruction::Jmp { offset: 100 });
        test_roundtrip(&Instruction::Jmp { offset: -100 });
        test_roundtrip(&Instruction::Jmp { offset: i32::MAX });
        test_roundtrip(&Instruction::Jmp { offset: i32::MIN });
    }

    #[test]
    fn test_jmp_if_roundtrip() {
        test_roundtrip(&Instruction::JmpIf {
            cond: Reg(0),
            offset: 10,
        });
        test_roundtrip(&Instruction::JmpNot {
            cond: Reg(5),
            offset: -20,
        });
    }

    #[test]
    fn test_jmp_cmp_roundtrip() {
        for op in [
            CompareOp::Eq,
            CompareOp::Ne,
            CompareOp::Lt,
            CompareOp::Le,
            CompareOp::Gt,
            CompareOp::Ge,
        ] {
            test_roundtrip(&Instruction::JmpCmp {
                op,
                a: Reg(1),
                b: Reg(2),
                offset: 50,
            });
        }
    }

    #[test]
    fn test_ret_roundtrip() {
        test_roundtrip(&Instruction::Ret { value: Reg(0) });
        test_roundtrip(&Instruction::RetV);
    }

    #[test]
    fn test_call_roundtrip() {
        test_roundtrip(&Instruction::Call {
            dst: Reg(0),
            func_id: 0,
            args: RegRange::new(Reg(1), 0),
        });
        test_roundtrip(&Instruction::Call {
            dst: Reg(10),
            func_id: 12345,
            args: RegRange::new(Reg(0), 5),
        });
    }

    #[test]
    fn test_tail_call_roundtrip() {
        test_roundtrip(&Instruction::TailCall {
            func_id: 42,
            args: RegRange::new(Reg(0), 3),
        });
    }

    #[test]
    fn test_new_roundtrip() {
        test_roundtrip(&Instruction::New {
            dst: Reg(0),
            type_id: 0,
            field_count: 2,
        });
        test_roundtrip(&Instruction::New {
            dst: Reg(5),
            type_id: 9999,
            field_count: 4,
        });
    }

    #[test]
    fn test_new_g_roundtrip() {
        test_roundtrip(&Instruction::NewG {
            dst: Reg(0),
            type_id: 42,
            type_args: vec![],
        });
        test_roundtrip(&Instruction::NewG {
            dst: Reg(0),
            type_id: 42,
            type_args: vec![Reg(1), Reg(2), Reg(3)],
        });
    }

    #[test]
    fn test_get_set_f_roundtrip() {
        test_roundtrip(&Instruction::GetF {
            dst: Reg(0),
            obj: Reg(1),
            field_idx: 0,
        });
        test_roundtrip(&Instruction::SetF {
            obj: Reg(1),
            field_idx: 5,
            value: Reg(2),
        });
    }

    #[test]
    fn test_get_set_e_roundtrip() {
        test_roundtrip(&Instruction::GetE {
            dst: Reg(0),
            arr: Reg(1),
            idx: Reg(2),
        });
        test_roundtrip(&Instruction::SetE {
            arr: Reg(1),
            idx: Reg(2),
            value: Reg(3),
        });
    }

    #[test]
    fn test_len_roundtrip() {
        test_roundtrip(&Instruction::Len {
            dst: Reg(0),
            arr: Reg(1),
            type_hint: 0,
        });
    }

    #[test]
    fn test_ref_deref_roundtrip() {
        test_roundtrip(&Instruction::Ref {
            dst: Reg(0),
            src: Reg(1),
        });
        test_roundtrip(&Instruction::RefMut {
            dst: Reg(0),
            src: Reg(1),
        });
        test_roundtrip(&Instruction::Deref {
            dst: Reg(0),
            ref_reg: Reg(1),
        });
        test_roundtrip(&Instruction::ChkRef { ref_reg: Reg(0) });
        for mutable in [false, true] {
            test_roundtrip(&Instruction::RefChecked {
                dst: Reg(0),
                src: Reg(1),
                mutable,
            });
            test_roundtrip(&Instruction::RefUnsafe {
                dst: Reg(256),
                src: Reg(300),
                mutable,
            });
        }
    }

    /// Typed reference splits (Pillar 1): RefLocal (0x7A) / RefObj (0x7B)
    /// must round-trip with the same operand shape as RefMut, including
    /// wide-register encodings.
    #[test]
    fn test_typed_ref_roundtrip() {
        test_roundtrip(&Instruction::RefLocal {
            dst: Reg(0),
            src: Reg(1),
        });
        test_roundtrip(&Instruction::RefObj {
            dst: Reg(0),
            src: Reg(1),
        });
        // Wide registers exercise the varint reg encoding.
        test_roundtrip(&Instruction::RefLocal {
            dst: Reg(300),
            src: Reg(4095),
        });
        test_roundtrip(&Instruction::RefObj {
            dst: Reg(300),
            src: Reg(4095),
        });
    }

    #[test]
    fn test_call_g_roundtrip() {
        test_roundtrip(&Instruction::CallG {
            dst: Reg(0),
            func_id: 100,
            type_args: vec![
                crate::types::TypeRef::Concrete(crate::types::TypeId::INT),
                crate::types::TypeRef::Concrete(crate::types::TypeId::FLOAT),
            ],
            args: RegRange::new(Reg(3), 2),
        });
    }

    #[test]
    fn test_call_v_roundtrip() {
        test_roundtrip(&Instruction::CallV {
            dst: Reg(0),
            receiver: Reg(1),
            vtable_slot: 5,
            args: RegRange::new(Reg(2), 3),
        });
    }

    #[test]
    fn test_is_as_var_roundtrip() {
        test_roundtrip(&Instruction::IsVar {
            dst: Reg(0),
            value: Reg(1),
            tag: 0,
        });
        test_roundtrip(&Instruction::AsVar {
            dst: Reg(0),
            value: Reg(1),
            tag: 5,
        });
    }

    #[test]
    fn test_pack_unpack_roundtrip() {
        test_roundtrip(&Instruction::Pack {
            dst: Reg(0),
            src_start: Reg(1),
            count: 3,
        });
        test_roundtrip(&Instruction::Unpack {
            dst_start: Reg(0),
            tuple: Reg(5),
            count: 4,
        });
    }

    #[test]
    fn test_switch_roundtrip() {
        test_roundtrip(&Instruction::Switch {
            value: Reg(0),
            default_offset: 100,
            cases: vec![],
        });
        test_roundtrip(&Instruction::Switch {
            value: Reg(0),
            default_offset: -50,
            cases: vec![(0, 10), (1, 20), (5, 30)],
        });
    }

    #[test]
    fn test_spawn_await_roundtrip() {
        test_roundtrip(&Instruction::Spawn {
            lexical_types: Vec::new(),
            dst: Reg(0),
            func_id: 42,
            args: RegRange::new(Reg(1), 2),
        });
        test_roundtrip(&Instruction::Await {
            dst: Reg(0),
            task: Reg(1),
        });
        test_roundtrip(&Instruction::Yield { value: Reg(0) });
    }

    #[test]
    fn test_select_roundtrip() {
        test_roundtrip(&Instruction::Select {
            dst: Reg(0),
            futures: vec![Reg(1), Reg(2), Reg(3)],
            handlers: vec![10, 20, 30],
        });
    }

    #[test]
    fn test_grad_roundtrip() {
        test_roundtrip(&Instruction::GradBegin {
            scope_id: 1,
            mode: GradMode::Reverse,
            wrt: vec![Reg(0), Reg(1)],
        });
        test_roundtrip(&Instruction::GradEnd {
            scope_id: 1,
            output: Reg(0),
            grad_out: Reg(1),
            grad_regs: vec![Reg(2), Reg(3)],
        });
        test_roundtrip(&Instruction::GradCheckpoint {
            id: 5,
            tensors: vec![Reg(0), Reg(1)],
        });
        test_roundtrip(&Instruction::GradAccumulate {
            dst: Reg(0),
            src: Reg(1),
        });
        test_roundtrip(&Instruction::GradStop {
            dst: Reg(0),
            src: Reg(1),
        });
    }

    #[test]
    fn test_ctx_roundtrip() {
        test_roundtrip(&Instruction::CtxGet {
            dst: Reg(0),
            ctx_type: 42,
        });
        test_roundtrip(&Instruction::CtxProvide {
            ctx_type: 42,
            value: Reg(1),
            body_offset: 100,
        });
    }

    #[test]
    fn test_debug_roundtrip() {
        test_roundtrip(&Instruction::Spec {
            reg: Reg(0),
            expected_type: 5,
        });
        test_roundtrip(&Instruction::Guard {
            reg: Reg(0),
            expected_type: 5,
            deopt_offset: 50,
        });
        test_roundtrip(&Instruction::Assert {
            cond: Reg(0),
            message_id: 10,
        });
        test_roundtrip(&Instruction::Panic { message_id: 20 });
        test_roundtrip(&Instruction::PanicValue { message: Reg(314) });
        test_roundtrip(&Instruction::Unreachable);
    }

    // Phase 4: roundtrip tests for legacy TensorNew/Binop/Unop/Matmul/
    // Reduce Instruction variants deleted along with the variants
    // themselves.  Roundtrip coverage for the canonical
    // `TensorExtended` form lives in the existing extended-op tests.

    #[test]
    fn test_tensor_flash_attention_roundtrip() {
        test_roundtrip(&Instruction::TensorFlashAttention {
            dst: Reg(0),
            q: Reg(1),
            k: Reg(2),
            v: Reg(3),
            mask: None,
            scale: Reg(4),
            causal: false,
        });
        test_roundtrip(&Instruction::TensorFlashAttention {
            dst: Reg(0),
            q: Reg(1),
            k: Reg(2),
            v: Reg(3),
            mask: Some(Reg(5)),
            scale: Reg(4),
            causal: true,
        });
    }

    #[test]
    fn test_gpu_launch_roundtrip() {
        // GpuExtended carrier form (length-prefix encoding used by all
        // extended families including GpuExtended).  The structured
        // GpuLaunch variant uses the same 0xF8 opcode but the decoder
        // always returns the carrier — so we test the carrier directly.
        use crate::instruction::GpuSubOpcode;
        let operands = vec![
            42u8, // kernel_id varint (fits in 1 byte)
            0, 1, 2, // grid regs
            3, 4, 5, // block regs
            6,    // shared_mem
            7,    // stream
            2, 8, 9, // reg_vec: count=2, r8, r9
        ];
        test_roundtrip(&Instruction::GpuExtended {
            sub_op: GpuSubOpcode::Launch as u8,
            operands,
        });
    }

    #[test]
    fn test_gpu_sync_roundtrip() {
        test_roundtrip(&Instruction::GpuSync { stream: Reg(0) });
    }

    // ========================================================================
    // Multi-instruction Sequence Tests
    // ========================================================================

    #[test]
    fn test_encode_decode_sequence() {
        let instructions = vec![
            Instruction::LoadI {
                dst: Reg(0),
                value: 10,
            },
            Instruction::LoadI {
                dst: Reg(1),
                value: 20,
            },
            Instruction::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            Instruction::Ret { value: Reg(2) },
        ];

        let mut encoded = Vec::new();
        encode_instructions(&instructions, &mut encoded);

        let decoded = decode_instructions(&encoded).expect("Failed to decode sequence");
        assert_eq!(decoded.len(), instructions.len());

        for (original, decoded) in instructions.iter().zip(decoded.iter()) {
            assert_eq!(original, decoded);
        }
    }

    #[test]
    fn test_fibonacci_sequence() {
        // A simplified Fibonacci-like computation bytecode
        let instructions = vec![
            // r0 = n (input)
            // r1 = 0 (fib_prev)
            Instruction::LoadI {
                dst: Reg(1),
                value: 0,
            },
            // r2 = 1 (fib_curr)
            Instruction::LoadI {
                dst: Reg(2),
                value: 1,
            },
            // r3 = 0 (counter)
            Instruction::LoadI {
                dst: Reg(3),
                value: 0,
            },
            // loop: if r3 >= r0 goto end
            Instruction::JmpCmp {
                op: CompareOp::Ge,
                a: Reg(3),
                b: Reg(0),
                offset: 6, // Skip to return
            },
            // r4 = r1 + r2
            Instruction::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(4),
                a: Reg(1),
                b: Reg(2),
            },
            // r1 = r2
            Instruction::Mov {
                dst: Reg(1),
                src: Reg(2),
            },
            // r2 = r4
            Instruction::Mov {
                dst: Reg(2),
                src: Reg(4),
            },
            // r3 = r3 + 1
            Instruction::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(3),
                src: Reg(3),
            },
            // goto loop
            Instruction::Jmp { offset: -5 },
            // return r2
            Instruction::Ret { value: Reg(2) },
        ];

        let mut encoded = Vec::new();
        encode_instructions(&instructions, &mut encoded);

        let decoded = decode_instructions(&encoded).expect("Failed to decode Fibonacci");
        assert_eq!(decoded.len(), instructions.len());

        for (i, (original, dec)) in instructions.iter().zip(decoded.iter()).enumerate() {
            assert_eq!(original, dec, "Mismatch at instruction {}", i);
        }
    }

    // ========================================================================
    // TypeRef Encoding Tests
    // ========================================================================

    #[test]
    fn test_type_ref_concrete_roundtrip() {
        let type_ref = TypeRef::Concrete(TypeId(5));
        let instr = Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        };
        test_roundtrip(&instr);
    }

    #[test]
    fn test_type_ref_generic_param_roundtrip() {
        let type_ref = TypeRef::Generic(TypeParamId(42));
        let instr = Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        };
        test_roundtrip(&instr);
    }

    #[test]
    fn test_type_ref_instantiated_roundtrip() {
        let type_ref = TypeRef::Instantiated {
            base: TypeId(10),
            args: vec![TypeRef::Concrete(TypeId(1)), TypeRef::Concrete(TypeId(2))],
        };
        let instr = Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        };
        test_roundtrip(&instr);
    }

    #[test]
    fn test_type_ref_reference_roundtrip() {
        let type_ref = TypeRef::Reference {
            inner: Box::new(TypeRef::Concrete(TypeId(5))),
            mutability: Mutability::Mutable,
            tier: CbgrTier::Tier1,
        };
        let instr = Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        };
        test_roundtrip(&instr);
    }

    #[test]
    fn test_type_ref_function_roundtrip() {
        use smallvec::smallvec;
        let type_ref = TypeRef::Function {
            is_async: false,
            params: vec![TypeRef::Concrete(TypeId(1)), TypeRef::Concrete(TypeId(2))],
            return_type: Box::new(TypeRef::Concrete(TypeId(3))),
            contexts: smallvec![ContextRef(1), ContextRef(2)],
        };
        let instr = Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        };
        test_roundtrip(&instr);
    }

    #[test]
    fn test_type_ref_tuple_roundtrip() {
        let type_ref = TypeRef::Tuple(vec![
            TypeRef::Concrete(TypeId(1)),
            TypeRef::Concrete(TypeId(2)),
            TypeRef::Generic(TypeParamId(0)),
        ]);
        let instr = Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        };
        test_roundtrip(&instr);
    }

    #[test]
    fn test_type_ref_array_roundtrip() {
        let type_ref = TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId(1))),
            length: 10,
        };
        let instr = Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        };
        test_roundtrip(&instr);
    }

    #[test]
    fn test_type_ref_slice_roundtrip() {
        let type_ref = TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId(5))));
        let instr = Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        };
        test_roundtrip(&instr);
    }

    // ========================================================================
    // Size Calculation Tests
    // ========================================================================

    #[test]
    fn test_instruction_size() {
        // Simple instructions should be compact
        let mov = Instruction::Mov {
            dst: Reg(0),
            src: Reg(1),
        };
        assert_eq!(instruction_size(&mov), 3); // opcode + 2 regs

        let load_true = Instruction::LoadTrue { dst: Reg(0) };
        assert_eq!(instruction_size(&load_true), 2); // opcode + reg

        let ret_v = Instruction::RetV;
        assert_eq!(instruction_size(&ret_v), 1); // just opcode
    }

    #[test]
    fn test_large_register_encoding() {
        // Large register numbers should still work
        let mov = Instruction::Mov {
            dst: Reg(16383),
            src: Reg(16383),
        };
        let size = instruction_size(&mov);
        assert_eq!(size, 5); // opcode + 2 * 2-byte regs

        test_roundtrip(&mov);
    }

    // ========================================================================
    // Edge Cases
    // ========================================================================

    #[test]
    fn test_empty_vec_instructions() {
        test_roundtrip(&Instruction::NewG {
            dst: Reg(0),
            type_id: 1,
            type_args: vec![],
        });

        test_roundtrip(&Instruction::Select {
            dst: Reg(0),
            futures: vec![],
            handlers: vec![],
        });
    }

    #[test]
    fn test_max_varint_values() {
        test_roundtrip(&Instruction::LoadK {
            dst: Reg(0),
            const_id: u32::MAX,
        });

        test_roundtrip(&Instruction::Jmp { offset: i32::MAX });

        test_roundtrip(&Instruction::Jmp { offset: i32::MIN });
    }

    // ========================================================================
    // Comprehensive Edge Case Tests
    // ========================================================================

    #[test]
    fn test_all_register_boundaries() {
        // Test register encoding boundaries
        let boundaries = [0, 1, 126, 127, 128, 129, 255, 256, 16382, 16383];
        for &r in &boundaries {
            let instr = Instruction::Mov {
                dst: Reg(r),
                src: Reg(0),
            };
            test_roundtrip(&instr);
        }
    }

    #[test]
    fn test_all_small_immediates() {
        // Test all valid small integer values (-64..63)
        for v in -64i8..64i8 {
            let instr = Instruction::LoadSmallI {
                dst: Reg(0),
                value: v,
            };
            test_roundtrip(&instr);
        }
    }

    #[test]
    fn test_varint_boundary_values() {
        // VarInt boundaries: 1-byte, 2-byte, 3-byte, etc.
        let boundaries: &[i64] = &[
            0,
            1,
            63,
            64,
            127,
            128,
            255,
            256,
            16383,
            16384,
            2097151,
            2097152,
            i64::MAX / 2,
            i64::MAX,
            -1,
            -64,
            -65,
            -128,
            -129,
            -16384,
            -16385,
            i64::MIN / 2,
            i64::MIN,
        ];
        for &v in boundaries {
            let instr = Instruction::LoadI {
                dst: Reg(0),
                value: v,
            };
            test_roundtrip(&instr);
        }
    }

    #[test]
    fn test_special_float_values() {
        let special_values = [
            0.0,
            -0.0,
            f64::MIN,
            f64::MAX,
            f64::MIN_POSITIVE,
            f64::EPSILON,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            1.0e-308, // Very small denormalized
            1.0e308,  // Very large
            std::f64::consts::PI,
            std::f64::consts::E,
        ];
        for &v in &special_values {
            let instr = Instruction::LoadF {
                dst: Reg(0),
                value: v,
            };
            let mut encoded = Vec::new();
            encode_instruction(&instr, &mut encoded);
            let mut offset = 0;
            let decoded = decode_instruction(&encoded, &mut offset).unwrap();
            // For NaN, check that it's still NaN (NaN != NaN)
            if let (Instruction::LoadF { value: v1, .. }, Instruction::LoadF { value: v2, .. }) =
                (&instr, &decoded)
            {
                if v1.is_nan() {
                    assert!(v2.is_nan(), "NaN should decode to NaN");
                } else {
                    assert_eq!(v1.to_bits(), v2.to_bits(), "Float bits should match");
                }
            }
        }
    }

    #[test]
    fn test_deeply_nested_type_refs() {
        // Test deeply nested TypeRef structures
        let mut type_ref = TypeRef::Concrete(TypeId(0));
        for i in 0..10 {
            type_ref = TypeRef::Slice(Box::new(type_ref.clone()));
            type_ref = TypeRef::Array {
                element: Box::new(type_ref),
                length: i as u64,
            };
        }
        let instr = Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        };
        test_roundtrip(&instr);
    }

    #[test]
    fn test_complex_function_type() {
        use smallvec::smallvec;
        // Complex function type with many parameters
        let type_ref = TypeRef::Function {
            is_async: false,
            params: (0..20).map(|i| TypeRef::Concrete(TypeId(i))).collect(),
            return_type: Box::new(TypeRef::Tuple(
                (0..5).map(|i| TypeRef::Concrete(TypeId(i))).collect(),
            )),
            contexts: smallvec![ContextRef(1), ContextRef(2), ContextRef(3)],
        };
        let instr = Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        };
        test_roundtrip(&instr);
    }

    #[test]
    fn test_large_switch_table() {
        // Large switch statement with many cases
        let cases: Vec<(u32, i32)> = (0..256).map(|i| (i, (i as i32) * 10)).collect();
        let instr = Instruction::Switch {
            value: Reg(0),
            default_offset: -1000,
            cases,
        };
        test_roundtrip(&instr);
    }

    #[test]
    fn test_many_type_args() {
        // Generic with many type arguments
        let instr = Instruction::NewG {
            dst: Reg(0),
            type_id: 100,
            type_args: (0..50).map(Reg).collect(),
        };
        test_roundtrip(&instr);
    }

    #[test]
    fn test_long_instruction_sequence() {
        // Test encoding/decoding a long sequence
        let mut instructions: Vec<Instruction> = Vec::new();
        for i in 0..1000 {
            instructions.push(Instruction::LoadI {
                dst: Reg((i % 128) as u16),
                value: i as i64,
            });
            instructions.push(Instruction::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(0),
                a: Reg(1),
                b: Reg(2),
            });
        }

        let mut encoded = Vec::new();
        encode_instructions(&instructions, &mut encoded);
        let decoded = decode_instructions(&encoded).expect("Failed to decode sequence");

        assert_eq!(decoded.len(), instructions.len());
        for (i, (orig, dec)) in instructions.iter().zip(decoded.iter()).enumerate() {
            assert_eq!(orig, dec, "Mismatch at instruction {}", i);
        }
    }

    // ========================================================================
    // Security Tests - Malformed Input Handling
    // ========================================================================

    #[test]
    fn test_truncated_input() {
        // Test handling of truncated bytecode
        let instr = Instruction::LoadI {
            dst: Reg(0),
            value: 12345,
        };
        let mut encoded = Vec::new();
        encode_instruction(&instr, &mut encoded);

        // Try decoding with truncated data
        for truncate_at in 0..encoded.len() {
            let truncated = &encoded[..truncate_at];
            let mut offset = 0;
            let result = decode_instruction(truncated, &mut offset);
            // Should either succeed (if we have enough) or return an error
            if truncate_at < encoded.len() {
                // Truncated input should fail gracefully
                assert!(
                    result.is_err() || offset <= truncate_at,
                    "Should handle truncated input at {} bytes",
                    truncate_at
                );
            }
        }
    }

    #[test]
    fn test_incomplete_instruction_handling() {
        // Test that incomplete instructions return errors, not panics.
        // Most live opcodes require operand bytes; providing only the
        // opcode should give Err, not panic.  Phase 4 reclaim removed
        // 0xF0 (legacy TensorNew); the 0xFC `TensorExtended` byte
        // covers the same surface area now and is the right test
        // input — it wraps a sub-opcode + operands.
        let sample_opcodes = [
            0x00, // Mov - needs 2 register bytes
            0x10, // AddI - needs 3 register bytes
            0x20, // AddF - needs 3 register bytes
            0x40, // EqI - needs 3 register bytes
            0x50, // Jmp - needs jump offset
            0xFC, // TensorExtended - needs sub-opcode + operands
        ];

        for &opcode in &sample_opcodes {
            // This should return Err (incomplete data), not panic
            let result = std::panic::catch_unwind(|| {
                let mut off = 0;
                decode_instruction(&[opcode], &mut off)
            });
            assert!(
                result.is_ok(),
                "Opcode {:#x} decoding panicked instead of returning error",
                opcode
            );
        }
    }

    #[test]
    fn test_malformed_varint() {
        // Test handling of invalid VarInt sequences
        let malformed_cases = [
            vec![0x80], // Incomplete VarInt (continuation bit set but no more bytes)
            vec![0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80], // Too long
        ];

        for malformed in &malformed_cases {
            // Try to decode as LoadK which expects a VarInt
            let mut data = vec![0x01]; // LoadK opcode
            data.push(0x00); // register
            data.extend_from_slice(malformed);

            let mut offset = 0;
            let result = decode_instruction(&data, &mut offset);
            // Should fail gracefully, not panic
            assert!(
                result.is_err() || offset <= data.len(),
                "Malformed VarInt should be handled gracefully"
            );
        }
    }

    #[test]
    fn test_invalid_type_ref_discriminant() {
        // Test handling of invalid TypeRef discriminants
        let invalid_discriminants: &[u8] = &[0x08, 0x09, 0x0A, 0x0B, 0xFF];

        for &disc in invalid_discriminants {
            // LoadT opcode + reg + invalid type ref discriminant
            let data = vec![0x07, 0x00, disc];
            let mut offset = 0;
            let result = decode_instruction(&data, &mut offset);
            // Should return an error, not panic
            assert!(
                result.is_err(),
                "Invalid TypeRef discriminant {:#x} should return error",
                disc
            );
        }
    }

    #[test]
    fn test_overflow_protection_in_vec_decode() {
        // Test protection against memory exhaustion from large vec lengths
        // Encode a vec with a huge claimed length but no actual data
        let mut data = vec![Opcode::Select.to_byte()]; // Select instruction
        data.push(0x00); // dst register

        // First vec (futures) - claim huge length
        // Use max valid VarInt for length
        for _ in 0..5 {
            data.push(0x80 | 0x7F);
        }
        data.push(0x7F); // Final byte without continuation

        let mut offset = 0;
        let result = decode_instruction(&data, &mut offset);
        // Should fail because there's not enough data, not allocate huge vec
        assert!(
            result.is_err(),
            "Huge vec length should fail gracefully without OOM"
        );
    }

    #[test]
    fn test_zero_length_bytecode() {
        let data: &[u8] = &[];
        let mut offset = 0;
        let result = decode_instruction(data, &mut offset);
        assert!(result.is_err(), "Empty input should return error");
    }

    #[test]
    fn test_instruction_after_instruction() {
        // Ensure decode properly advances offset and doesn't read extra
        let instrs = vec![
            Instruction::RetV,
            Instruction::LoadTrue { dst: Reg(0) },
            Instruction::RetV,
        ];

        let mut encoded = Vec::new();
        for i in &instrs {
            encode_instruction(i, &mut encoded);
        }

        let mut offset = 0;
        for expected in &instrs {
            let decoded = decode_instruction(&encoded, &mut offset).unwrap();
            assert_eq!(
                &decoded, expected,
                "Should decode correct instruction in sequence"
            );
        }
        assert_eq!(offset, encoded.len(), "Should consume all bytes exactly");
    }

    // ========================================================================
    // Determinism Tests
    // ========================================================================

    #[test]
    fn test_encoding_determinism() {
        // Same instruction should always encode to same bytes
        let instr = Instruction::CallG {
            dst: Reg(10),
            func_id: 12345,
            type_args: vec![
                crate::types::TypeRef::Concrete(crate::types::TypeId::INT),
                crate::types::TypeRef::Concrete(crate::types::TypeId::FLOAT),
                crate::types::TypeRef::Concrete(crate::types::TypeId::BOOL),
            ],
            args: RegRange::new(Reg(5), 4),
        };

        let mut enc1 = Vec::new();
        let mut enc2 = Vec::new();
        let mut enc3 = Vec::new();

        encode_instruction(&instr, &mut enc1);
        encode_instruction(&instr, &mut enc2);
        encode_instruction(&instr, &mut enc3);

        assert_eq!(enc1, enc2, "Encoding should be deterministic (1 vs 2)");
        assert_eq!(enc2, enc3, "Encoding should be deterministic (2 vs 3)");
    }

    #[test]
    fn test_all_binary_int_ops() {
        for op in [
            BinaryIntOp::Add,
            BinaryIntOp::Sub,
            BinaryIntOp::Mul,
            BinaryIntOp::Div,
            BinaryIntOp::Mod,
            BinaryIntOp::Pow,
        ] {
            for dst in [Reg(0), Reg(127), Reg(128), Reg(16383)] {
                for a in [Reg(0), Reg(50), Reg(255)] {
                    let instr = Instruction::BinaryI {
                        op,
                        dst,
                        a,
                        b: Reg(0),
                    };
                    test_roundtrip(&instr);
                }
            }
        }
    }

    #[test]
    fn test_all_compare_ops() {
        for op in [
            CompareOp::Eq,
            CompareOp::Ne,
            CompareOp::Lt,
            CompareOp::Le,
            CompareOp::Gt,
            CompareOp::Ge,
        ] {
            // Integer comparison
            test_roundtrip(&Instruction::CmpI {
                op,
                dst: Reg(0),
                a: Reg(1),
                b: Reg(2),
            });
            // Float comparison
            test_roundtrip(&Instruction::CmpF {
                op,
                dst: Reg(0),
                a: Reg(1),
                b: Reg(2),
            });
            // Jump comparison
            test_roundtrip(&Instruction::JmpCmp {
                op,
                a: Reg(0),
                b: Reg(1),
                offset: 100,
            });
        }
    }

    #[test]
    fn test_all_bitwise_ops() {
        for op in [
            BitwiseOp::And,
            BitwiseOp::Or,
            BitwiseOp::Xor,
            BitwiseOp::Not,
            BitwiseOp::Shl,
            BitwiseOp::Shr,
            BitwiseOp::Ushr,
        ] {
            test_roundtrip(&Instruction::Bitwise {
                op,
                dst: Reg(0),
                a: Reg(1),
                b: Reg(2),
            });
        }
    }

    // Phase 4: extended-coverage roundtrip tests (test_all_tensor_dtypes,
    // test_all_tensor_binary_ops, test_all_tensor_unary_ops,
    // test_all_tensor_reduce_ops) deleted along with the legacy
    // TensorNew/Binop/Unop/Reduce Instruction variants they parametrised
    // over.  The TensorBinaryOp/UnaryOp/ReduceOp / DType enums remain
    // live and are exercised through the canonical `TensorExtended`
    // codegen tests under `crates/verum_vbc/src/codegen/`.

    #[test]
    fn test_all_grad_modes() {
        for mode in [GradMode::Reverse, GradMode::Forward, GradMode::Auto] {
            test_roundtrip(&Instruction::GradBegin {
                scope_id: 1,
                mode,
                wrt: vec![Reg(0), Reg(1)],
            });
        }
    }

    #[test]
    fn test_cbgr_tiers_and_mutability() {
        for mutability in [Mutability::Immutable, Mutability::Mutable] {
            for tier in [CbgrTier::Tier0, CbgrTier::Tier1, CbgrTier::Tier2] {
                let type_ref = TypeRef::Reference {
                    inner: Box::new(TypeRef::Concrete(TypeId(0))),
                    mutability,
                    tier,
                };
                let instr = Instruction::LoadT {
                    dst: Reg(0),
                    type_ref,
                };
                test_roundtrip(&instr);
            }
        }
    }

    // ========================================================================
    // Stress Tests
    // ========================================================================

    #[test]
    fn test_many_nested_instantiated_types() {
        // Create deeply nested instantiated types: List<List<List<...>>>
        let mut type_ref = TypeRef::Concrete(TypeId(1));
        for i in 0..15 {
            type_ref = TypeRef::Instantiated {
                base: TypeId(i + 100),
                args: vec![type_ref],
            };
        }
        let instr = Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        };
        test_roundtrip(&instr);
    }

    #[test]
    fn test_wide_tuple_type() {
        // Tuple with many elements
        let type_ref = TypeRef::Tuple((0..50).map(|i| TypeRef::Concrete(TypeId(i))).collect());
        let instr = Instruction::LoadT {
            dst: Reg(0),
            type_ref,
        };
        test_roundtrip(&instr);
    }

    // ========================================================================
    // Closure Tests
    // ========================================================================

    #[test]
    fn test_new_closure_roundtrip() {
        // Empty captures
        test_roundtrip(&Instruction::NewClosure {
            owns_captures: false,
            lexical_types: Vec::new(),
            dst: Reg(0),
            func_id: 42,
            captures: vec![],
            capture_types: None,
        });

        // Single capture
        test_roundtrip(&Instruction::NewClosure {
            owns_captures: false,
            lexical_types: Vec::new(),
            dst: Reg(0),
            func_id: 100,
            captures: vec![Reg(1)],
            capture_types: None,
        });

        // Multiple captures
        test_roundtrip(&Instruction::NewClosure {
            owns_captures: false,
            lexical_types: Vec::new(),
            dst: Reg(0),
            func_id: 12345,
            captures: vec![Reg(1), Reg(2), Reg(3), Reg(4), Reg(5)],
            capture_types: None,
        });

        // Large func_id and many captures
        test_roundtrip(&Instruction::NewClosure {
            owns_captures: false,
            lexical_types: Vec::new(),
            dst: Reg(255),
            func_id: u32::MAX / 2,
            captures: (0..20).map(Reg).collect(),
            capture_types: None,
        });
    }

    #[test]
    fn test_call_closure_roundtrip() {
        // No arguments
        test_roundtrip(&Instruction::CallClosure {
            dst: Reg(0),
            closure: Reg(1),
            args: RegRange::new(Reg(0), 0),
        });

        // Single argument
        test_roundtrip(&Instruction::CallClosure {
            dst: Reg(0),
            closure: Reg(5),
            args: RegRange::new(Reg(10), 1),
        });

        // Multiple arguments
        test_roundtrip(&Instruction::CallClosure {
            dst: Reg(0),
            closure: Reg(1),
            args: RegRange::new(Reg(2), 5),
        });
    }

    #[test]
    fn test_closure_sequence() {
        // Simulate creating a closure that captures a variable and calling it
        let instructions = vec![
            // Load captured value
            Instruction::LoadI {
                dst: Reg(0),
                value: 42,
            },
            // Create closure with captured value
            Instruction::NewClosure {
                owns_captures: false,
                lexical_types: Vec::new(),
                dst: Reg(1),
                func_id: 0,
                captures: vec![Reg(0)],
                capture_types: None,
            },
            // Load argument for closure call
            Instruction::LoadI {
                dst: Reg(2),
                value: 10,
            },
            // Call the closure
            Instruction::CallClosure {
                dst: Reg(3),
                closure: Reg(1),
                args: RegRange::new(Reg(2), 1),
            },
            // Return result
            Instruction::Ret { value: Reg(3) },
        ];

        let mut encoded = Vec::new();
        encode_instructions(&instructions, &mut encoded);

        let decoded = decode_instructions(&encoded).expect("Failed to decode closure sequence");
        assert_eq!(decoded.len(), instructions.len());

        for (original, decoded) in instructions.iter().zip(decoded.iter()) {
            assert_eq!(original, decoded);
        }
    }

    #[test]
    fn test_nested_closure_captures() {
        // Test creating multiple closures with different captures
        let instructions = vec![
            // Load base values
            Instruction::LoadI {
                dst: Reg(0),
                value: 1,
            },
            Instruction::LoadI {
                dst: Reg(1),
                value: 2,
            },
            Instruction::LoadI {
                dst: Reg(2),
                value: 3,
            },
            // Outer closure captures r0
            Instruction::NewClosure {
                owns_captures: false,
                lexical_types: Vec::new(),
                dst: Reg(10),
                func_id: 100,
                captures: vec![Reg(0)],
                capture_types: None,
            },
            // Inner closure captures r0, r1
            Instruction::NewClosure {
                owns_captures: false,
                lexical_types: Vec::new(),
                dst: Reg(11),
                func_id: 101,
                captures: vec![Reg(0), Reg(1)],
                capture_types: None,
            },
            // Combined closure captures all three
            Instruction::NewClosure {
                owns_captures: false,
                lexical_types: Vec::new(),
                dst: Reg(12),
                func_id: 102,
                captures: vec![Reg(0), Reg(1), Reg(2)],
                capture_types: None,
            },
        ];

        let mut encoded = Vec::new();
        encode_instructions(&instructions, &mut encoded);

        let decoded = decode_instructions(&encoded).expect("Failed to decode nested closures");
        assert_eq!(decoded.len(), instructions.len());

        for (original, decoded) in instructions.iter().zip(decoded.iter()) {
            assert_eq!(original, decoded);
        }
    }

    // ========================================================================
    // Dependent-type packaging roundtrips (T1-H)
    // ========================================================================

    #[test]
    fn test_make_pi_roundtrip() {
        test_roundtrip(&Instruction::MakePi {
            dst: Reg(5),
            param: Reg(7),
            return_type_id: 524,
        });
        test_roundtrip(&Instruction::MakePi {
            dst: Reg(0),
            param: Reg(1),
            return_type_id: 0,
        });
        test_roundtrip(&Instruction::MakePi {
            dst: Reg(255),
            param: Reg(254),
            return_type_id: u32::MAX,
        });
    }

    #[test]
    fn test_make_sigma_roundtrip() {
        test_roundtrip(&Instruction::MakeSigma {
            dst: Reg(10),
            witness: Reg(11),
            payload: Reg(12),
        });
        test_roundtrip(&Instruction::MakeSigma {
            dst: Reg(0),
            witness: Reg(0),
            payload: Reg(0),
        });
    }

    #[test]
    fn test_make_witness_roundtrip() {
        test_roundtrip(&Instruction::MakeWitness {
            dst: Reg(3),
            value: Reg(4),
            proof_hash: 0xDEADBEEF,
        });
        test_roundtrip(&Instruction::MakeWitness {
            dst: Reg(1),
            value: Reg(2),
            proof_hash: 0,
        });
    }

    // ========================================================================
    // Generic Extended (#167 Part A)
    // ========================================================================

    #[test]
    fn test_extended_opcode_byte_value() {
        // Pin the opcode byte assignment. The reserved IntArith1F slot
        // (0x1F) was repurposed for the general-purpose Extended scheme.
        assert_eq!(Opcode::Extended.to_byte(), 0x1F);
        assert_eq!(Opcode::Extended.mnemonic(), "EXTENDED");
    }

    #[test]
    fn test_extended_reserved_subop_roundtrip() {
        // Sub-op 0x00 is the reserved forward-compat anchor.
        // Encoder is allowed to emit it; decoder must accept it.
        // Operands are consumed by the dispatch handler at runtime.
        test_roundtrip(&Instruction::Extended {
            sub_op: 0x00,
            operands: vec![],
        });
    }

    #[test]
    fn test_extended_unknown_subop_is_rejected() {
        // CONTRACT CHANGE (T0430). This test previously asserted that an
        // undefined sub-op round-trips as a zero-operand carrier, on the
        // rationale that "operand bytes are consumed by the sub-op-specific
        // handler at execution time". That rationale holds for the
        // INTERPRETER, which reads operands inline as it executes — but not
        // for this decoder, which the linker, disassembler and archive
        // round-trip use to ADVANCE past an instruction.
        //
        // `Instruction::Extended` carries no length prefix, so an unrecognised
        // sub-op's width is genuinely unknowable here. Returning zero operands
        // did not preserve the instruction, it silently left `*offset` inside
        // the operand bytes and misaligned every subsequent decode. The old
        // test only passed because it encoded an EMPTY carrier, so there were
        // no operand bytes to strand.
        //
        // Tolerating unknown sub-ops in a variable-length instruction space
        // therefore is not forward compatibility, it is silent corruption;
        // real forward compatibility would require a length prefix. Rejecting
        // is the honest outcome. `Reserved` (0x00) remains accepted — it is
        // contractually zero-operand (see the sibling test above), so its
        // width IS known.
        let encoded = vec![0x1F, 0x7F, 0x01, 0x02];
        let mut offset = 0;
        assert!(
            decode_instruction(&encoded, &mut offset).is_err(),
            "an undefined Extended sub-op must be rejected, not decoded as an \
             empty carrier that strands the offset mid-instruction"
        );
    }

    #[test]
    fn test_extended_script_subops_operands_roundtrip() {
        // Regression: scripting Extended sub-ops (0x20-0x5C) carry register
        // operands with NO length prefix, so the decoder must read the right
        // number of registers per sub-op AND advance the stream. Without this
        // the operands are dropped and the stream desyncs when a module
        // round-trips through the archive / linker (decode→re-encode) — which
        // is exactly how the stdlib reaches a host program. Operand counts
        // mirror the codegen emit: new/engine_free/outcome_free=1,
        // outcome accessors=2 (dst, outcome), eval=3 (dst, engine, source).

        // 3-reg: script_engine_eval — explicit wire-format pin.
        let eval = Instruction::Extended {
            sub_op: ExtendedSubOpcode::ScriptEngineEval.to_byte(),
            operands: vec![3, 4, 5],
        };
        let mut encoded = Vec::new();
        encode_instruction(&eval, &mut encoded);
        assert_eq!(encoded, vec![0x1F, 0x22, 3, 4, 5]);
        let mut offset = 0;
        let decoded = decode_instruction(&encoded, &mut offset).expect("decode eval");
        assert_eq!(offset, encoded.len(), "decoder must consume all operand bytes");
        assert_eq!(decoded, eval, "eval operands must survive the round-trip");

        // 2-reg accessor and 1-reg lifecycle ops.
        test_roundtrip(&Instruction::Extended {
            sub_op: ExtendedSubOpcode::ScriptOutcomeAsInt.to_byte(),
            operands: vec![7, 9],
        });
        test_roundtrip(&Instruction::Extended {
            sub_op: ExtendedSubOpcode::ScriptEngineNew.to_byte(),
            operands: vec![2],
        });
        // Long-form register (>= 128) is two bytes (0x80|high, low); the
        // decoder's per-register short/long handling must still round-trip.
        // Here outcome-reg 300 = [0x81, 0x2C], dst-reg 5 = [5].
        test_roundtrip(&Instruction::Extended {
            sub_op: ExtendedSubOpcode::ScriptOutcomeIsOk.to_byte(),
            operands: vec![5, 0x81, 0x2C],
        });
    }

    #[test]
    fn test_extended_subopcode_enum() {
        // Pin ExtendedSubOpcode::Reserved = 0x00 invariant.
        assert_eq!(ExtendedSubOpcode::Reserved.to_byte(), 0x00);
        assert_eq!(
            ExtendedSubOpcode::from_byte(0x00),
            Some(ExtendedSubOpcode::Reserved)
        );
        assert_eq!(ExtendedSubOpcode::from_byte(0xFF), None);
        assert_eq!(ExtendedSubOpcode::Reserved.mnemonic(), "EXT_RESERVED");
    }

    // ============================================================
    // #146 Phase 3a — MakeVariantTyped round-trip pin tests
    //

    // The typed variant lives in the secondary opcode space at
    // sub-op `0x01`. Wire format:
    //  `[0x1F (Extended)][0x01 (sub-op)][reg:dst][varint:type_id]
    //  [varint:tag][varint:field_count]`
    //

    // Encoder writes the typed fields out; decoder recognises the
    // sub-op and reconstructs `Instruction::MakeVariantTyped` (so
    // disassembler + validator see a structural view).
    // ============================================================

    #[test]
    fn test_make_variant_typed_subop_byte_value() {
        // Pin the wire-protocol byte for sub-op 0x01. A refactor
        // that re-numbers extended sub-ops without keeping
        // `MakeVariantTyped = 0x01` would break every previously-
        // emitted .vbc archive that contains typed variant
        // constructions.
        assert_eq!(ExtendedSubOpcode::MakeVariantTyped.to_byte(), 0x01);
        assert_eq!(
            ExtendedSubOpcode::from_byte(0x01),
            Some(ExtendedSubOpcode::MakeVariantTyped)
        );
        assert_eq!(
            ExtendedSubOpcode::MakeVariantTyped.mnemonic(),
            "EXT_MAKE_VARIANT_TYPED"
        );
    }

    #[test]
    fn test_make_variant_typed_roundtrip_small_ids() {
        // Common case: small type_id / tag / field_count fit in
        // 1-byte varints each, giving a tight 6-byte encoding:
        //  [0x1F][0x01][reg-2-bytes][varint-1][varint-1][varint-1]
        let instr = Instruction::MakeVariantTyped {
            dst: Reg::new(7),
            type_id: 42,
            tag: 1,
            field_count: 2,
        };
        let mut encoded = Vec::new();
        encode_instruction(&instr, &mut encoded);
        // Wire prefix: Extended (0x1F) + MakeVariantTyped sub-op (0x01).
        assert_eq!(encoded[0], 0x1F);
        assert_eq!(encoded[1], 0x01);

        let mut offset = 0;
        let decoded = decode_instruction(&encoded, &mut offset).expect("decode");
        assert_eq!(offset, encoded.len());
        assert_eq!(decoded, instr);
    }

    #[test]
    fn test_make_variant_typed_roundtrip_large_ids() {
        // Large-id case: type_id near u32 max stresses the
        // multi-byte varint path; round-trip must preserve all
        // 32 bits of every operand. Catches subtle truncation
        // bugs (e.g. accidentally narrowing through `u16` mid-pipe).
        let instr = Instruction::MakeVariantTyped {
            dst: Reg::new(255),
            type_id: 0xDEADBEEF,
            tag: 0x7FFF_FFFF,
            field_count: 1024,
        };
        let mut encoded = Vec::new();
        encode_instruction(&instr, &mut encoded);
        let mut offset = 0;
        let decoded = decode_instruction(&encoded, &mut offset).expect("decode");
        assert_eq!(offset, encoded.len());
        assert_eq!(decoded, instr);
    }

    #[test]
    fn test_make_variant_typed_roundtrip_zero_fields() {
        // Nullary variant case (field_count = 0): every payload
        // slot pre-allocation cost is gone; the heap object still
        // carries the (type_id, tag) pair. Common shape for
        // unit-only constructors like `None`, `Nil`, `Empty`.
        let instr = Instruction::MakeVariantTyped {
            dst: Reg::new(0),
            type_id: 100,
            tag: 0,
            field_count: 0,
        };
        let mut encoded = Vec::new();
        encode_instruction(&instr, &mut encoded);
        let mut offset = 0;
        let decoded = decode_instruction(&encoded, &mut offset).expect("decode");
        assert_eq!(offset, encoded.len());
        assert_eq!(decoded, instr);
    }

    #[test]
    fn test_make_variant_typed_distinct_from_untyped() {
        // Pin the wire-format separation: MakeVariant (0x86) and
        // MakeVariantTyped (0x1F + 0x01) are distinct opcodes. A
        // refactor that accidentally aliased them would silently
        // turn typed-variant emissions into the legacy untyped
        // form (with the synthetic `0x8000+tag` sentinel TypeId),
        // breaking tag-disambiguation for sum types that share
        // tags.
        let typed = Instruction::MakeVariantTyped {
            dst: Reg::new(3),
            type_id: 50,
            tag: 1,
            field_count: 1,
        };
        let untyped = Instruction::MakeVariant {
            dst: Reg::new(3),
            tag: 1,
            field_count: 1,
        };
        let mut typed_bytes = Vec::new();
        let mut untyped_bytes = Vec::new();
        encode_instruction(&typed, &mut typed_bytes);
        encode_instruction(&untyped, &mut untyped_bytes);
        // Wire prefixes must differ: typed starts with 0x1F,
        // untyped starts with 0x86.
        assert_eq!(typed_bytes[0], 0x1F);
        assert_eq!(untyped_bytes[0], Opcode::MakeVariant.to_byte());
        assert_ne!(typed_bytes, untyped_bytes);
    }
}
