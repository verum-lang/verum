#![allow(missing_docs)]
//! Target-neutral backend contract, shared analyses, and pure-Rust IEEE-754
//! helpers for Verum-owned baseline JIT backends (`aarch64`, `x86_64`) (T6607).
//!
//! Zero external compiler/JIT dependencies and zero authored C/C++ shims.
//! Every backend emits machine code matching the exact same `JitEntryFn` ABI,
//! exit status codes, PC map layout, and deterministic Tier-0 parity semantics.

mod loop_profile;

use super::verify::{
    decode_pure_unary_math_f64, ArrayElemKind, ScalarSlotKind, VerifiedInstruction,
    VerifiedScalarRegion, ViewKind,
};
use crate::instruction::{
    BinaryFloatOp, BinaryIntOp, BitwiseOp, CompareOp, Instruction, MathSubOpcode, MemSubOpcode,
    Reg, TextSubOpcode, UnaryFloatOp, UnaryIntOp,
};
use crate::typed_facts::ValueRep;
use crate::types::{TypeId, TypeRef};
use verum_common::List;

/// Native baseline JIT exit status codes shared by all target backends.
pub const STATUS_NORMAL_RETURN: u32 = 0;
pub const STATUS_FUEL_EXHAUSTED: u32 = 1;
pub const STATUS_DIVISION_BY_ZERO: u32 = 2;
pub const STATUS_DEOPT_TO_TIER0: u32 = 3;
/// Runtime bridge call raised a typed `InterpreterError` stored in
/// `JitRuntimeContext::pending_error` (`handle_dispatch_error` / `try/recover`).
pub const STATUS_RUNTIME_ERROR: u32 = 4;

/// Decode `MemExtended::ListFill` (0x3C) with exact `[list, val, count]`
/// register operands, failing closed on trailing bytes or other sub-opcodes.
pub(crate) fn decode_list_fill(sub_op: u8, operands: &[u8]) -> Option<(Reg, Reg, Reg)> {
    if sub_op != MemSubOpcode::ListFill.to_byte() {
        return None;
    }
    let mut cursor = 0usize;
    let list_reg = crate::encoding::decode_reg(operands, &mut cursor).ok()?;
    let val_reg = crate::encoding::decode_reg(operands, &mut cursor).ok()?;
    let count_reg = crate::encoding::decode_reg(operands, &mut cursor).ok()?;
    if cursor != operands.len() {
        return None;
    }
    Some((list_reg, val_reg, count_reg))
}

/// Decoded `TextExtended` operation admitted by the native runtime bridge (T6978, T6999).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum RuntimeTextOp {
    Trim { dst: Reg, text: Reg, mode: Reg },
    HasPrefix { dst: Reg, text: Reg, prefix: Reg },
    HasSuffix { dst: Reg, text: Reg, suffix: Reg },
    Eq { dst: Reg, lhs: Reg, rhs: Reg },
    IntToText { dst: Reg, src: Reg },
    ByteLen { dst: Reg, text: Reg },
    Split { dst: Reg, text: Reg, sep: Reg },
}

impl RuntimeTextOp {
    #[inline]
    pub(crate) const fn dst(self) -> Reg {
        match self {
            Self::Trim { dst, .. }
            | Self::HasPrefix { dst, .. }
            | Self::HasSuffix { dst, .. }
            | Self::Eq { dst, .. }
            | Self::IntToText { dst, .. }
            | Self::ByteLen { dst, .. }
            | Self::Split { dst, .. } => dst,
        }
    }
}

/// Decode checked `TextExtended` operations admitted by the T6978/T6999 runtime bridge,
/// failing closed on trailing bytes or unsupported sub-opcodes.
pub(crate) fn decode_runtime_text_op(sub_op: u8, operands: &[u8]) -> Option<RuntimeTextOp> {
    let op = TextSubOpcode::from_byte(sub_op)?;
    match op {
        TextSubOpcode::Trim => {
            let [dst, text, mode] =
                crate::encoding::decode_text_ternary(operands, "Text trim").ok()?;
            Some(RuntimeTextOp::Trim { dst, text, mode })
        }
        TextSubOpcode::HasPrefix => {
            let [dst, text, prefix] =
                crate::encoding::decode_text_ternary(operands, "Text has_prefix").ok()?;
            Some(RuntimeTextOp::HasPrefix { dst, text, prefix })
        }
        TextSubOpcode::HasSuffix => {
            let [dst, text, suffix] =
                crate::encoding::decode_text_ternary(operands, "Text has_suffix").ok()?;
            Some(RuntimeTextOp::HasSuffix { dst, text, suffix })
        }
        TextSubOpcode::Eq => {
            let [dst, lhs, rhs] = crate::encoding::decode_text_ternary(operands, "Text eq").ok()?;
            Some(RuntimeTextOp::Eq { dst, lhs, rhs })
        }
        TextSubOpcode::IntToText => {
            let [dst, src] =
                crate::encoding::decode_text_binary(operands, "Int to Text").ok()?;
            Some(RuntimeTextOp::IntToText { dst, src })
        }
        TextSubOpcode::ByteLen => {
            let [dst, text] =
                crate::encoding::decode_text_binary(operands, "Text byte_len").ok()?;
            Some(RuntimeTextOp::ByteLen { dst, text })
        }
        TextSubOpcode::Split => {
            let [dst, text, sep] =
                crate::encoding::decode_text_ternary(operands, "Text split").ok()?;
            Some(RuntimeTextOp::Split { dst, text, sep })
        }
        _ => None,
    }
}

/// The two native ports use the same word order and the same bridge tags.
pub(crate) fn runtime_text_args(instr: &Instruction) -> Option<(u8, Reg, Reg, Option<Reg>)> {
    use super::runtime_bridge::{
        TEXT_OP_BYTE_LEN, TEXT_OP_CLONE, TEXT_OP_CONCAT, TEXT_OP_EQ, TEXT_OP_HAS_PREFIX,
        TEXT_OP_HAS_SUFFIX, TEXT_OP_INT_TO_TEXT, TEXT_OP_SPLIT, TEXT_OP_TRIM,
    };
    let op = match instr {
        Instruction::CloneTyped { dst, src, type_ref: TypeRef::Concrete(TypeId::TEXT) } => {
            return Some((TEXT_OP_CLONE, *dst, *src, None));
        }
        Instruction::Concat { dst, a, b } => return Some((TEXT_OP_CONCAT, *dst, *a, Some(*b))),
        Instruction::TextExtended { sub_op, operands } => decode_runtime_text_op(*sub_op, operands)?,
        _ => return None,
    };
    Some(match op {
        RuntimeTextOp::Trim { dst, text, mode } => (TEXT_OP_TRIM, dst, text, Some(mode)),
        RuntimeTextOp::HasPrefix { dst, text, prefix } => (TEXT_OP_HAS_PREFIX, dst, text, Some(prefix)),
        RuntimeTextOp::HasSuffix { dst, text, suffix } => (TEXT_OP_HAS_SUFFIX, dst, text, Some(suffix)),
        RuntimeTextOp::Eq { dst, lhs, rhs } => (TEXT_OP_EQ, dst, lhs, Some(rhs)),
        RuntimeTextOp::IntToText { dst, src } => (TEXT_OP_INT_TO_TEXT, dst, src, None),
        RuntimeTextOp::ByteLen { dst, text } => (TEXT_OP_BYTE_LEN, dst, text, None),
        RuntimeTextOp::Split { dst, text, sep } => (TEXT_OP_SPLIT, dst, text, Some(sep)),
    })
}

/// Returns `Some(base_type_id)` when `ty` is a canonical `List<Text>` drop
/// operand admitted by `jit_rt_drop_typed_list_text` (T6999).
#[inline]
pub(crate) fn is_list_text_drop_type(
    module: &crate::module::VbcModule,
    ty: &TypeRef,
) -> Option<TypeId> {
    use verum_common::well_known_types::WellKnownType;

    let TypeRef::Instantiated { base, args } = ty else {
        return None;
    };
    if args.as_slice() != [TypeRef::Concrete(TypeId::TEXT)] {
        return None;
    }
    let is_list = module.declared_runtime_carrier(*base) == Some(WellKnownType::List)
        || (*base == TypeId::LIST && module.get_type(*base).is_none());
    is_list.then_some(*base)
}

/// Structural check on a verified `DropTyped` type_ref (module already validated
/// by `verify.rs` via `is_list_text_drop_type`).
#[inline]
pub(crate) fn runtime_list_text_drop_base(ty: &TypeRef) -> Option<TypeId> {
    let TypeRef::Instantiated { base, args } = ty else {
        return None;
    };
    (args.as_slice() == [TypeRef::Concrete(TypeId::TEXT)]).then_some(*base)
}

/// Returns `Some(maybe_tid)` when `ty` is a canonical `Maybe<Scalar>` drop
/// operand admitted by `jit_rt_drop_typed_maybe_scalar` (T6999).
#[inline]
pub(crate) fn is_maybe_scalar_drop_type(
    module: &crate::module::VbcModule,
    ty: &TypeRef,
) -> Option<TypeId> {
    let TypeRef::Instantiated { base, args } = ty else {
        return None;
    };
    let [TypeRef::Concrete(val_tid)] = args.as_slice() else {
        return None;
    };
    (crate::interpreter::dispatch_table::handlers::map_probe::is_scalar_value_type(*val_tid)
        && crate::interpreter::dispatch_table::handlers::map_probe::is_canonical_maybe_sum(
            module, *base,
        ))
    .then_some(*base)
}

/// Structural check on a verified `DropTyped` `Maybe<Scalar>` type_ref (module
/// already validated by `verify.rs` via `is_maybe_scalar_drop_type`).
#[inline]
pub(crate) fn runtime_maybe_scalar_drop_base(ty: &TypeRef) -> Option<TypeId> {
    let TypeRef::Instantiated { base, args } = ty else {
        return None;
    };
    let [TypeRef::Concrete(val_tid)] = args.as_slice() else {
        return None;
    };
    crate::interpreter::dispatch_table::handlers::map_probe::is_scalar_value_type(*val_tid)
        .then_some(*base)
}

/// Structural check on a verified `CloneTyped` / `DropTyped` fixed scalar array
/// operand `[Float; N]` / `[Int; N]` (`N > 0`) admitted by native whole-function
/// local-alloc lowering (Wave 5C-3B).
#[inline]
pub(crate) fn runtime_scalar_array_type(ty: &TypeRef) -> Option<(ArrayElemKind, u64)> {
    let TypeRef::Array { element, length } = ty else {
        return None;
    };
    if *length == 0 {
        return None;
    }
    match element.as_ref() {
        TypeRef::Concrete(id) if *id == TypeId::FLOAT => Some((ArrayElemKind::Float, *length)),
        TypeRef::Concrete(id) if *id == TypeId::INT => Some((ArrayElemKind::Int, *length)),
        _ => None,
    }
}

/// Structural check on a verified `DropTyped` concrete non-Text user-defined
/// record operand admitted by `jit_rt_drop_owned_record` (Wave 5C-3C).
#[inline]
pub(crate) fn runtime_owned_record_drop_type_id(ty: &TypeRef) -> Option<TypeId> {
    let TypeRef::Concrete(tid) = ty else {
        return None;
    };
    (tid.0 >= TypeId::FIRST_USER && *tid != TypeId::TEXT).then_some(*tid)
}

/// Module-validated check for a concrete non-Text record with `1..=8` fields,
/// zero type params, and no custom `drop_fn`.
#[inline]
pub(crate) fn is_concrete_owned_record_type(
    module: &crate::module::VbcModule,
    ty: &TypeRef,
) -> Option<(TypeId, u16)> {
    let tid = runtime_owned_record_drop_type_id(ty)?;
    let td = module.get_type(tid)?;
    if td.kind == crate::types::TypeKind::Record
        && td.type_params.is_empty()
        && td.drop_fn.is_none()
        && (1..=8).contains(&td.fields.len())
    {
        Some((tid, td.fields.len() as u16))
    } else {
        None
    }
}

/// True iff `item` lowers via a `JitRuntimeBridge` callout (flushing dirty
/// cached registers before the op and retiring metered steps inline).
#[inline]
pub(crate) fn is_runtime_bridge_item(item: &VerifiedInstruction) -> bool {
    if item.deopt_to_tier0 {
        return false;
    }
    if item.fused_method_noop {
        return true;
    }
    match &item.instr {
        Instruction::MemExtended { sub_op, operands } => {
            decode_list_fill(*sub_op, operands).is_some()
        }
        Instruction::TextExtended { sub_op, operands } => {
            decode_runtime_text_op(*sub_op, operands).is_some()
        }
        Instruction::Concat { .. }
        | Instruction::NewList { .. }
        | Instruction::ListPush { .. }
        | Instruction::New { .. } => true,
        Instruction::LoadK { .. } => item.const_bits.is_none(),
        Instruction::CloneTyped { type_ref, .. } => {
            matches!(type_ref, TypeRef::Concrete(TypeId::TEXT))
                || runtime_scalar_array_type(type_ref).is_some()
        }
        Instruction::DropTyped { src, type_ref } => {
            let kind = item.in_slot_kinds.get(usize::from(src.0));
            (matches!(type_ref, TypeRef::Concrete(id) if *id == TypeId::TEXT)
                && matches!(kind, Some(&ScalarSlotKind::TaggedValue | &ScalarSlotKind::Unit)))
                || (runtime_list_text_drop_base(type_ref).is_some()
                    && matches!(kind, Some(&ScalarSlotKind::TextList | &ScalarSlotKind::Unit)))
                || (runtime_maybe_scalar_drop_base(type_ref).is_some()
                    && matches!(kind, Some(&ScalarSlotKind::TaggedValue | &ScalarSlotKind::Unit)))
                || (runtime_scalar_array_type(type_ref).is_some()
                    && matches!(
                        kind,
                        Some(&ScalarSlotKind::ArrayView { .. } | &ScalarSlotKind::Unit)
                    ))
                || (runtime_owned_record_drop_type_id(type_ref).is_some()
                    && matches!(
                        kind,
                        Some(&ScalarSlotKind::OwnedRecord { .. } | &ScalarSlotKind::Unit)
                    ))
        }
        Instruction::SetF { obj, .. } => matches!(
            item.in_slot_kinds.get(usize::from(obj.0)),
            Some(&ScalarSlotKind::OwnedRecord { .. })
        ),
        Instruction::Len { arr, .. } | Instruction::GetE { arr, .. } => {
            item.in_slot_kinds.get(usize::from(arr.0)) == Some(&ScalarSlotKind::TextList)
        }
        Instruction::Call { .. } => {
            item.ref_call.is_some()
                || item
                    .native_callee
                    .as_deref()
                    .is_some_and(|nc| nc.callee_is_bridged_tagged)
        }
        Instruction::RefLocal { .. }
        | Instruction::SetCallWitness { .. }
        | Instruction::CallM { .. } => true,
        Instruction::TryBegin { .. } | Instruction::TryEnd => true,
        _ => false,
    }
}

/// Supported native baseline JIT CPU architectures.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NativeArch {
    AArch64,
    X86_64,
}

impl NativeArch {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AArch64 => "aarch64",
            Self::X86_64 => "x86_64",
        }
    }
}

/// Native calling convention for x86_64 code generation.
/// Exposed explicitly so both SysV AMD64 (Linux, macOS, FreeBSD) and Win64
/// (Windows) emitters can be verified from any host platform.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum X86CallingConv {
    /// System V AMD64 ABI (Linux, macOS, FreeBSD).
    SysV,
    /// Microsoft x64 ABI (Windows).
    Win64,
}

impl X86CallingConv {
    /// Calling convention of the current compilation target.
    #[inline]
    pub const fn host() -> Self {
        #[cfg(target_os = "windows")]
        {
            Self::Win64
        }
        #[cfg(not(target_os = "windows"))]
        {
            Self::SysV
        }
    }
}

/// Returns the native baseline JIT architecture of the current host, if any.
#[inline]
pub const fn host_native_arch() -> Option<NativeArch> {
    #[cfg(target_arch = "aarch64")]
    {
        Some(NativeArch::AArch64)
    }
    #[cfg(target_arch = "x86_64")]
    {
        Some(NativeArch::X86_64)
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        None
    }
}

/// Returns `true` when the current host `(arch, os)` has both a Verum-owned
/// native code emitter and a verified W^X executable-memory backend.
#[inline]
pub const fn host_supports_native_jit() -> bool {
    #[cfg(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        any(
            target_os = "macos",
            target_os = "linux",
            target_os = "freebsd",
            target_os = "windows",
        )
    ))]
    {
        true
    }
    #[cfg(not(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        any(
            target_os = "macos",
            target_os = "linux",
            target_os = "freebsd",
            target_os = "windows",
        )
    )))]
    {
        false
    }
}

/// One entry mapping a VBC bytecode PC to its emitted native code byte offset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PcMapEntry {
    pub vbc_pc: u32,
    pub native_offset: u32,
}

/// Target-neutral output of a baseline native code emitter before W^X mapping.
#[derive(Debug, Clone)]
pub struct EmittedCode {
    pub code: List<u8>,
    pub pc_map: List<PcMapEntry>,
    /// Exact VBC byte PCs for which a deopt stub was emitted (backedge fuel,
    /// division-by-zero, cold deopt op, or callee deopt check). Only these PCs
    /// require retained flow-sensitive `ScalarSlotKind` snapshots in `JitCache`.
    pub deopt_pcs: List<u32>,
    /// Optional byte offset within `code` of a zero-frame register-only fast
    /// leaf entry when the region is pure, deopt-free, loop-free, call-free,
    /// and fits in caller-saved registers.
    pub fast_entry_offset: Option<usize>,
}

/// Pure-Rust IEEE-754 `f64::exp` trampoline invoked by native baseline JIT
/// regions for `MathSubOpcode::ExpF64` (exact parity with Tier-0, zero C/C++).
pub(crate) extern "C" fn jit_math_exp_f64(x: f64) -> f64 {
    x.exp()
}

/// Pure-Rust IEEE-754 `f64::ln` trampoline invoked by native baseline JIT
/// regions for `MathSubOpcode::LogF64` (exact parity with Tier-0, zero C/C++).
pub(crate) extern "C" fn jit_math_ln_f64(x: f64) -> f64 {
    x.ln()
}

/// Pure-Rust saturating `f64 -> i64` truncation (`x.trunc() as i64`), matching
/// Tier-0 (`data_movement.rs`) and AArch64 `fcvtzs` identically on NaN/±Inf/overflow.
pub(crate) extern "C" fn jit_f64_to_i64_trunc(x: f64) -> i64 {
    x.trunc() as i64
}

/// Pure-Rust saturating `f64 -> i64` floor (`x.floor() as i64`), matching Tier-0
/// and AArch64 `fcvtms` identically on NaN/±Inf/overflow.
pub(crate) extern "C" fn jit_f64_to_i64_floor(x: f64) -> i64 {
    x.floor() as i64
}

/// Pure-Rust saturating `f64 -> i64` ceil (`x.ceil() as i64`), matching Tier-0
/// and AArch64 `fcvtps` identically on NaN/±Inf/overflow.
pub(crate) extern "C" fn jit_f64_to_i64_ceil(x: f64) -> i64 {
    x.ceil() as i64
}

/// Pure-Rust saturating `f64 -> i64` round-half-away-from-zero (`x.round() as i64`),
/// matching Tier-0 and AArch64 `fcvtas` identically on NaN/±Inf/overflow.
pub(crate) extern "C" fn jit_f64_to_i64_round(x: f64) -> i64 {
    x.round() as i64
}

/// Record views count physical fields. Array views use the same extent
/// as the bounds proof and native code. Lists have no declared length.
pub(super) fn declared_view_len(kind: &ViewKind) -> Option<u64> {
    match kind {
        ViewKind::Record { field_count, .. } => Some(u64::from(*field_count)),
        _ => loop_profile::extent(kind),
    }
}

/// Returns the runtime-validated exact element count for `view_idx` when
/// `region.view_params` guarantees a fixed compile-time length (`FixedArray`
/// or `RecordFieldArray { fixed_len: Some(len) }`), enabling immediate bounds
/// checks (`cmp ridx, #N`) without loading or pinning `JitArrayView.len`.
#[inline]
pub(crate) fn view_fixed_len(region: &VerifiedScalarRegion, view_idx: u8) -> Option<u64> {
    // Slots are ABI indices assigned by the verifier. A mismatched
    // descriptor cannot authorize substituting an immediate bound.
    let view = region.view_params.get(usize::from(view_idx))?;
    if view.view_idx != view_idx {
        return None;
    }
    loop_profile::extent(&view.kind)
}

/// A linked reader can borrow a contiguous slice of the incoming ABI table
/// until it returns. The verifier already matched each element kind, parent
/// and extent. No pointer is retained across a call or a view refresh.
pub(super) fn call_view_window(
    region: &VerifiedScalarRegion,
    item: &VerifiedInstruction,
) -> Option<u8> {
    let (map, count) = item.call_view_map.as_ref()?;
    let child = item.native_callee.as_ref()?;
    if *count == 0 || *count != child.callee_view_count {
        return None;
    }
    let first = map[0];
    for (i, &slot) in map.get(..usize::from(*count))?.iter().enumerate() {
        let src = region.view_params.get(usize::from(slot))?;
        let dst = child.callee_view_params[i]?;
        if usize::from(slot) != usize::from(first) + i
            || src.view_idx != slot
            || usize::from(dst.view_idx) != i
            || src.writable
            || dst.writable
        {
            return None;
        }
    }
    Some(first)
}

#[cfg(test)]
#[path = "../../tests/interpreter/jit_view_window.rs"]
mod view_window;

/// True iff `region` qualifies for the zero-frame, register-only Float fast
/// leaf ABI (`(D0..D3) -> D0` on AArch64, `(XMM0..XMM3) -> XMM0` on x86_64):
/// pure, deopt-free, loop-free, call-free, helper-free, `<= 4` `UnboxedF64`
/// params, `UnboxedF64` return, `<= 14` registers, and only inline Float/Bool
/// scalar ops (covering `clampf`, `minf`, `maxf`, `lerp`, `hypotf`, etc.).
pub(crate) fn is_float_fast_leaf_eligible(region: &VerifiedScalarRegion) -> bool {
    if region.has_calls
        || region.has_backedge
        || region.has_deopt_ops
        || region.has_runtime_ops
        || !region.view_params.is_empty()
        || region.returns_unit
        || region.param_count > 4
        || usize::from(region.register_count) > 14
        || region.return_rep != ValueRep::UnboxedF64
        || !region
            .param_reps
            .iter()
            .all(|r| *r == ValueRep::UnboxedF64)
        || has_math_helper_calls(region)
    {
        return false;
    }
    for (idx, item) in region.instructions.iter().enumerate() {
        if item.deopt_to_tier0 {
            return false;
        }
        match &item.instr {
            Instruction::Nop
            | Instruction::DropTyped { .. }
            | Instruction::Jmp { .. }
            | Instruction::JmpIf { .. }
            | Instruction::JmpNot { .. }
            | Instruction::LoadF { .. }
            | Instruction::LoadTrue { .. }
            | Instruction::LoadFalse { .. }
            | Instruction::LoadUnit { .. }
            | Instruction::Not { .. }
            | Instruction::CmpF { .. }
            | Instruction::Ret { .. } => {}
            Instruction::Mov { src, .. } | Instruction::CloneTyped { src, .. } => {
                let sk = item
                    .in_slot_kinds
                    .get(usize::from(src.0))
                    .copied()
                    .unwrap_or(ScalarSlotKind::Unknown);
                if !matches!(sk, ScalarSlotKind::Float | ScalarSlotKind::Bool) {
                    return false;
                }
            }
            Instruction::LoadK { dst, .. } => {
                let is_float = region
                    .instructions
                    .get(idx + 1)
                    .and_then(|next| next.in_slot_kinds.get(usize::from(dst.0)))
                    .is_some_and(|k| *k == ScalarSlotKind::Float);
                if !is_float || item.const_bits.is_none() {
                    return false;
                }
            }
            Instruction::BinaryF { op, .. } => {
                if !matches!(
                    op,
                    BinaryFloatOp::Add
                        | BinaryFloatOp::Sub
                        | BinaryFloatOp::Mul
                        | BinaryFloatOp::Div
                ) {
                    return false;
                }
            }
            Instruction::UnaryF { op, .. } => {
                if !matches!(
                    op,
                    UnaryFloatOp::Neg | UnaryFloatOp::Abs | UnaryFloatOp::Sqrt
                ) {
                    return false;
                }
            }
            Instruction::MathExtended { sub_op, operands } => {
                if !matches!(
                    decode_pure_unary_math_f64(*sub_op, operands),
                    Some((MathSubOpcode::AbsF64 | MathSubOpcode::SqrtF64, _, _))
                ) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

/// Encode an IEEE-754 binary64 bit pattern into AArch64's 8-bit `FMOV Dd, #imm8`
/// immediate if representable (`(-1)^s * (16 + m) / 16 * 2^(e - 3)`, i.e.
/// exponent in `1020..=1027` and low 48 mantissa bits zero). Covers `±1.0`,
/// `±2.0`, `±0.5`, `±0.25`, `±0.125`, `±1.5`, `±3.0`, `±4.0`, `±8.0`, `±16.0`, etc.
#[inline]
pub(crate) fn encode_aarch64_fmov_imm8(bits: u64) -> Option<u8> {
    if (bits & 0x0000_FFFF_FFFF_FFFF) != 0 {
        return None;
    }
    let exp = ((bits >> 52) & 0x7FF) as u16;
    if !(1020..=1027).contains(&exp) {
        return None;
    }
    let sign = ((bits >> 63) & 1) as u8;
    let b = u8::from(exp < 1024);
    let cd = (exp & 3) as u8;
    let frac4 = ((bits >> 48) & 0xF) as u8;
    Some((sign << 7) | (b << 6) | (cd << 4) | frac4)
}

/// Returns `true` when `region` contains an active (non-deopt) unary `ExpF64`
/// or `LogF64` instruction requiring a helper call.
pub(crate) fn has_math_helper_calls(region: &VerifiedScalarRegion) -> bool {
    region.instructions.iter().any(|item| {
        !item.deopt_to_tier0
            && matches!(
                &item.instr,
                Instruction::MathExtended { sub_op, operands }
                    if matches!(
                        decode_pure_unary_math_f64(*sub_op, operands),
                        Some((MathSubOpcode::ExpF64 | MathSubOpcode::LogF64, _, _))
                    )
            )
    })
}

/// True when signed `a / d` and `a % d` can be strength-reduced without
/// division-by-zero (`d == 0`), `i64::MIN / -1` overflow (`d == -1`), or
/// `|d|` overflow (`d == i64::MIN`).
#[inline]
pub(crate) fn can_strength_reduce_div_const(d: i64) -> bool {
    d != 0 && d != -1 && d != i64::MIN
}

/// Hacker's Delight (2nd ed., §10-4) 64-bit signed division magic multiplier
/// `(magic, shift)` computed in `u128` for overflow-free exactness across all
/// `d` with `|d| >= 2` and `d != i64::MIN`.
pub(crate) fn signed_div_magic(d: i64) -> (i64, u32) {
    debug_assert!(d.unsigned_abs() >= 2 && d != i64::MIN);
    let ad = u128::from(d.unsigned_abs());
    let two63: u128 = 1u128 << 63;
    let t: u128 = two63 + u128::from(d < 0);
    let anc: u128 = t - 1 - (t % ad);
    let mut p: u32 = 63;
    let mut q1: u128 = two63 / anc;
    let mut r1: u128 = two63 - q1 * anc;
    let mut q2: u128 = two63 / ad;
    let mut r2: u128 = two63 - q2 * ad;
    loop {
        p += 1;
        q1 <<= 1;
        r1 <<= 1;
        if r1 >= anc {
            q1 += 1;
            r1 -= anc;
        }
        q2 <<= 1;
        r2 <<= 1;
        if r2 >= ad {
            q2 += 1;
            r2 -= ad;
        }
        let delta = ad - r2;
        if !(q1 < delta || (q1 == delta && r1 == 0)) {
            break;
        }
    }
    let mut mag = (q2 + 1) as u64 as i64;
    if d < 0 {
        mag = mag.wrapping_neg();
    }
    (mag, p - 64)
}

/// Count how many instructions in `region` branch to each instruction index.
/// `pred_counts[i] > 0` iff `i` is a branch target; `pred_counts[join] == 1`
/// lets a converted diamond preserve register cache across its eliminated join.
pub(crate) fn compute_branch_pred_counts(region: &VerifiedScalarRegion) -> List<u32> {
    let mut counts = List::with_capacity(region.instructions.len());
    counts.resize(region.instructions.len(), 0u32);
    for item in region.instructions.iter() {
        if let Some((target_idx, _, _)) = item.branch_target
            && target_idx < counts.len()
        {
            counts[target_idx] = counts[target_idx].saturating_add(1);
        }
    }
    counts
}

/// Within a single body the resume PC determines the unpaid prefix,
/// and the status selects its charge. The complete flush also includes
/// the outstanding child frame. Match only adjacent equivalent exits
/// so each guard still branches directly to its own recovery code.
#[derive(Default)]
pub(super) struct ColdExit<'a, F> {
    last: Option<(u32, u32, &'a F, usize)>,
}

impl<'a, F: Eq> ColdExit<'a, F> {
    #[inline]
    pub(super) fn reuse(&mut self, pc: u32, status: u32, flush: &'a F, pos: usize) -> Option<usize> {
        if let Some((old_pc, old_status, old_flush, target)) = self.last
            && old_pc == pc && old_status == status && old_flush == flush
        {
            return Some(target);
        }
        self.last = Some((pc, status, flush, pos));
        None
    }
}

/// Keep one snapshot PC per instruction in first-stub order. An earlier
/// branch target may recur after unrelated guards, even with another status.
/// The completed body no longer needs its dense predecessor counters. Every
/// instruction contributes at most one branch, leaving MAX free as a marker.
#[inline]
pub(super) fn record_deopt_pc(
    region: &VerifiedScalarRegion,
    seen: &mut [u32],
    pcs: &mut List<u32>,
    pc: u32,
) -> usize {
    const _: () = assert!(super::verify::MAX_JIT_INSTRUCTIONS < u32::MAX as usize);
    let index = *region.pc_to_index.get(&pc).expect("verified exit PC");
    if seen[index] != u32::MAX {
        seen[index] = u32::MAX;
        pcs.push(pc);
    }
    index
}

/// Exact region-wide backward register liveness bitset shared across backends.
pub(crate) struct RegionLiveness {
    words_per_instr: usize,
    live_in: List<u64>,
}

impl RegionLiveness {
    #[inline]
    pub(crate) fn is_live_in(&self, instr_idx: usize, reg: u16) -> bool {
        let w = usize::from(reg) / 64;
        if w >= self.words_per_instr {
            return true;
        }
        let bit = 1u64 << (usize::from(reg) & 63);
        (self.live_in[instr_idx * self.words_per_instr + w] & bit) != 0
    }
}

pub(crate) fn instr_uses_defs(
    item: &VerifiedInstruction,
    direct_methods: &[super::runtime_bridge::DirectMethodEntry],
    reg_count: u16,
    mut on_use: impl FnMut(u16),
    mut on_def: impl FnMut(u16),
) {
    if item.deopt_to_tier0 {
        for r in 0..reg_count {
            on_use(r);
        }
        return;
    }
    if item.fused_method_noop {
        return;
    }
    match &item.instr {
        Instruction::Nop
        | Instruction::Jmp { .. }
        | Instruction::TryBegin { .. }
        | Instruction::TryEnd
        | Instruction::RetV => {}
        Instruction::DropTyped { src, type_ref } => {
            if matches!(type_ref, TypeRef::Concrete(id) if *id == TypeId::TEXT)
                || runtime_list_text_drop_base(type_ref).is_some()
                || runtime_maybe_scalar_drop_base(type_ref).is_some()
                || runtime_scalar_array_type(type_ref).is_some()
                || runtime_owned_record_drop_type_id(type_ref).is_some()
            {
                on_use(src.0);
                on_def(src.0);
            }
        }
        Instruction::TextExtended { sub_op, operands } => {
            if let Some(op) = decode_runtime_text_op(*sub_op, operands) {
                match op {
                    RuntimeTextOp::Trim { dst, text, mode } => {
                        on_use(text.0);
                        on_use(mode.0);
                        on_def(dst.0);
                    }
                    RuntimeTextOp::HasPrefix { dst, text, prefix } => {
                        on_use(text.0);
                        on_use(prefix.0);
                        on_def(dst.0);
                    }
                    RuntimeTextOp::HasSuffix { dst, text, suffix } => {
                        on_use(text.0);
                        on_use(suffix.0);
                        on_def(dst.0);
                    }
                    RuntimeTextOp::Eq { dst, lhs, rhs } => {
                        on_use(lhs.0);
                        on_use(rhs.0);
                        on_def(dst.0);
                    }
                    RuntimeTextOp::IntToText { dst, src } => {
                        on_use(src.0);
                        on_def(dst.0);
                    }
                    RuntimeTextOp::ByteLen { dst, text } => {
                        on_use(text.0);
                        on_def(dst.0);
                    }
                    RuntimeTextOp::Split { dst, text, sep } => {
                        on_use(text.0);
                        on_use(sep.0);
                        on_def(dst.0);
                    }
                }
            } else {
                for r in 0..reg_count {
                    on_use(r);
                }
            }
        }
        Instruction::Mov { dst, src }
        | Instruction::CloneTyped { dst, src, .. }
        | Instruction::Not { dst, src }
        | Instruction::CvtIF { dst, src }
        | Instruction::CvtBI { dst, src }
        | Instruction::CvtFI { dst, src, .. }
        | Instruction::CvtToF { dst, src }
        | Instruction::CvtToI { dst, src }
        | Instruction::UnaryI { dst, src, .. }
        | Instruction::UnaryF { dst, src, .. } => {
            on_use(src.0);
            on_def(dst.0);
        }
        Instruction::MathExtended { sub_op, operands } => {
            if let Some((_, dst, src)) = decode_pure_unary_math_f64(*sub_op, operands) {
                on_use(src.0);
                on_def(dst.0);
            } else {
                for r in 0..reg_count {
                    on_use(r);
                }
            }
        }
        Instruction::MemExtended { sub_op, operands } => {
            if let Some((list_r, val_r, count_r)) = decode_list_fill(*sub_op, operands) {
                on_use(list_r.0);
                on_use(val_r.0);
                on_use(count_r.0);
            } else {
                for r in 0..reg_count {
                    on_use(r);
                }
            }
        }
        Instruction::LoadI { dst, .. }
        | Instruction::LoadSmallI { dst, .. }
        | Instruction::LoadF { dst, .. }
        | Instruction::LoadK { dst, .. }
        | Instruction::LoadUnit { dst }
        | Instruction::LoadTrue { dst }
        | Instruction::LoadFalse { dst } => {
            on_def(dst.0);
        }
        Instruction::Concat { dst, a, b }
        | Instruction::BinaryI { dst, a, b, .. }
        | Instruction::BinaryF { dst, a, b, .. }
        | Instruction::CmpI { dst, a, b, .. }
        | Instruction::CmpF { dst, a, b, .. } => {
            on_use(a.0);
            on_use(b.0);
            on_def(dst.0);
        }
        Instruction::Bitwise { op, dst, a, b } => {
            on_use(a.0);
            if *op != BitwiseOp::Not {
                on_use(b.0);
            }
            on_def(dst.0);
        }
        Instruction::Len { dst, arr, .. } => {
            on_use(arr.0);
            on_def(dst.0);
        }
        Instruction::NewList { dst, .. } | Instruction::New { dst, .. } => {
            on_def(dst.0);
        }
        Instruction::ListPush { list, val } => {
            on_use(list.0);
            on_use(val.0);
        }
        Instruction::GetE { dst, arr, idx } => {
            on_use(arr.0);
            on_use(idx.0);
            on_def(dst.0);
        }
        Instruction::SetE { arr, idx, value } => {
            on_use(arr.0);
            on_use(idx.0);
            on_use(value.0);
        }
        Instruction::GetF { dst, obj, .. } => {
            on_use(obj.0);
            on_def(dst.0);
        }
        Instruction::SetF { obj, value, .. } => {
            on_use(obj.0);
            on_use(value.0);
        }
        Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
            on_use(cond.0);
        }
        Instruction::JmpCmp { a, b, .. } => {
            on_use(a.0);
            on_use(b.0);
        }
        Instruction::Call { dst, args, .. } => {
            if let Some(rc) = item.ref_call {
                on_use(rc.owner_reg.0);
            } else {
                for k in 0..u16::from(args.count) {
                    on_use(args.start.0 + k);
                }
            }
            on_def(dst.0);
        }
        Instruction::Ref { .. }
        | Instruction::ChkRef { .. }
        | Instruction::RefLocal { .. }
        | Instruction::SetCallWitness { .. } => {}
        Instruction::Deref { dst, .. } => {
            if let Some(src) = item.deref_local_src {
                on_use(src.0);
                on_def(dst.0);
            } else {
                for r in 0..reg_count {
                    on_use(r);
                }
            }
        }
        Instruction::CallM {
            dst,
            receiver,
            args,
            ..
        } if item.direct_method_idx.is_some() => {
            let dm_idx = usize::from(item.direct_method_idx.expect("direct_method_idx"));
            if let Some(spec) = direct_methods.get(dm_idx) {
                match spec.fusion {
                    super::runtime_bridge::DirectMethodFusion::MapGetUnwrapOr {
                        default_const,
                        default_reg,
                        maybe_reg,
                    } => {
                        on_use(spec.recv_reg);
                        on_use(spec.arg0_reg);
                        if default_const.is_none() {
                            on_use(default_reg);
                        }
                        // Ensure `osr_window_words` covers the retired intermediate
                        // `maybe_reg` slot while keeping at most one `on_def`.
                        on_use(maybe_reg);
                        on_def(dst.0);
                    }
                    _ => {
                        on_use(item.direct_method_recv.unwrap_or(*receiver).0);
                        for k in 0..u16::from(args.count) {
                            on_use(args.start.0 + k);
                        }
                        on_def(dst.0);
                    }
                }
            } else {
                on_use(item.direct_method_recv.unwrap_or(*receiver).0);
                for k in 0..u16::from(args.count) {
                    on_use(args.start.0 + k);
                }
                on_def(dst.0);
            }
        }
        Instruction::Ret { value } => {
            on_use(value.0);
        }
        _ => {
            for r in 0..reg_count {
                on_use(r);
            }
        }
    }
}

pub(crate) fn compute_region_liveness(region: &VerifiedScalarRegion) -> RegionLiveness {
    let n = region.instructions.len();
    let reg_count = region.register_count.max(1);
    let words = usize::from(reg_count).div_ceil(64).max(1);
    let mut live_in = List::from_elem(0u64, n * words);
    let mut flow = super::liveness::Flow::new(n);
    for (i, item) in region.instructions.iter().enumerate() {
        let base = i * words;
        // A failing guard observes the incoming destination as well as every
        // other scalar the verifier requires Tier 0 to restore. Seed uses at
        // the resume PC so ordinary def/use propagation still kills values
        // overwritten earlier, including across branches and register reuse.
        if !item.deopt_to_tier0 {
            item.for_each_deopt_resume_index(i, n, |resume| {
                for (r, kind) in region.instructions[resume].in_slot_kinds.iter().enumerate() {
                    if kind.is_live_value() {
                        live_in[resume * words + r / 64] |= 1u64 << (r & 63);
                    }
                }
            });
        }
        let mut definition = None;
        instr_uses_defs(
            item,
            region.direct_methods.as_slice(),
            reg_count,
            |r| {
                let w = usize::from(r) / 64;
                if w < words {
                    live_in[base + w] |= 1u64 << (usize::from(r) & 63);
                }
            },
            |r| {
                // The native instruction set has at most one destination.
                // If a future operation has several, never forget a live
                // value by silently keeping just the last definition.
                assert!(definition.is_none());
                definition = Some(r);
            },
        );
        let branch = item.branch_target.map(|(t, _, _)| t).filter(|&t| t < n);
        let (fall, jump) = match item.instr {
            Instruction::Ret { .. } | Instruction::RetV => (false, None),
            Instruction::Jmp { .. } => (false, branch),
            Instruction::JmpIf { .. } | Instruction::JmpNot { .. } | Instruction::JmpCmp { .. } => (true, branch),
            _ => (true, None),
        };
        flow.set(i, definition, fall, jump);
    }
    flow.solve(|pred, at, def| {
        let mut changed = false;
        for w in 0..words {
            let mut bits = live_in[at * words + w];
            if let Some(r) = def && usize::from(r) / 64 == w {
                bits &= !(1u64 << (r & 63));
            }
            let dest = &mut live_in[pred * words + w];
            changed |= bits & !*dest != 0;
            *dest |= bits;
        }
        changed
    });
    RegionLiveness {
        words_per_instr: words,
        live_in,
    }
}

/// Returns `true` when `region` contains an active `CvtFI` or Float `CvtToI`
/// instruction that may invoke a host C-ABI helper call on x86_64.
pub(crate) fn has_x86_cvt_fi_calls(region: &VerifiedScalarRegion) -> bool {
    region.instructions.iter().any(|item| {
        !item.deopt_to_tier0
            && match &item.instr {
                Instruction::CvtFI { .. } => true,
                Instruction::CvtToI { src, .. } => {
                    item.in_slot_kinds.get(usize::from(src.0)).copied()
                        == Some(ScalarSlotKind::Float)
                }
                _ => false,
            }
    })
}

/// One loop-invariant GPR allocation chosen by [`compute_loop_reg_plan`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LoopGprAlloc {
    /// Whole-region monomorphic `Int`/`Bool` register promoted to a callee-saved GPR.
    PromotedInt(u16),
    /// Loop-invariant `JitArrayView.data` pointer for `view_idx`.
    ViewData(u8),
    /// Loop-invariant `JitArrayView.len` value for `view_idx`.
    ViewLen(u8),
}

/// Target-neutral loop register promotion and view-pinning plan for a single
/// [`VerifiedScalarRegion`].
#[derive(Debug, Clone, Default)]
pub(crate) struct LoopRegPlan {
    pub gprs: List<LoopGprAlloc>,
    pub promoted_floats: List<u16>,
}

/// The two emitters choose a register budget and whether CvtFI uses
/// a helper. All facts refer to one final instruction numbering, after
/// inlining and OSR stitching. A proof that removes a length guard must
/// also remove its register demand.
pub(super) struct NativeTarget {
    pub gprs: usize,
    pub floats: usize,
    pub cvt_fi_clears_cache: bool,
}

pub(super) struct NativePlan {
    pub pred_counts: List<u32>,
    pub index_bounds: IndexBounds,
    pub liveness: RegionLiveness,
    pub store_elision: StoreElisionPlan,
    pub loop_plan: LoopRegPlan,
}

pub(super) struct IndexBounds(List<bool>);

impl IndexBounds {
    #[inline]
    pub(super) fn proven(&self, index: usize) -> bool {
        self.0.get(index).copied().unwrap_or(false)
    }
}

impl NativePlan {
    pub(super) fn build(region: &VerifiedScalarRegion, target: NativeTarget) -> Self {
        let pred_counts = compute_branch_pred_counts(region);
        let index_bounds = IndexBounds(super::index_ranges::proven_bounds(region, &pred_counts));
        let liveness = compute_region_liveness(region);
        let store_elision = compute_cold_deopt_store_elision_plan(
            region, &pred_counts, &liveness, target.cvt_fi_clears_cache,
        );
        let loop_plan = compute_loop_reg_plan(
            region, &index_bounds, &liveness, &store_elision, target.gprs, target.floats,
        );
        Self { pred_counts, index_bounds, liveness, store_elision, loop_plan }
    }
}

/// Compute loop-nest-weighted callee-saved GPR/FP register promotions and
/// loop-invariant view (`data`/`len`) pinnings for a region containing at
/// least one backedge (`region.has_backedge`).
///
/// Soundness invariants guaranteed by this planner:
/// 1. Every promoted Int/Bool or Float register is strictly monomorphic across
///    the entire region: every live read has the exact matching `ScalarSlotKind`
///    and every write enters the corresponding typed emitter path.
/// 2. No `view_params` register or `Unit`/`ArrayView`/`RecordView`/`Unknown`
///    register is ever promoted.
/// 3. Inner loops dominate outer loops exponentially (`8^depth`), and registers
///    live across a backedge header are prioritized over short-lived temps.
fn compute_loop_reg_plan(
    region: &VerifiedScalarRegion,
    index_bounds: &IndexBounds,
    liv: &RegionLiveness,
    store_elision: &StoreElisionPlan,
    max_gprs: usize,
    max_floats: usize,
) -> LoopRegPlan {
    if !region.has_backedge || (max_gprs == 0 && max_floats == 0) {
        return LoopRegPlan::default();
    }
    let n = region.instructions.len();
    let reg_count = usize::from(region.register_count).min(4096);
    if n == 0 || reg_count == 0 {
        return LoopRegPlan::default();
    }

    // 1. Compute loop weights and the union of live-ins at loop headers.
    let mut weights = List::from_elem(0u32, n);
    let mut headers = List::from_elem(0u64, reg_count.div_ceil(64));
    if !loop_profile::summarize(
        &mut weights,
        |idx| match region.instructions[idx].branch_target {
            Some((target, _, true)) => Some(target),
            _ => None,
        },
        liv.words_per_instr,
        &liv.live_in,
        &mut headers,
    ) {
        return LoopRegPlan::default();
    }
    let live_at_header = |r: usize| headers[r / 64] & (1u64 << (r & 63)) != 0;

    // 2. Strict whole-region monomorphism analysis + loop-weighted use/def scoring.
    let mut int_ok: List<bool> = List::with_capacity(reg_count);
    int_ok.resize(reg_count, true);
    let mut float_ok: List<bool> = List::with_capacity(reg_count);
    float_ok.resize(reg_count, true);
    let mut int_use: List<u32> = List::with_capacity(reg_count);
    int_use.resize(reg_count, 0);
    let mut int_def: List<u32> = List::with_capacity(reg_count);
    int_def.resize(reg_count, 0);
    let mut int_non_small_const_def: List<bool> = List::with_capacity(reg_count);
    int_non_small_const_def.resize(reg_count, false);
    let mut reg_needs_mem_in_loop: List<bool> = List::with_capacity(reg_count);
    reg_needs_mem_in_loop.resize(reg_count, false);
    let mut float_use: List<u32> = List::with_capacity(reg_count);
    float_use.resize(reg_count, 0);
    let mut float_def: List<u32> = List::with_capacity(reg_count);
    float_def.resize(reg_count, 0);

    for vp in region.view_params.iter() {
        let r = usize::from(vp.param_idx);
        if r < reg_count {
            int_ok[r] = false;
            float_ok[r] = false;
        }
    }

    let num_views = region.view_params.len();
    // One bounded table for the whole scan. Decode each view exactly
    // once, independently of how many GetE/SetE operations use it.
    let mut views = [loop_profile::ViewScore::default(); super::verify::MAX_JIT_VIEWS];
    if num_views > views.len() {
        return LoopRegPlan::default();
    }
    for (i, view) in region.view_params.iter().enumerate() {
        if usize::from(view.view_idx) != i {
            return LoopRegPlan::default();
        }
        views[i] = loop_profile::ViewScore::new(&view.kind);
    }

    let disqualify_all = |iok: &mut List<bool>, fok: &mut List<bool>| {
        for r in 0..reg_count {
            iok[r] = false;
            fok[r] = false;
        }
    };

    for (idx, item) in region.instructions.iter().enumerate() {
        let w = weights[idx];
        let in_loop = w >= 8;

        for (r, &k) in item.in_slot_kinds.iter().enumerate().take(reg_count) {
            match k {
                ScalarSlotKind::Float => int_ok[r] = false,
                ScalarSlotKind::Int | ScalarSlotKind::Bool => float_ok[r] = false,
                ScalarSlotKind::Unit
                | ScalarSlotKind::TaggedValue
                | ScalarSlotKind::TextList
                | ScalarSlotKind::OwnedRecord { .. }
                | ScalarSlotKind::ArrayView { .. }
                | ScalarSlotKind::RecordView { .. } => {
                    int_ok[r] = false;
                    float_ok[r] = false;
                }
                ScalarSlotKind::Unknown | ScalarSlotKind::Dead => {}
            }
        }

        if item.deopt_to_tier0 || item.fused_method_noop {
            continue;
        }

        let kind_of = |r: u16| -> ScalarSlotKind {
            item.in_slot_kinds
                .get(usize::from(r))
                .copied()
                .unwrap_or(ScalarSlotKind::Unknown)
        };
        let next_kind_of = |r: u16| -> ScalarSlotKind {
            region
                .instructions
                .get(idx + 1)
                .and_then(|next| next.in_slot_kinds.get(usize::from(r)).copied())
                .unwrap_or(ScalarSlotKind::Unknown)
        };

        macro_rules! use_int {
            ($reg:expr) => {{
                let r = usize::from($reg);
                if r < reg_count {
                    float_ok[r] = false;
                    if !matches!(kind_of($reg), ScalarSlotKind::Int | ScalarSlotKind::Bool) {
                        int_ok[r] = false;
                    } else if in_loop {
                        int_use[r] = int_use[r].saturating_add(w);
                    }
                }
            }};
        }
        macro_rules! use_float {
            ($reg:expr) => {{
                let r = usize::from($reg);
                if r < reg_count {
                    int_ok[r] = false;
                    if kind_of($reg) != ScalarSlotKind::Float {
                        float_ok[r] = false;
                    } else if in_loop {
                        float_use[r] = float_use[r].saturating_add(w);
                    }
                }
            }};
        }
        macro_rules! def_int {
            ($reg:expr, $non_small_const:expr) => {{
                let r = usize::from($reg);
                if r < reg_count {
                    float_ok[r] = false;
                    if $non_small_const {
                        int_non_small_const_def[r] = true;
                    }
                    if in_loop {
                        int_def[r] = int_def[r].saturating_add(w);
                        if store_elision.needs_mem_store[idx] {
                            reg_needs_mem_in_loop[r] = true;
                        }
                    }
                }
            }};
        }
        macro_rules! def_float {
            ($reg:expr) => {{
                let r = usize::from($reg);
                if r < reg_count {
                    int_ok[r] = false;
                    if in_loop {
                        float_def[r] = float_def[r].saturating_add(w);
                        if store_elision.needs_mem_store[idx] {
                            reg_needs_mem_in_loop[r] = true;
                        }
                    }
                }
            }};
        }
        macro_rules! disq {
            ($reg:expr) => {{
                let r = usize::from($reg);
                if r < reg_count {
                    int_ok[r] = false;
                    float_ok[r] = false;
                }
            }};
        }

        match &item.instr {
            Instruction::Nop
            | Instruction::Jmp { .. }
            | Instruction::TryBegin { .. }
            | Instruction::TryEnd
            | Instruction::Ref { .. }
            | Instruction::ChkRef { .. }
            | Instruction::RefLocal { .. }
            | Instruction::SetCallWitness { .. }
            | Instruction::RetV => {}
            Instruction::Deref { dst, .. } => {
                if let Some(src) = item.deref_local_src {
                    if *dst != src {
                        match kind_of(src.0) {
                            ScalarSlotKind::Int | ScalarSlotKind::Bool => {
                                use_int!(src.0);
                                def_int!(dst.0, true);
                            }
                            ScalarSlotKind::Float => {
                                use_float!(src.0);
                                def_float!(dst.0);
                            }
                            _ => {
                                disq!(src.0);
                                disq!(dst.0);
                            }
                        }
                    }
                } else {
                    disqualify_all(&mut int_ok, &mut float_ok);
                }
            }
            Instruction::CallM {
                dst,
                receiver,
                args,
                ..
            } if item.direct_method_idx.is_some() => {
                let dm_idx = usize::from(item.direct_method_idx.expect("direct_method_idx"));
                if let Some(spec) = region.direct_methods.get(dm_idx)
                    && let super::runtime_bridge::DirectMethodFusion::MapGetUnwrapOr {
                        default_const,
                        default_reg,
                        maybe_reg,
                    } = spec.fusion
                {
                    disq!(spec.recv_reg);
                    disq!(spec.arg0_reg);
                    disq!(maybe_reg);
                    if default_const.is_none() {
                        disq!(default_reg);
                    }
                } else {
                    disq!(item.direct_method_recv.unwrap_or(*receiver).0);
                    for k in 0..u16::from(args.count) {
                        let ar = args.start.0 + k;
                        match kind_of(ar) {
                            ScalarSlotKind::Int | ScalarSlotKind::Bool => use_int!(ar),
                            ScalarSlotKind::Float => use_float!(ar),
                            _ => disq!(ar),
                        }
                    }
                }
                match next_kind_of(dst.0) {
                    ScalarSlotKind::Int | ScalarSlotKind::Bool => def_int!(dst.0, true),
                    ScalarSlotKind::Float => def_float!(dst.0),
                    _ => disq!(dst.0),
                }
            }
            Instruction::DropTyped { src, type_ref } => {
                if matches!(type_ref, TypeRef::Concrete(id) if *id == TypeId::TEXT)
                    || runtime_list_text_drop_base(type_ref).is_some()
                    || runtime_maybe_scalar_drop_base(type_ref).is_some()
                    || runtime_scalar_array_type(type_ref).is_some()
                    || runtime_owned_record_drop_type_id(type_ref).is_some()
                {
                    disq!(src.0);
                }
            }
            Instruction::NewList { dst, .. } | Instruction::New { dst, .. } => {
                disq!(dst.0);
            }
            Instruction::ListPush { list, val } => {
                disq!(list.0);
                match kind_of(val.0) {
                    ScalarSlotKind::Int | ScalarSlotKind::Bool => use_int!(val.0),
                    ScalarSlotKind::Float => use_float!(val.0),
                    _ => disq!(val.0),
                }
            }
            Instruction::Concat { dst, a, b } => {
                disq!(a.0);
                disq!(b.0);
                disq!(dst.0);
            }
            Instruction::TextExtended { sub_op, operands } => {
                if let Some(op) = decode_runtime_text_op(*sub_op, operands) {
                    match op {
                        RuntimeTextOp::Trim { dst, text, mode } => {
                            disq!(text.0);
                            use_int!(mode.0);
                            disq!(dst.0);
                        }
                        RuntimeTextOp::HasPrefix { dst, text, prefix } => {
                            disq!(text.0);
                            disq!(prefix.0);
                            def_int!(dst.0, true);
                        }
                        RuntimeTextOp::HasSuffix { dst, text, suffix } => {
                            disq!(text.0);
                            disq!(suffix.0);
                            def_int!(dst.0, true);
                        }
                        RuntimeTextOp::Eq { dst, lhs, rhs } => {
                            disq!(lhs.0);
                            disq!(rhs.0);
                            def_int!(dst.0, true);
                        }
                        RuntimeTextOp::IntToText { dst, src } => {
                            use_int!(src.0);
                            disq!(dst.0);
                        }
                        RuntimeTextOp::ByteLen { dst, text } => {
                            disq!(text.0);
                            def_int!(dst.0, true);
                        }
                        RuntimeTextOp::Split { dst, text, sep } => {
                            disq!(text.0);
                            disq!(sep.0);
                            disq!(dst.0);
                        }
                    }
                } else {
                    disqualify_all(&mut int_ok, &mut float_ok);
                }
            }
            Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                if dst != src {
                    match kind_of(src.0) {
                        ScalarSlotKind::Int | ScalarSlotKind::Bool => {
                            use_int!(src.0);
                            def_int!(dst.0, true);
                        }
                        ScalarSlotKind::Float => {
                            use_float!(src.0);
                            def_float!(dst.0);
                        }
                        _ => {
                            disq!(src.0);
                            disq!(dst.0);
                        }
                    }
                }
            }
            Instruction::LoadI { dst, value } => {
                def_int!(dst.0, !(0..4096).contains(value));
            }
            Instruction::LoadSmallI { dst, value } => {
                def_int!(dst.0, *value < 0);
            }
            Instruction::LoadTrue { dst } | Instruction::LoadFalse { dst } => {
                def_int!(dst.0, false);
            }
            Instruction::LoadF { dst, .. } => {
                def_float!(dst.0);
            }
            Instruction::LoadK { dst, .. } => match next_kind_of(dst.0) {
                ScalarSlotKind::Float => def_float!(dst.0),
                ScalarSlotKind::Int | ScalarSlotKind::Bool => def_int!(dst.0, true),
                _ => disq!(dst.0),
            },
            Instruction::LoadUnit { dst } => {
                disq!(dst.0);
            }
            Instruction::Not { dst, src }
            | Instruction::CvtBI { dst, src }
            | Instruction::UnaryI { dst, src, .. } => {
                use_int!(src.0);
                def_int!(dst.0, true);
            }
            Instruction::CvtIF { dst, src } => {
                use_int!(src.0);
                def_float!(dst.0);
            }
            Instruction::CvtFI { dst, src, .. } => {
                use_float!(src.0);
                def_int!(dst.0, true);
            }
            Instruction::CvtToF { dst, src } => match kind_of(src.0) {
                ScalarSlotKind::Int | ScalarSlotKind::Bool => {
                    use_int!(src.0);
                    def_float!(dst.0);
                }
                ScalarSlotKind::Float => {
                    if dst != src {
                        use_float!(src.0);
                        def_float!(dst.0);
                    }
                }
                _ => {
                    disq!(src.0);
                    disq!(dst.0);
                }
            },
            Instruction::CvtToI { dst, src } => match kind_of(src.0) {
                ScalarSlotKind::Int => {
                    if dst != src {
                        use_int!(src.0);
                        def_int!(dst.0, true);
                    }
                }
                ScalarSlotKind::Bool => {
                    use_int!(src.0);
                    def_int!(dst.0, true);
                }
                ScalarSlotKind::Float => {
                    use_float!(src.0);
                    def_int!(dst.0, true);
                }
                _ => {
                    disq!(src.0);
                    disq!(dst.0);
                }
            },
            Instruction::BinaryI { dst, a, b, .. } | Instruction::CmpI { dst, a, b, .. } => {
                use_int!(a.0);
                use_int!(b.0);
                def_int!(dst.0, true);
            }
            Instruction::Bitwise { op, dst, a, b } => {
                use_int!(a.0);
                if *op != BitwiseOp::Not {
                    use_int!(b.0);
                }
                def_int!(dst.0, true);
            }
            Instruction::BinaryF { dst, a, b, .. } => {
                use_float!(a.0);
                use_float!(b.0);
                def_float!(dst.0);
            }
            Instruction::UnaryF { dst, src, .. } => {
                use_float!(src.0);
                def_float!(dst.0);
            }
            Instruction::MathExtended { sub_op, operands } => {
                if let Some((_, dst, src)) = decode_pure_unary_math_f64(*sub_op, operands) {
                    use_float!(src.0);
                    def_float!(dst.0);
                } else {
                    disqualify_all(&mut int_ok, &mut float_ok);
                }
            }
            Instruction::CmpF { dst, a, b, .. } => {
                use_float!(a.0);
                use_float!(b.0);
                def_int!(dst.0, true);
            }
            Instruction::Len { dst, arr, .. } => {
                if let ScalarSlotKind::ArrayView { view_idx, .. } = kind_of(arr.0)
                    && in_loop
                    && usize::from(view_idx) < num_views
                {
                    views[usize::from(view_idx)].length(w);
                }
                disq!(arr.0);
                def_int!(dst.0, true);
            }
            Instruction::GetE { dst, arr, idx: idx_reg } => {
                disq!(arr.0);
                use_int!(idx_reg.0);
                if let ScalarSlotKind::ArrayView { view_idx, elem, .. } = kind_of(arr.0) {
                    if in_loop && usize::from(view_idx) < num_views {
                        views[usize::from(view_idx)]
                            .indexed(w, index_bounds.proven(idx));
                    }
                    match elem {
                        ArrayElemKind::Float => def_float!(dst.0),
                        ArrayElemKind::Int => def_int!(dst.0, true),
                        ArrayElemKind::TaggedValue => disq!(dst.0),
                    }
                } else {
                    disq!(dst.0);
                }
            }
            Instruction::SetE { arr, idx: idx_reg, value } => {
                disq!(arr.0);
                use_int!(idx_reg.0);
                if let ScalarSlotKind::ArrayView { view_idx, elem, .. } = kind_of(arr.0) {
                    if in_loop && usize::from(view_idx) < num_views {
                        views[usize::from(view_idx)]
                            .indexed(w, index_bounds.proven(idx));
                    }
                    match elem {
                        ArrayElemKind::Float => use_float!(value.0),
                        ArrayElemKind::Int => use_int!(value.0),
                        ArrayElemKind::TaggedValue => disq!(value.0),
                    }
                } else {
                    disq!(value.0);
                }
            }
            Instruction::GetF { dst, obj, .. } => {
                disq!(obj.0);
                if let ScalarSlotKind::RecordView { view_idx, .. } = kind_of(obj.0) {
                    let vi = usize::from(view_idx);
                    match item.resolved_field_kind {
                        Some(ScalarSlotKind::Float) => {
                            if in_loop && vi < num_views {
                                views[vi].data = views[vi].data.saturating_add(w);
                            }
                            def_float!(dst.0);
                        }
                        Some(ScalarSlotKind::Int | ScalarSlotKind::Bool) => {
                            if in_loop && vi < num_views {
                                views[vi].data = views[vi].data.saturating_add(w);
                            }
                            def_int!(dst.0, true);
                        }
                        _ => disq!(dst.0),
                    }
                } else {
                    disq!(dst.0);
                }
            }
            Instruction::SetF { obj, value, .. } => {
                disq!(obj.0);
                if let ScalarSlotKind::RecordView { view_idx, .. } = kind_of(obj.0) {
                    let vi = usize::from(view_idx);
                    if in_loop && vi < num_views {
                        views[vi].data = views[vi].data.saturating_add(w);
                    }
                    match item.resolved_field_kind {
                        Some(ScalarSlotKind::Float) => use_float!(value.0),
                        Some(ScalarSlotKind::Int | ScalarSlotKind::Bool) => use_int!(value.0),
                        _ => disq!(value.0),
                    }
                } else if matches!(kind_of(obj.0), ScalarSlotKind::OwnedRecord { .. }) {
                    match item.resolved_field_kind {
                        Some(ScalarSlotKind::Float) => use_float!(value.0),
                        Some(ScalarSlotKind::Int | ScalarSlotKind::Bool) => use_int!(value.0),
                        _ => disq!(value.0),
                    }
                } else {
                    disq!(value.0);
                }
            }
            Instruction::JmpIf { cond, .. } | Instruction::JmpNot { cond, .. } => {
                use_int!(cond.0);
            }
            Instruction::JmpCmp { a, b, .. } => {
                use_int!(a.0);
                use_int!(b.0);
            }
            Instruction::Call { dst, args, .. } => {
                if item.native_callee.is_none() && item.const_bits.is_some() {
                    match next_kind_of(dst.0) {
                        ScalarSlotKind::Float => def_float!(dst.0),
                        ScalarSlotKind::Int | ScalarSlotKind::Bool => def_int!(dst.0, true),
                        _ => disq!(dst.0),
                    }
                } else if let Some(rc) = item.ref_call
                    && let Some(nc) = item.native_callee.as_deref()
                {
                    disq!(rc.owner_reg.0);
                    match nc.callee_return_kind {
                        ScalarSlotKind::Int | ScalarSlotKind::Bool => def_int!(dst.0, true),
                        ScalarSlotKind::Float => def_float!(dst.0),
                        _ => disq!(dst.0),
                    }
                } else if let Some(nc) = item.native_callee.as_deref() {
                    for k in 0..u16::from(args.count) {
                        let ar = args.start.0 + k;
                        match kind_of(ar) {
                            ScalarSlotKind::Int | ScalarSlotKind::Bool => use_int!(ar),
                            ScalarSlotKind::Float => use_float!(ar),
                            _ => disq!(ar),
                        }
                    }
                    match nc.callee_return_kind {
                        ScalarSlotKind::Int | ScalarSlotKind::Bool => def_int!(dst.0, true),
                        ScalarSlotKind::Float => def_float!(dst.0),
                        _ => disq!(dst.0),
                    }
                } else {
                    disqualify_all(&mut int_ok, &mut float_ok);
                }
            }
            Instruction::MemExtended { sub_op, operands } => {
                if let Some((list_r, val_r, count_r)) = decode_list_fill(*sub_op, operands) {
                    disq!(list_r.0);
                    use_int!(count_r.0);
                    match kind_of(val_r.0) {
                        ScalarSlotKind::Int | ScalarSlotKind::Bool => use_int!(val_r.0),
                        ScalarSlotKind::Float => use_float!(val_r.0),
                        _ => disq!(val_r.0),
                    }
                } else {
                    disqualify_all(&mut int_ok, &mut float_ok);
                }
            }
            Instruction::Ret { value } => match kind_of(value.0) {
                ScalarSlotKind::Int | ScalarSlotKind::Bool => use_int!(value.0),
                ScalarSlotKind::Float => use_float!(value.0),
                _ => disq!(value.0),
            },
            _ => {
                disqualify_all(&mut int_ok, &mut float_ok);
            }
        }
    }

    // 3. Rank GPR candidates (promoted monomorphic Ints + pinned view data/len).
    let mut plan = LoopRegPlan::default();
    if max_gprs > 0 {
        let mut gpr_cands: List<(u32, u8, u16, LoopGprAlloc)> = List::new();
        for r in 0..reg_count {
            if !int_ok[r] {
                continue;
            }
            let base = int_use[r].saturating_add(int_def[r].saturating_mul(2));
            if base < 8 {
                continue;
            }
            // Don't spend a precious callee-saved GPR on a short-lived temp whose
            // writes are all dead-store-elided or small constants folded by RegCache.
            if !live_at_header(r) && (!int_non_small_const_def[r] || !reg_needs_mem_in_loop[r]) {
                continue;
            }
            let score = if live_at_header(r) {
                base.saturating_add(16)
            } else {
                base / 2
            };
            if score >= 8 {
                gpr_cands.push((score, 0, r as u16, LoopGprAlloc::PromotedInt(r as u16)));
            }
        }
        for v in 0..num_views {
            if region.has_runtime_ops
                && matches!(
                    region.view_params[v].kind,
                    ViewKind::List { .. }
                        | ViewKind::DynamicArray { .. }
                        | ViewKind::RecordFieldArray { fixed_len: None, .. }
                )
            {
                // Resizable non-LocalOwned views can be reallocated or resized in
                // place by a runtime bridge op (e.g. `MemExtended::ListFill`), so
                // never hoist their data/len fields into loop-invariant GPRs.
                // `LocalOwned` views are explicitly reloaded by both emitters at
                // every `NewList` / `ListPush` / `DropTyped([Scalar; N])` site.
                continue;
            }
            if views[v].data >= 8 {
                let score = views[v].data.saturating_mul(2);
                gpr_cands.push((score, 1, v as u16, LoopGprAlloc::ViewData(v as u8)));
            }
            if views[v].len >= 8 {
                let score = views[v].len.saturating_mul(2);
                gpr_cands.push((score, 2, v as u16, LoopGprAlloc::ViewLen(v as u8)));
            }
        }
        gpr_cands.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));
        for &(_, _, _, alloc) in gpr_cands.iter().take(max_gprs) {
            plan.gprs.push(alloc);
        }
    }

    // 4. Rank Float candidates (monomorphic Floats promoted to D8..D15 / XMM10..XMM15).
    if max_floats > 0 {
        let mut fp_cands: List<(u32, u16)> = List::new();
        for r in 0..reg_count {
            if !float_ok[r] {
                continue;
            }
            let base = float_use[r].saturating_add(float_def[r].saturating_mul(2));
            if base < 8 {
                continue;
            }
            // Don't waste a callee-saved FP reg on a dead-store-elided basic-block temp.
            if !live_at_header(r) && !reg_needs_mem_in_loop[r] {
                continue;
            }
            let score = if live_at_header(r) {
                base.saturating_add(64)
            } else {
                base
            };
            fp_cands.push((score, r as u16));
        }
        fp_cands.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for &(_, r) in fp_cands.iter().take(max_floats) {
            plan.promoted_floats.push(r);
        }
    }

    plan
}

// ============================================================================
// Target-neutral O(N) cache-barrier store-elision analysis (Wave 16, T6607)
// ============================================================================

/// Returns `true` when `item` clears the basic-block register cache or jumps
/// unconditionally to Tier-0 without an inline guard snapshot (`Call`,
/// `ExpF64`/`LogF64`, `deopt_to_tier0`, and on x86_64 `CvtFI`/`CvtToI(Float)`).
///
/// Straight-line deopt guards (`GetE`, `SetE`, `GetF`, `SetF`, `Div`, `Mod`)
/// do NOT clear the register cache: backends capture dirty cached registers and
/// lazy constants into the guard's cold `DeoptStub`, flushing them only when
/// the guard actually fires (zero hot-path store cost, exact Tier-0 parity).
#[inline]
fn instr_is_cache_barrier(item: &VerifiedInstruction, cvt_fi_clears_cache: bool) -> bool {
    if item.deopt_to_tier0 || is_runtime_bridge_item(item) {
        return true;
    }
    match &item.instr {
        Instruction::CvtFI { .. } => cvt_fi_clears_cache,
        Instruction::CvtToI { src, .. } => {
            cvt_fi_clears_cache
                && item.in_slot_kinds.get(usize::from(src.0)).copied()
                    == Some(ScalarSlotKind::Float)
        }
        Instruction::Call { .. } => item.native_callee.is_some(),
        Instruction::MathExtended { sub_op, operands } => !matches!(
            decode_pure_unary_math_f64(*sub_op, operands),
            Some((MathSubOpcode::AbsF64 | MathSubOpcode::SqrtF64, _, _))
        ),
        _ => false,
    }
}

/// Returns `Some(dst)` when executing `item` unconditionally overwrites `dst`.
#[inline]
pub(crate) fn instr_unconditional_def(item: &VerifiedInstruction) -> Option<u16> {
    if item.deopt_to_tier0 || item.fused_method_noop {
        return None;
    }
    match &item.instr {
        Instruction::Mov { dst, src }
        | Instruction::CloneTyped { dst, src, .. }
        | Instruction::CvtToF { dst, src }
        | Instruction::CvtToI { dst, src } => (dst != src).then_some(dst.0),
        Instruction::LoadI { dst, .. }
        | Instruction::LoadSmallI { dst, .. }
        | Instruction::LoadF { dst, .. }
        | Instruction::LoadK { dst, .. }
        | Instruction::LoadUnit { dst }
        | Instruction::LoadTrue { dst }
        | Instruction::LoadFalse { dst }
        | Instruction::Not { dst, .. }
        | Instruction::CvtIF { dst, .. }
        | Instruction::CvtBI { dst, .. }
        | Instruction::CvtFI { dst, .. }
        | Instruction::BinaryI { dst, .. }
        | Instruction::UnaryI { dst, .. }
        | Instruction::Bitwise { dst, .. }
        | Instruction::CmpI { dst, .. }
        | Instruction::BinaryF { dst, .. }
        | Instruction::UnaryF { dst, .. }
        | Instruction::CmpF { dst, .. }
        | Instruction::Len { dst, .. }
        | Instruction::NewList { dst, .. }
        | Instruction::New { dst, .. }
        | Instruction::GetE { dst, .. }
        | Instruction::GetF { dst, .. }
        | Instruction::Concat { dst, .. }
        | Instruction::Call { dst, .. } => Some(dst.0),
        Instruction::Deref { dst, .. } if item.deref_local_src.is_some() => Some(dst.0),
        Instruction::CallM { dst, .. } if item.direct_method_idx.is_some() => Some(dst.0),
        Instruction::MathExtended { sub_op, operands } => {
            decode_pure_unary_math_f64(*sub_op, operands).map(|(_, dst, _)| dst.0)
        }
        Instruction::TextExtended { sub_op, operands } => {
            decode_runtime_text_op(*sub_op, operands).map(|op| op.dst().0)
        }
        Instruction::DropTyped { src, type_ref }
            if matches!(type_ref, TypeRef::Concrete(id) if *id == TypeId::TEXT)
                || runtime_list_text_drop_base(type_ref).is_some()
                || runtime_maybe_scalar_drop_base(type_ref).is_some()
                || runtime_scalar_array_type(type_ref).is_some()
                || runtime_owned_record_drop_type_id(type_ref).is_some() =>
        {
            Some(src.0)
        }
        _ => None,
    }
}

/// Per-instruction store-elision plan for a [`VerifiedScalarRegion`], computed
/// in a single O(N) backward bitset pass.
pub(crate) struct StoreElisionPlan {
    /// `needs_mem_store[idx] == false` proves that the register written at `idx`
    /// dies or is unconditionally overwritten before reaching any branch, branch
    /// target, `Call`, cache-clearing helper, or `deopt_to_tier0`, so the hot-path
    /// write-through store to `[regs + dst*8]` may be omitted. Straight-line
    /// guards (`GetE`, `SetE`, `GetF`, `SetF`, `Div`, `Mod`) flush dirty cache
    /// entries lazily inside their cold `DeoptStub`s, and cache evictions spill
    /// live dirty entries automatically.
    pub needs_mem_store: List<bool>,
    words_per_instr: usize,
    /// Per-instruction bitset of registers that must reside in `[regs + r*8]`
    /// upon entering instruction `idx` without passing through a `cache.clear()`.
    need_mem_at_entry: List<u64>,
}

impl StoreElisionPlan {
    /// O(1) check whether `reg` written immediately before entering `start_idx`
    /// (with no cache clear at `start_idx`, e.g. a single-predecessor diamond
    /// join) requires a memory store to `[regs + reg*8]`.
    #[inline]
    pub(crate) fn needs_mem_entering(&self, start_idx: usize, reg: u16) -> bool {
        let w = usize::from(reg) / 64;
        if w >= self.words_per_instr {
            return true;
        }
        let bit = 1u64 << (usize::from(reg) & 63);
        (self.need_mem_at_entry[start_idx * self.words_per_instr + w] & bit) != 0
    }
}

#[cfg(test)]
pub(crate) fn compute_store_elision_plan(
    region: &VerifiedScalarRegion,
    pred_counts: &[u32],
    liveness: &RegionLiveness,
) -> StoreElisionPlan {
    compute_store_elision_plan_inner(region, pred_counts, liveness, true, false)
}

/// Cold-deopt-aware store-elision plan for backends that flush dirty cached
/// registers and lazy constants lazily inside each guard's cold `DeoptStub`:
/// straight-line guards (`GetE`, `SetE`, `GetF`, `SetF`, `Div`, `Mod`) do NOT
/// force hot-path write-through stores, while cache-clearing barriers (`Call`,
/// `ExpF64`/`LogF64`, `deopt_to_tier0`, and x86_64 `CvtFI`) still do.
fn compute_cold_deopt_store_elision_plan(
    region: &VerifiedScalarRegion,
    pred_counts: &[u32],
    liveness: &RegionLiveness,
    cvt_fi_clears_cache: bool,
) -> StoreElisionPlan {
    compute_store_elision_plan_inner(region, pred_counts, liveness, false, cvt_fi_clears_cache)
}

fn compute_store_elision_plan_inner(
    region: &VerifiedScalarRegion,
    pred_counts: &[u32],
    liveness: &RegionLiveness,
    guards_are_barriers: bool,
    cvt_fi_clears_cache: bool,
) -> StoreElisionPlan {
    let n = region.instructions.len();
    let words = liveness.words_per_instr;
    let mut needs_mem_store = List::with_capacity(n);
    needs_mem_store.resize(n, true);
    let mut need_mem_at_entry = List::with_capacity(n * words);
    need_mem_at_entry.resize(n * words, 0u64);
    if n == 0 {
        return StoreElisionPlan {
            needs_mem_store,
            words_per_instr: words,
            need_mem_at_entry,
        };
    }

    // `after[w]` holds the bitset of registers that MUST already be in memory
    // right AFTER instruction `j` completes (i.e. entering `j + 1` via fallthrough).
    let mut after = [0u64; 8];
    debug_assert!(words <= after.len());
    let mut cur = [0u64; 8];

    for j in (0..n).rev() {
        let item = &region.instructions[j];
        let liv_base = j * words;

        // 1. Does instruction `j`'s own write need a hot-path memory store?
        if let Some(dst) = instr_unconditional_def(item) {
            let w = usize::from(dst) / 64;
            needs_mem_store[j] = if w < words {
                (after[w] & (1u64 << (usize::from(dst) & 63))) != 0
            } else {
                true
            };
        } else {
            needs_mem_store[j] = true;
        }

        // 2. Compute `cur` = registers that must be in memory upon ENTERING `j`
        //    (without a cache clear at `j`).
        let is_guard_barrier = guards_are_barriers
            && matches!(
                &item.instr,
                Instruction::GetE { .. }
                    | Instruction::SetE { .. }
                    | Instruction::GetF { .. }
                    | Instruction::SetF { .. }
                    | Instruction::BinaryI {
                        op: BinaryIntOp::Div | BinaryIntOp::Mod,
                        ..
                    }
            );
        if instr_is_cache_barrier(item, cvt_fi_clears_cache) || is_guard_barrier {
            for w in 0..words {
                cur[w] = liveness.live_in[liv_base + w];
            }
        } else {
            match &item.instr {
                Instruction::Ret { value } => {
                    for w in 0..words {
                        cur[w] = 0;
                    }
                    let kind = item
                        .in_slot_kinds
                        .get(usize::from(value.0))
                        .copied()
                        .unwrap_or(ScalarSlotKind::Unknown);
                    if !matches!(
                        kind,
                        ScalarSlotKind::Int | ScalarSlotKind::Bool | ScalarSlotKind::Float
                    ) {
                        let w = usize::from(value.0) / 64;
                        if w < words {
                            cur[w] |= 1u64 << (usize::from(value.0) & 63);
                        }
                    }
                }
                Instruction::RetV => {
                    for w in 0..words {
                        cur[w] = 0;
                    }
                }
                Instruction::Jmp { .. } => {
                    if let Some((t, _, _)) = item.branch_target
                        && t < n
                    {
                        let tbase = t * words;
                        for w in 0..words {
                            cur[w] = liveness.live_in[tbase + w];
                        }
                    } else {
                        for w in 0..words {
                            cur[w] = liveness.live_in[liv_base + w];
                        }
                    }
                }
                Instruction::JmpIf { .. }
                | Instruction::JmpNot { .. }
                | Instruction::JmpCmp { .. } => {
                    for w in 0..words {
                        let mut bits = 0u64;
                        if let Some((t, _, _)) = item.branch_target
                            && t < n
                        {
                            bits |= liveness.live_in[t * words + w];
                        }
                        if j + 1 < n {
                            bits |= liveness.live_in[(j + 1) * words + w];
                        }
                        cur[w] = bits;
                    }
                }
                _ => {
                    for w in 0..words {
                        cur[w] = after[w];
                    }
                    if let Some(d) = instr_unconditional_def(item) {
                        let w = usize::from(d) / 64;
                        if w < words {
                            cur[w] &= !(1u64 << (usize::from(d) & 63));
                        }
                    }
                    if let Instruction::Mov { src, .. } | Instruction::CloneTyped { src, .. } =
                        &item.instr
                    {
                        let kind = item
                            .in_slot_kinds
                            .get(usize::from(src.0))
                            .copied()
                            .unwrap_or(ScalarSlotKind::Unknown);
                        if !matches!(
                            kind,
                            ScalarSlotKind::Int | ScalarSlotKind::Bool | ScalarSlotKind::Float
                        ) {
                            let w = usize::from(src.0) / 64;
                            if w < words {
                                cur[w] |= 1u64 << (usize::from(src.0) & 63);
                            }
                        }
                    }
                }
            }
            // Any register not live on entry to `j` never needs a store before `j`.
            for w in 0..words {
                cur[w] &= liveness.live_in[liv_base + w];
            }
        }

        for w in 0..words {
            need_mem_at_entry[liv_base + w] = cur[w];
        }

        // 3. Propagate into `after` for instruction `j - 1`: if `j` is a branch
        //    target (`pred_counts[j] > 0`), `cache.clear()` runs on entry to `j`,
        //    so every register live-in at `j` must already be in memory.
        if pred_counts[j] > 0 {
            for w in 0..words {
                after[w] = liveness.live_in[liv_base + w];
            }
        } else {
            for w in 0..words {
                after[w] = cur[w];
            }
        }
    }

    StoreElisionPlan {
        needs_mem_store,
        words_per_instr: words,
        need_mem_at_entry,
    }
}

/// Look past zero-emission instructions (`Nop`, `DropTyped`) after `CmpI`/`CmpF`
/// at `idx` to see if a forward `JmpIf`/`JmpNot` consumes `dst` directly with no
/// intervening branch target. Returns `(branch_instr_idx, invert_condition)`:
/// `invert_condition == true` for `JmpNot`, `false` for `JmpIf`.
pub(crate) fn find_fused_branch_target(
    region: &VerifiedScalarRegion,
    pred_counts: &[u32],
    idx: usize,
    dst: u16,
) -> Option<(usize, bool)> {
    let mut j = idx + 1;
    while j < region.instructions.len() {
        if pred_counts[j] > 0 || region.instructions[j].deopt_to_tier0 {
            return None;
        }
        match &region.instructions[j].instr {
            Instruction::Nop => j += 1,
            Instruction::DropTyped { src, .. }
                if src.0 != dst && !is_runtime_bridge_item(&region.instructions[j]) =>
            {
                j += 1;
            }
            Instruction::JmpNot { cond, .. } if cond.0 == dst => {
                let (_, _, is_backedge) = region.instructions[j].branch_target?;
                return (!is_backedge).then_some((j, true));
            }
            Instruction::JmpIf { cond, .. } if cond.0 == dst => {
                let (_, _, is_backedge) = region.instructions[j].branch_target?;
                return (!is_backedge).then_some((j, false));
            }
            _ => return None,
        }
    }
    None
}

/// True when `dst` written by a fused `CmpI`/`CmpF` is dead on both outgoing
/// edges of the fused forward branch at `branch_idx`, allowing backends to omit
/// materializing the boolean register (`CSET`/`SETcc` + store).
#[inline]
pub(crate) fn is_fused_cmp_dst_dead(
    region: &VerifiedScalarRegion,
    liveness: &RegionLiveness,
    branch_idx: usize,
    dst: u16,
) -> bool {
    let n = region.instructions.len();
    let live_target = region.instructions[branch_idx]
        .branch_target
        .is_some_and(|(t, _, _)| t < n && liveness.is_live_in(t, dst));
    let live_fall = branch_idx + 1 < n && liveness.is_live_in(branch_idx + 1, dst);
    !live_target && !live_fall
}

// ============================================================================
// Target-neutral branchless diamond if-conversion matcher (shared by AArch64 & x86_64)
// ============================================================================

#[derive(Clone, Copy)]
pub(crate) enum ArmIntLeaf {
    Input(u16),
    Const(i64),
}

#[derive(Clone, Copy)]
pub(crate) enum ArmIntUnOp {
    Neg,
    Abs,
    Inc,
    Dec,
    BitNot,
    LogicNot,
    BoolToInt,
}

#[derive(Clone, Copy)]
pub(crate) enum ArmIntBinOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Ushr,
}

#[derive(Clone, Copy)]
pub(crate) enum ArmIntDepth1 {
    Unary(ArmIntUnOp, ArmIntLeaf),
    Binary(ArmIntBinOp, ArmIntLeaf, ArmIntLeaf),
}

#[derive(Clone, Copy)]
pub(crate) enum ArmIntExpr {
    Leaf(ArmIntLeaf),
    Depth1(ArmIntDepth1),
    BinaryLeft(ArmIntBinOp, ArmIntDepth1, ArmIntLeaf),
    BinaryRight(ArmIntBinOp, ArmIntLeaf, ArmIntDepth1),
    UnaryDepth1(ArmIntUnOp, ArmIntDepth1),
}

impl ArmIntExpr {
    fn as_leaf(self) -> Option<ArmIntLeaf> {
        match self {
            Self::Leaf(l) => Some(l),
            _ => None,
        }
    }

    fn as_depth1(self) -> Option<ArmIntDepth1> {
        match self {
            Self::Depth1(d1) => Some(d1),
            _ => None,
        }
    }

    fn check_inputs(self, pred: &impl Fn(u16) -> bool) -> bool {
        let chk_leaf = |l: ArmIntLeaf| match l {
            ArmIntLeaf::Input(r) => pred(r),
            ArmIntLeaf::Const(_) => true,
        };
        let chk_d1 = |d1: ArmIntDepth1| match d1 {
            ArmIntDepth1::Unary(_, l) => chk_leaf(l),
            ArmIntDepth1::Binary(_, a, b) => chk_leaf(a) && chk_leaf(b),
        };
        match self {
            Self::Leaf(l) => chk_leaf(l),
            Self::Depth1(d1) => chk_d1(d1),
            Self::BinaryLeft(_, d1, l) => chk_d1(d1) && chk_leaf(l),
            Self::BinaryRight(_, l, d1) => chk_leaf(l) && chk_d1(d1),
            Self::UnaryDepth1(_, d1) => chk_d1(d1),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum ArmFloatLeaf {
    Input(u16),
    Const(i64),
}

#[derive(Clone, Copy)]
pub(crate) enum ArmFloatUnOp {
    Neg,
    Abs,
}

#[derive(Clone, Copy)]
pub(crate) enum ArmFloatBinOp {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy)]
pub(crate) enum ArmFloatDepth1 {
    Unary(ArmFloatUnOp, ArmFloatLeaf),
    Binary(ArmFloatBinOp, ArmFloatLeaf, ArmFloatLeaf),
}

#[derive(Clone, Copy)]
pub(crate) enum ArmFloatExpr {
    Leaf(ArmFloatLeaf),
    Depth1(ArmFloatDepth1),
    BinaryLeft(ArmFloatBinOp, ArmFloatDepth1, ArmFloatLeaf),
    BinaryRight(ArmFloatBinOp, ArmFloatLeaf, ArmFloatDepth1),
    UnaryDepth1(ArmFloatUnOp, ArmFloatDepth1),
}

impl ArmFloatExpr {
    fn as_leaf(self) -> Option<ArmFloatLeaf> {
        match self {
            Self::Leaf(l) => Some(l),
            _ => None,
        }
    }

    fn as_depth1(self) -> Option<ArmFloatDepth1> {
        match self {
            Self::Depth1(d1) => Some(d1),
            _ => None,
        }
    }

    fn check_inputs(self, pred: &impl Fn(u16) -> bool) -> bool {
        let chk_leaf = |l: ArmFloatLeaf| match l {
            ArmFloatLeaf::Input(r) => pred(r),
            ArmFloatLeaf::Const(_) => true,
        };
        let chk_d1 = |d1: ArmFloatDepth1| match d1 {
            ArmFloatDepth1::Unary(_, l) => chk_leaf(l),
            ArmFloatDepth1::Binary(_, a, b) => chk_leaf(a) && chk_leaf(b),
        };
        match self {
            Self::Leaf(l) => chk_leaf(l),
            Self::Depth1(d1) => chk_d1(d1),
            Self::BinaryLeft(_, d1, l) => chk_d1(d1) && chk_leaf(l),
            Self::BinaryRight(_, l, d1) => chk_leaf(l) && chk_d1(d1),
            Self::UnaryDepth1(_, d1) => chk_d1(d1),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum DiamondCmp {
    Int { op: CompareOp, a: u16, b: u16 },
    Float { op: CompareOp, a: u16, b: u16 },
}

#[derive(Clone, Copy)]
pub(crate) enum DiamondValue {
    Int {
        then_expr: ArmIntExpr,
        else_expr: ArmIntExpr,
    },
    Float {
        then_expr: ArmFloatExpr,
        else_expr: ArmFloatExpr,
    },
}

pub(crate) struct DiamondPlan {
    pub join_idx: usize,
    pub cmp: DiamondCmp,
    /// `false` when `then_expr` (fallthrough arm) runs when `cmp.op` is TRUE
    /// (i.e. `Cmp` + `JmpNot`); `true` when `then_expr` runs when `cmp.op` is
    /// FALSE (i.e. `Cmp` + `JmpIf` or `JmpCmp`).
    pub invert_for_then: bool,
    pub cond_reg: Option<u16>,
    pub cond_reg_live_at_join: bool,
    pub out_reg: u16,
    pub value: DiamondValue,
    pub live_unit_outs: [u16; 4],
    pub live_unit_outs_len: usize,
    pub arm_defs: [u16; 16],
    pub arm_defs_len: usize,
}

#[derive(Clone, Copy)]
enum IntArmSlot {
    Expr(ArmIntExpr),
    Unit,
}

fn eval_int_arm(
    region: &VerifiedScalarRegion,
    range: std::ops::Range<usize>,
    out_reg: u16,
) -> Option<ArmIntExpr> {
    let mut env: [(u16, IntArmSlot); 8] = [(0, IntArmSlot::Unit); 8];
    let mut len = 0usize;
    let lookup = |env: &[(u16, IntArmSlot); 8], len: usize, r: u16| -> Option<ArmIntExpr> {
        for &(k, v) in &env[..len] {
            if k == r {
                return match v {
                    IntArmSlot::Expr(e) => Some(e),
                    IntArmSlot::Unit => None,
                };
            }
        }
        Some(ArmIntExpr::Leaf(ArmIntLeaf::Input(r)))
    };
    let set = |env: &mut [(u16, IntArmSlot); 8], len: &mut usize, r: u16, v: IntArmSlot| -> bool {
        for slot in &mut env[..*len] {
            if slot.0 == r {
                slot.1 = v;
                return true;
            }
        }
        if *len >= 8 {
            return false;
        }
        env[*len] = (r, v);
        *len += 1;
        true
    };

    for idx in range {
        let item = &region.instructions[idx];
        if item.deopt_to_tier0 || item.branch_target.is_some() {
            return None;
        }
        match &item.instr {
            Instruction::Nop | Instruction::DropTyped { .. } => {}
            Instruction::LoadUnit { dst } => {
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Unit) {
                    return None;
                }
            }
            Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                let v = lookup(&env, len, src.0)?;
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(v)) {
                    return None;
                }
            }
            Instruction::LoadI { dst, value } => {
                let e = ArmIntExpr::Leaf(ArmIntLeaf::Const(*value));
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::LoadSmallI { dst, value } => {
                let e = ArmIntExpr::Leaf(ArmIntLeaf::Const(i64::from(*value)));
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::LoadK { dst, .. } => {
                let is_float = region
                    .instructions
                    .get(idx + 1)
                    .and_then(|next| next.in_slot_kinds.get(usize::from(dst.0)))
                    .is_some_and(|k| *k == ScalarSlotKind::Float);
                if is_float {
                    return None;
                }
                let bits = item.const_bits?;
                let e = ArmIntExpr::Leaf(ArmIntLeaf::Const(bits));
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::LoadTrue { dst } => {
                let e = ArmIntExpr::Leaf(ArmIntLeaf::Const(1));
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::LoadFalse { dst } => {
                let e = ArmIntExpr::Leaf(ArmIntLeaf::Const(0));
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::Not { dst, src } => {
                let s = lookup(&env, len, src.0)?;
                let e = match s {
                    ArmIntExpr::Leaf(ArmIntLeaf::Const(c)) => {
                        ArmIntExpr::Leaf(ArmIntLeaf::Const(i64::from(c == 0)))
                    }
                    ArmIntExpr::Leaf(l) => {
                        ArmIntExpr::Depth1(ArmIntDepth1::Unary(ArmIntUnOp::LogicNot, l))
                    }
                    ArmIntExpr::Depth1(d1) => ArmIntExpr::UnaryDepth1(ArmIntUnOp::LogicNot, d1),
                    _ => return None,
                };
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::CvtBI { dst, src } => {
                let s = lookup(&env, len, src.0)?;
                let e = match s {
                    ArmIntExpr::Leaf(ArmIntLeaf::Const(c)) => {
                        ArmIntExpr::Leaf(ArmIntLeaf::Const(i64::from(c != 0)))
                    }
                    ArmIntExpr::Leaf(l) => {
                        ArmIntExpr::Depth1(ArmIntDepth1::Unary(ArmIntUnOp::BoolToInt, l))
                    }
                    ArmIntExpr::Depth1(d1) => ArmIntExpr::UnaryDepth1(ArmIntUnOp::BoolToInt, d1),
                    _ => return None,
                };
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::UnaryI { op, dst, src } => {
                let s = lookup(&env, len, src.0)?;
                let uop = match op {
                    UnaryIntOp::Neg => ArmIntUnOp::Neg,
                    UnaryIntOp::Abs => ArmIntUnOp::Abs,
                    UnaryIntOp::Inc => ArmIntUnOp::Inc,
                    UnaryIntOp::Dec => ArmIntUnOp::Dec,
                };
                let e = match s {
                    ArmIntExpr::Leaf(ArmIntLeaf::Const(c)) => {
                        let folded = match op {
                            UnaryIntOp::Neg => c.wrapping_neg(),
                            UnaryIntOp::Abs => c.wrapping_abs(),
                            UnaryIntOp::Inc => c.wrapping_add(1),
                            UnaryIntOp::Dec => c.wrapping_sub(1),
                        };
                        ArmIntExpr::Leaf(ArmIntLeaf::Const(folded))
                    }
                    ArmIntExpr::Leaf(l) => ArmIntExpr::Depth1(ArmIntDepth1::Unary(uop, l)),
                    ArmIntExpr::Depth1(d1) => ArmIntExpr::UnaryDepth1(uop, d1),
                    _ => return None,
                };
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::BinaryI { op, dst, a, b } => {
                let bop = match op {
                    BinaryIntOp::Add => ArmIntBinOp::Add,
                    BinaryIntOp::Sub => ArmIntBinOp::Sub,
                    BinaryIntOp::Mul => ArmIntBinOp::Mul,
                    _ => return None,
                };
                let ea = lookup(&env, len, a.0)?;
                let eb = lookup(&env, len, b.0)?;
                let e = match (ea, eb) {
                    (
                        ArmIntExpr::Leaf(ArmIntLeaf::Const(ca)),
                        ArmIntExpr::Leaf(ArmIntLeaf::Const(cb)),
                    ) => {
                        let folded = match op {
                            BinaryIntOp::Add => ca.wrapping_add(cb),
                            BinaryIntOp::Sub => ca.wrapping_sub(cb),
                            BinaryIntOp::Mul => ca.wrapping_mul(cb),
                            _ => unreachable!(),
                        };
                        ArmIntExpr::Leaf(ArmIntLeaf::Const(folded))
                    }
                    _ => {
                        if let (Some(la), Some(lb)) = (ea.as_leaf(), eb.as_leaf()) {
                            ArmIntExpr::Depth1(ArmIntDepth1::Binary(bop, la, lb))
                        } else if let (Some(d1), Some(lb)) = (ea.as_depth1(), eb.as_leaf()) {
                            ArmIntExpr::BinaryLeft(bop, d1, lb)
                        } else if let (Some(la), Some(d1)) = (ea.as_leaf(), eb.as_depth1()) {
                            ArmIntExpr::BinaryRight(bop, la, d1)
                        } else {
                            return None;
                        }
                    }
                };
                if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::Bitwise { op, dst, a, b } => {
                if *op == BitwiseOp::Not {
                    let s = lookup(&env, len, a.0)?;
                    let e = match s {
                        ArmIntExpr::Leaf(ArmIntLeaf::Const(c)) => {
                            ArmIntExpr::Leaf(ArmIntLeaf::Const(!c))
                        }
                        ArmIntExpr::Leaf(l) => {
                            ArmIntExpr::Depth1(ArmIntDepth1::Unary(ArmIntUnOp::BitNot, l))
                        }
                        ArmIntExpr::Depth1(d1) => ArmIntExpr::UnaryDepth1(ArmIntUnOp::BitNot, d1),
                        _ => return None,
                    };
                    if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                        return None;
                    }
                } else {
                    let bop = match op {
                        BitwiseOp::And => ArmIntBinOp::And,
                        BitwiseOp::Or => ArmIntBinOp::Or,
                        BitwiseOp::Xor => ArmIntBinOp::Xor,
                        BitwiseOp::Shl => ArmIntBinOp::Shl,
                        BitwiseOp::Shr => ArmIntBinOp::Shr,
                        BitwiseOp::Ushr => ArmIntBinOp::Ushr,
                        BitwiseOp::Not => unreachable!(),
                    };
                    let ea = lookup(&env, len, a.0)?;
                    let eb = lookup(&env, len, b.0)?;
                    let e = if let (Some(la), Some(lb)) = (ea.as_leaf(), eb.as_leaf()) {
                        ArmIntExpr::Depth1(ArmIntDepth1::Binary(bop, la, lb))
                    } else if let (Some(d1), Some(lb)) = (ea.as_depth1(), eb.as_leaf()) {
                        ArmIntExpr::BinaryLeft(bop, d1, lb)
                    } else if let (Some(la), Some(d1)) = (ea.as_leaf(), eb.as_depth1()) {
                        ArmIntExpr::BinaryRight(bop, la, d1)
                    } else {
                        return None;
                    };
                    if !set(&mut env, &mut len, dst.0, IntArmSlot::Expr(e)) {
                        return None;
                    }
                }
            }
            _ => return None,
        }
    }
    lookup(&env, len, out_reg)
}

#[derive(Clone, Copy)]
enum FloatArmSlot {
    Expr(ArmFloatExpr),
    Unit,
}

fn eval_float_arm(
    region: &VerifiedScalarRegion,
    range: std::ops::Range<usize>,
    out_reg: u16,
) -> Option<ArmFloatExpr> {
    let mut env: [(u16, FloatArmSlot); 8] = [(0, FloatArmSlot::Unit); 8];
    let mut len = 0usize;
    let lookup = |env: &[(u16, FloatArmSlot); 8], len: usize, r: u16| -> Option<ArmFloatExpr> {
        for &(k, v) in &env[..len] {
            if k == r {
                return match v {
                    FloatArmSlot::Expr(e) => Some(e),
                    FloatArmSlot::Unit => None,
                };
            }
        }
        Some(ArmFloatExpr::Leaf(ArmFloatLeaf::Input(r)))
    };
    let set = |env: &mut [(u16, FloatArmSlot); 8], len: &mut usize, r: u16, v: FloatArmSlot| -> bool {
        for slot in &mut env[..*len] {
            if slot.0 == r {
                slot.1 = v;
                return true;
            }
        }
        if *len >= 8 {
            return false;
        }
        env[*len] = (r, v);
        *len += 1;
        true
    };

    for idx in range {
        let item = &region.instructions[idx];
        if item.deopt_to_tier0 || item.branch_target.is_some() {
            return None;
        }
        match &item.instr {
            Instruction::Nop | Instruction::DropTyped { .. } => {}
            Instruction::LoadUnit { dst } => {
                if !set(&mut env, &mut len, dst.0, FloatArmSlot::Unit) {
                    return None;
                }
            }
            Instruction::Mov { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                let v = lookup(&env, len, src.0)?;
                if !set(&mut env, &mut len, dst.0, FloatArmSlot::Expr(v)) {
                    return None;
                }
            }
            Instruction::LoadF { dst, value } => {
                let e = ArmFloatExpr::Leaf(ArmFloatLeaf::Const(value.to_bits() as i64));
                if !set(&mut env, &mut len, dst.0, FloatArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::LoadK { dst, .. } => {
                let is_float = region
                    .instructions
                    .get(idx + 1)
                    .and_then(|next| next.in_slot_kinds.get(usize::from(dst.0)))
                    .is_some_and(|k| *k == ScalarSlotKind::Float);
                if !is_float {
                    return None;
                }
                let bits = item.const_bits?;
                let e = ArmFloatExpr::Leaf(ArmFloatLeaf::Const(bits));
                if !set(&mut env, &mut len, dst.0, FloatArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::UnaryF { op, dst, src } => {
                let uop = match op {
                    UnaryFloatOp::Neg => ArmFloatUnOp::Neg,
                    UnaryFloatOp::Abs => ArmFloatUnOp::Abs,
                    _ => return None,
                };
                let s = lookup(&env, len, src.0)?;
                let e = match s {
                    ArmFloatExpr::Leaf(l) => ArmFloatExpr::Depth1(ArmFloatDepth1::Unary(uop, l)),
                    ArmFloatExpr::Depth1(d1) => ArmFloatExpr::UnaryDepth1(uop, d1),
                    _ => return None,
                };
                if !set(&mut env, &mut len, dst.0, FloatArmSlot::Expr(e)) {
                    return None;
                }
            }
            Instruction::BinaryF { op, dst, a, b } => {
                let bop = match op {
                    BinaryFloatOp::Add => ArmFloatBinOp::Add,
                    BinaryFloatOp::Sub => ArmFloatBinOp::Sub,
                    BinaryFloatOp::Mul => ArmFloatBinOp::Mul,
                    _ => return None,
                };
                let ea = lookup(&env, len, a.0)?;
                let eb = lookup(&env, len, b.0)?;
                let e = if let (Some(la), Some(lb)) = (ea.as_leaf(), eb.as_leaf()) {
                    ArmFloatExpr::Depth1(ArmFloatDepth1::Binary(bop, la, lb))
                } else if let (Some(d1), Some(lb)) = (ea.as_depth1(), eb.as_leaf()) {
                    ArmFloatExpr::BinaryLeft(bop, d1, lb)
                } else if let (Some(la), Some(d1)) = (ea.as_leaf(), eb.as_depth1()) {
                    ArmFloatExpr::BinaryRight(bop, la, d1)
                } else {
                    return None;
                };
                if !set(&mut env, &mut len, dst.0, FloatArmSlot::Expr(e)) {
                    return None;
                }
            }
            _ => return None,
        }
    }
    lookup(&env, len, out_reg)
}

/// Match a pure, single-live-output `if-else` or one-armed `if` diamond starting
/// at `idx` (`CmpI`/`CmpF` + fused forward branch, or forward `JmpCmp`) suitable
/// for branchless `CSEL`/`FCSEL` (AArch64) or `CMOVcc` (x86_64) if-conversion.
pub(crate) fn try_match_diamond(
    region: &VerifiedScalarRegion,
    pred_counts: &[u32],
    liveness: &RegionLiveness,
    idx: usize,
    allow_float: bool,
) -> Option<DiamondPlan> {
    let item = &region.instructions[idx];
    if item.deopt_to_tier0 {
        return None;
    }

    // `branch_inverted == true` means branch is taken when cmp is FALSE (`JmpNot`),
    // so the fallthrough `then` arm runs when cmp is TRUE (`invert_for_then = false`).
    let (cmp, cond_reg, branch_idx, invert_for_then) = match &item.instr {
        Instruction::CmpI { op, dst, a, b } => {
            let (bi, branch_inv) = find_fused_branch_target(region, pred_counts, idx, dst.0)?;
            (
                DiamondCmp::Int {
                    op: *op,
                    a: a.0,
                    b: b.0,
                },
                Some(dst.0),
                bi,
                !branch_inv,
            )
        }
        Instruction::CmpF { op, dst, a, b } => {
            if !allow_float {
                return None;
            }
            let (bi, branch_inv) = find_fused_branch_target(region, pred_counts, idx, dst.0)?;
            (
                DiamondCmp::Float {
                    op: *op,
                    a: a.0,
                    b: b.0,
                },
                Some(dst.0),
                bi,
                !branch_inv,
            )
        }
        Instruction::JmpCmp { op, a, b, .. } => {
            let (_, _, is_backedge) = item.branch_target?;
            if is_backedge {
                return None;
            }
            (
                DiamondCmp::Int {
                    op: *op,
                    a: a.0,
                    b: b.0,
                },
                None,
                idx,
                true,
            )
        }
        _ => return None,
    };

    let (target, _, is_backedge) = region.instructions[branch_idx].branch_target?;
    if is_backedge || target <= branch_idx + 1 || target >= region.instructions.len() {
        return None;
    }

    let (then_range, else_range, join_idx) = match &region.instructions[target - 1].instr {
        Instruction::Jmp { .. }
            if !region.instructions[target - 1].deopt_to_tier0
                && pred_counts[target - 1] == 0
                && pred_counts[target] == 1 =>
        {
            let (join, _, jmp_backedge) = region.instructions[target - 1].branch_target?;
            if jmp_backedge || join <= target || join >= region.instructions.len() {
                return None;
            }
            ((branch_idx + 1)..(target - 1), target..join, join)
        }
        _ => ((branch_idx + 1)..target, target..target, target),
    };

    if then_range.len() > 8 || else_range.len() > 8 {
        return None;
    }

    for k in then_range.clone() {
        if pred_counts[k] > 0 || region.instructions[k].deopt_to_tier0 {
            return None;
        }
    }
    for k in else_range.clone() {
        if k != target && pred_counts[k] > 0 {
            return None;
        }
        if region.instructions[k].deopt_to_tier0 {
            return None;
        }
    }

    let mut arm_defs = [0u16; 16];
    let mut arm_defs_len = 0usize;
    let mut live_unit_outs = [0u16; 4];
    let mut live_unit_outs_len = 0usize;
    let mut live_out: Option<u16> = None;
    let join_kinds = &region.instructions[join_idx].in_slot_kinds;
    for k in then_range.clone().chain(else_range.clone()) {
        // Branchless selection cannot speculate ownership or suppress a
        // throwing call, even when the resulting slot is dead at the join.
        if is_runtime_bridge_item(&region.instructions[k]) {
            return None;
        }
        let mut too_many = false;
        instr_uses_defs(
            &region.instructions[k],
            region.direct_methods.as_slice(),
            region.register_count,
            |_| {},
            |d| {
                if !arm_defs[..arm_defs_len].contains(&d) {
                    if arm_defs_len < arm_defs.len() {
                        arm_defs[arm_defs_len] = d;
                        arm_defs_len += 1;
                    } else {
                        too_many = true;
                    }
                }
                if liveness.is_live_in(join_idx, d) {
                    if join_kinds.get(usize::from(d)).copied() == Some(ScalarSlotKind::Unit) {
                        if !live_unit_outs[..live_unit_outs_len].contains(&d) {
                            if live_unit_outs_len < live_unit_outs.len() {
                                live_unit_outs[live_unit_outs_len] = d;
                                live_unit_outs_len += 1;
                            } else {
                                too_many = true;
                            }
                        }
                    } else {
                        match live_out {
                            None => live_out = Some(d),
                            Some(prev) if prev == d => {}
                            Some(_) => too_many = true,
                        }
                    }
                }
            },
        );
        if too_many {
            return None;
        }
    }

    let out_reg = live_out?;
    let join_kind = region.instructions[join_idx]
        .in_slot_kinds
        .get(usize::from(out_reg))
        .copied()
        .unwrap_or(ScalarSlotKind::Unknown);

    // Both arms are evaluated before the fused comparison. An input
    // defined by that comparison cannot be read from the incoming frame,
    // even when the old condition register has the expected scalar kind.
    let arm_input = |r: u16| {
        if Some(r) == cond_reg {
            return None;
        }
        region.instructions[idx].in_slot_kinds.get(usize::from(r)).copied()
    };
    let value = match join_kind {
        ScalarSlotKind::Int | ScalarSlotKind::Bool => {
            let then_expr = eval_int_arm(region, then_range, out_reg)?;
            let else_expr = eval_int_arm(region, else_range, out_reg)?;
            let valid_in = |r: u16| {
                matches!(
                    arm_input(r),
                    Some(ScalarSlotKind::Int | ScalarSlotKind::Bool)
                )
            };
            if !then_expr.check_inputs(&valid_in) || !else_expr.check_inputs(&valid_in) {
                return None;
            }
            DiamondValue::Int {
                then_expr,
                else_expr,
            }
        }
        ScalarSlotKind::Float if allow_float => {
            let then_expr = eval_float_arm(region, then_range, out_reg)?;
            let else_expr = eval_float_arm(region, else_range, out_reg)?;
            let valid_in = |r: u16| {
                matches!(
                    arm_input(r),
                    Some(ScalarSlotKind::Float)
                )
            };
            if !then_expr.check_inputs(&valid_in) || !else_expr.check_inputs(&valid_in) {
                return None;
            }
            DiamondValue::Float {
                then_expr,
                else_expr,
            }
        }
        _ => return None,
    };

    let cond_reg_live_at_join =
        cond_reg.is_some_and(|cr| cr != out_reg && liveness.is_live_in(join_idx, cr));

    Some(DiamondPlan {
        join_idx,
        cmp,
        invert_for_then,
        cond_reg,
        cond_reg_live_at_join,
        out_reg,
        value,
        live_unit_outs,
        live_unit_outs_len,
        arm_defs,
        arm_defs_len,
    })
}
