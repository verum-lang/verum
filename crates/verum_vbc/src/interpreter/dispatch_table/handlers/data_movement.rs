//! Data movement and type conversion handlers for VBC interpreter dispatch.

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::super::load_constant;
use super::bytecode_io::*;
use crate::instruction::Reg;
use crate::module::ConstId;
use crate::value::Value;

// ============================================================================
// Handler Implementations - Data Movement
// ============================================================================

pub(in super::super) fn handle_mov(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, src) = read_reg2(state)?;
    move_register(state, dst, src);
    Ok(DispatchResult::Continue)
}

#[inline]
pub(super) fn move_register(state: &mut InterpreterState, dst: Reg, src: Reg) {
    let value = state.get_reg(src);
    // SELF-REF WRITE context (#48 forensics, opt-in): name the fn+pc
    // that Movs a register-ref into its own referent slot (pairs with
    // the registers.set trap that prints the native backtrace).
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TrapSelfref) && value.is_int() {
        let encoded = value.as_i64();
        if encoded < -1 {
            let raw = -(encoded + 1);
            let abs = ((raw & 0xFFFF_FFFF) as u32) & !0x8000_0000;
            if abs == state.reg_base() + dst.0 as u32 && (raw >> 32) != 0 {
                eprintln!(
                    "[selfref-mov] fn={} pc={} dst=r{} src=r{}",
                    state
                        .call_stack
                        .current_function_name(&state.module)
                        .unwrap_or_default(),
                    state.pc(),
                    dst.0,
                    src.0,
                );
            }
        }
    }
    state.set_reg(dst, value);
    super::super::super::autodiff_record::propagate_move(state, src, dst);
}

/// A literal is independent of the value that previously occupied its slot.
#[inline]
pub(super) fn set_constant(state: &mut InterpreterState, dst: Reg, value: Value) {
    state.set_reg(dst, value);
    super::super::super::autodiff_record::clear_register(state, dst);
}

pub(in super::super) fn handle_loadk(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let const_id = read_varint(state)? as u32;
    let value = load_constant(state, ConstId(const_id))?;
    set_constant(state, dst, value);
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_loadi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let value = Value::try_from_i64(read_signed_varint(state)?)?;
    set_constant(state, dst, value);
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_loadf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let value = read_f64(state)?;
    set_constant(state, dst, super::super::exact_f64(value.to_bits(), "LoadF")?);
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_load_true(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    set_constant(state, dst, Value::from_bool(true));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_load_false(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    set_constant(state, dst, Value::from_bool(false));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_load_unit(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    set_constant(state, dst, Value::unit());
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_loadt(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    // #44-B: LoadT's wire payload is a FULL TypeRef
    // (bytecode.rs::encode_type_ref) — the pre-fix bare-varint read
    // consumed only the tag byte and silently desynced the stream.
    // Concrete/Instantiated load their head TypeId; Generic resolves
    // through the frame's CallG-delivered witness table, which is what
    // gives `T.default()` a real receiver at Tier-0. Missing witnesses
    // are invalid bytecode, not a value or an erased-type fallback.
    let tr = super::bytecode_io::read_type_ref(state)?;
    let tr = state.resolve_generic_witness(&tr)?;
    // CONST-GENERIC-VALUE-CARRY-1 (task #19): a const-generic witness is a
    // VALUE, not a type.  `LoadT { Generic(idx) }` in a const-param body
    // (`fn capacity(&self) -> Int { SIZE }`) resolves through the SAME
    // frame witness table type params use; a `ConstValue(v)` entry
    // materializes the instantiation's integer (`StackAllocator<256>` →
    // 256).  A direct `ConstValue` payload (post-specialization) loads
    // the literal. Missing generic identity is rejected below.
    if let crate::types::TypeRef::ConstValue(value) = tr {
        set_constant(state, dst, Value::from_i64(value));
        return Ok(DispatchResult::Continue);
    }
    if let crate::types::TypeRef::ConstSequence(sequence) = tr {
        let value = load_const_sequence(state, &sequence)?;
        set_constant(state, dst, value);
        return Ok(DispatchResult::Continue);
    }
    fn dispatch_head(
        ty: &crate::types::TypeRef,
        depth: usize,
    ) -> Result<Option<crate::types::TypeId>, String> {
        use crate::types::TypeRef;
        if depth >= 64 { return Err("cyclic or excessively deep associated type witness".into()); }
        match ty {
            TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. } => Ok(Some(*id)),
            TypeRef::Reference { inner, .. } | TypeRef::Slice(inner) => dispatch_head(inner, depth + 1),
            TypeRef::Array { element, .. } => dispatch_head(element, depth + 1),
            TypeRef::AssociatedProjection { .. } => Err(
                "associated type requires an unambiguous declaration-owned binding and family telescope".into()),
            TypeRef::Function { .. } | TypeRef::Rank2Function { .. } | TypeRef::Tuple(_) => Ok(Some(crate::types::TypeId::UNIT)),
            TypeRef::Dynamic(_) => Err("dynamic subject requires an actual runtime type descriptor".into()),
            TypeRef::Generic(id) => Err(format!("unresolved generic witness slot {}", id.0)),
            TypeRef::RecordFieldProjection { .. } => Err("unresolved dependent field witness".into()),
            TypeRef::ConstValue(_) | TypeRef::ConstSequence(_) => Err("a value witness cannot be used as a type head".into()),
        }
    }
    let resolved = dispatch_head(&tr, 0).map_err(|message|
        InterpreterError::InvalidBytecode { pc: state.pc() as usize, message })?;
    match resolved {
        Some(id) => set_constant(state, dst, Value::from_type(id)),
        None => return Err(InterpreterError::InvalidBytecode {
            pc: state.pc() as usize, message: "type load has no resolved witness".into(),
        }),
    }
    Ok(DispatchResult::Continue)
}

fn load_const_sequence(state: &mut InterpreterState, value: &crate::const_sequence::ConstSequence) -> InterpreterResult<Value> {
    use crate::const_sequence::ConstSequence;
    let elements: verum_common::List<Value> = match value {
        ConstSequence::Integers(values) => values.iter().copied().map(Value::from_i64).collect(),
        ConstSequence::Arrays(arrays) => arrays.iter().map(|array| load_const_sequence(state, array))
            .collect::<InterpreterResult<_>>()?,
    };
    super::super::alloc_list_from_values(state, elements.as_slice())
}

pub(in super::super) fn handle_load_smalli(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let value = read_i8(state)? as i64;
    set_constant(state, dst, Value::from_i64(value));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_load_nil(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    set_constant(state, dst, Value::nil());
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_nop(
    _state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Native 1-Byte DispatchStatus Hot Handlers (T6604)
// ============================================================================

use super::super::return_channel::DispatchStatus;

pub(in super::super) fn handle_mov_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, src)) = read_reg2_fast(state) {
        move_register(state, dst, src);
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_mov(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_loadi_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, val)) = read_reg_svarint1_fast(state) {
        set_constant(state, dst, Value::from_i64(val));
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_loadi(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_load_true_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some(dst) = read_reg1_fast(state) {
        set_constant(state, dst, Value::from_bool(true));
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_load_true(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_load_false_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some(dst) = read_reg1_fast(state) {
        set_constant(state, dst, Value::from_bool(false));
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_load_false(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_load_unit_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some(dst) = read_reg1_fast(state) {
        set_constant(state, dst, Value::unit());
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_load_unit(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_load_smalli_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, imm)) = read_reg_i8_fast(state) {
        set_constant(state, dst, Value::from_i64(imm as i64));
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_load_smalli(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_nop_narrow(_state: &mut InterpreterState) -> DispatchStatus {
    DispatchStatus::Continue
}

// ============================================================================
// Handler Implementations - Type Conversions
// ============================================================================

pub(in super::super) fn handle_cvt_if(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let int_val = state.get_reg(src).as_i64();
    state.set_reg(dst, Value::from_f64(int_val as f64));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_cvt_fi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    use crate::instruction::FloatToIntMode;
    let mode_byte = read_u8(state)?;
    let mode = FloatToIntMode::from_byte(mode_byte)
        .ok_or_else(|| InterpreterError::InvalidBytecode {
            pc: state.pc() as usize,
            message: format!("invalid float-to-int conversion mode {mode_byte}"),
        })?;
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let float_val = state.get_reg(src).try_as_f64()
        .ok_or(InterpreterError::TypeMismatch {
            expected: "Float",
            got: "non-float value",
            operation: "CvtFI",
        })?;

    let int_val = match mode {
        FloatToIntMode::Trunc => float_val.trunc() as i64,
        FloatToIntMode::Floor => float_val.floor() as i64,
        FloatToIntMode::Ceil => float_val.ceil() as i64,
        FloatToIntMode::Round => float_val.round() as i64,
    };
    state.set_reg(dst, Value::from_i64(int_val));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_cvt_ic(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let int_val = state.get_reg(src).as_i64();

    if !(0..=0x10FFFF).contains(&int_val) || (0xD800..=0xDFFF).contains(&int_val) {
        return Err(InterpreterError::InvalidCharConversion {
            value: int_val,
            reason: "out of Unicode range or surrogate".to_string(),
        });
    }
    // SAFETY: range check above guarantees valid Unicode scalar value
    let ch = char::from_u32(int_val as u32).ok_or(InterpreterError::InvalidCharConversion {
        value: int_val,
        reason: "char::from_u32 returned None despite range check".to_string(),
    })?;
    state.set_reg(dst, Value::from_char(ch));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_cvt_ci(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let char_val = state.get_reg(src).as_char();
    state.set_reg(dst, Value::from_i64(char_val as i64));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_cvt_bi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let bool_val = state.get_reg(src).as_bool();
    state.set_reg(dst, Value::from_i64(if bool_val { 1 } else { 0 }));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_cvt_toi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let val = state.get_reg(src);

    // Note: chars are stored as integers, so is_int() covers them too
    let int_val = if val.is_int() {
        val.as_i64()
    } else if val.is_float() {
        val.as_f64().trunc() as i64
    } else if val.is_bool() {
        if val.as_bool() { 1 } else { 0 }
    } else if let Some(address) = state.heap.projection_address(val)? {
        address as i64
    } else if val.is_thin_ref() {
        state.heap.thin_ref(val)?.ptr as usize as i64
    } else if val.is_func_ref() {
        i64::from(val.as_func_id().0)
    } else if val.is_ptr() {
        // Pointer to Int: extract the memory address as an integer.
        // This supports `ptr as Int` for pointer arithmetic and ordering.
        val.as_ptr::<u8>() as usize as i64
    } else {
        0
    };
    state.set_reg(dst, Value::from_i64(int_val));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_cvt_tof(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let val = state.get_reg(src);

    let float_val = if let Some(number) = val.try_as_f64() {
        number
    } else if val.is_int() {
        val.as_i64() as f64
    } else if val.is_bool() {
        // Bool -> Float: true -> 1.0, false -> 0.0. Matches typed Bool->Float
        // (= 1.0) and the AOT `sitofp` of the zero-extended bool. T0104 Leg-D.
        if val.as_bool() {
            1.0
        } else {
            0.0
        }
    } else {
        0.0
    };
    state.set_reg(dst, Value::from_f64(float_val));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_load_nil_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if !state.grad_recording
        && let Some(dst) = read_reg1_fast(state)
    {
        state.set_reg(dst, Value::nil());
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_load_nil(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_cvt_bi_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, src)) = read_reg2_fast(state) {
        let b = state.get_reg(src).as_bool();
        state.set_reg(dst, Value::from_i64(if b { 1 } else { 0 }));
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_cvt_bi(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_loadf_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if !state.grad_recording
        && let Some((dst, bits)) = read_reg_f64_bits_fast(state)
    {
        let f = f64::from_bits(bits);
        if !f.is_nan() {
            state.set_reg(dst, Value::from_f64(f));
            return DispatchStatus::Continue;
        }
        let prev = state.pc().wrapping_sub(9);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_loadf(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_cvt_if_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, src)) = read_reg2_fast(state) {
        let raw = state.get_reg(src);
        if raw.is_inline_int() {
            let n = super::arith_helpers::inline_int_i64(raw);
            state.set_reg(dst, Value::from_f64(n as f64));
            return DispatchStatus::Continue;
        }
        let prev = state.pc().wrapping_sub(2);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_cvt_if(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_cvt_fi_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((mode_byte, dst, src)) = read_u8_reg2_fast(state) {
        let raw = state.get_reg(src);
        if raw.is_float() && !raw.is_nan_float() && mode_byte <= 3 {
            let f = f64::from_bits(raw.to_bits());
            let int_val = match mode_byte {
                0 => f.trunc() as i64,
                1 => f.floor() as i64,
                2 => f.ceil() as i64,
                _ => f.round() as i64,
            };
            state.set_reg(dst, Value::from_i64(int_val));
            return DispatchStatus::Continue;
        }
        let prev = state.pc().wrapping_sub(3);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_cvt_fi(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_cvt_ic_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, src)) = read_reg2_fast(state) {
        let raw = state.get_reg(src);
        if raw.is_inline_int() {
            let n = super::arith_helpers::inline_int_i64(raw);
            if (0..=0x10FFFF).contains(&n)
                && !(0xD800..=0xDFFF).contains(&n)
                && let Some(ch) = char::from_u32(n as u32)
            {
                state.set_reg(dst, Value::from_char(ch));
                return DispatchStatus::Continue;
            }
        }
        let prev = state.pc().wrapping_sub(2);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_cvt_ic(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_cvt_ci_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, src)) = read_reg2_fast(state) {
        let raw = state.get_reg(src);
        if raw.is_inline_int() {
            let ch = raw.as_char();
            state.set_reg(dst, Value::from_i64(ch as i64));
            return DispatchStatus::Continue;
        }
        let prev = state.pc().wrapping_sub(2);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_cvt_ci(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}
