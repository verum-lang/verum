//! Bitwise operations and generic arithmetic handlers for VBC interpreter dispatch.

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::super::format_value_for_print;
use super::arith_helpers::{arith_operand, inline_int_i64, resolve_arith_value};
use super::bytecode_io::*;
use super::integer_arith::{i128_result_signed, is_i128_op};
use crate::value::Value;

// ============================================================================
// Handler Implementations - Generic Arithmetic
// ============================================================================

pub(in super::super) fn handle_addg(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // Generic add via protocol - dispatch to int, float, or string concat
    let dst = read_reg(state)?;
    let a = read_reg(state)?;
    let b = read_reg(state)?;
    let protocol = read_varint(state)? as u32;
    let val_a = arith_operand(state, a)?;
    let val_b = arith_operand(state, b)?;

    if super::object_dispatch::try_push_declared_binary(
        state, dst, val_a, val_b, protocol, verum_ast::BinOp::Add,
    )? {
        return Ok(DispatchResult::Continue);
    }
    let result = if val_a.is_float() {
        Value::from_f64(val_a.as_f64() + val_b.as_f64())
    } else if val_a.is_small_string()
        || val_b.is_small_string()
        || (val_a.is_ptr()
            && !val_a.is_nil()
            && !val_a.is_int()
            && !val_a.is_float()
            && val_b.is_ptr()
            && !val_b.is_nil()
            && !val_b.is_int()
            && !val_b.is_float())
    {
        // String concatenation: convert both to strings and concat
        let a_str = format_value_for_print(state, val_a);
        let b_str = format_value_for_print(state, val_b);
        let concat = format!("{}{}", a_str, b_str);
        if let Some(small) = Value::from_small_string(&concat) {
            small
        } else {
            // Canonical heap Text record (ARCH-P5 final leg).
            let obj = state.heap.alloc_text(concat.as_bytes())?;
            state.record_allocation();
            Value::from_ptr(obj.as_ptr() as *mut u8)
        }
    } else if is_i128_op(val_a, val_b) {
        // 128-bit arm (T0272): full-width generic add.
        Value::from_i128_raw_signed(
            val_a.as_i128_raw().wrapping_add(val_b.as_i128_raw()),
            i128_result_signed(val_a, val_b),
        )
    } else {
        Value::from_i64(
            val_a
                .as_integer_compatible()
                .wrapping_add(val_b.as_integer_compatible()),
        )
    };
    state.set_reg(dst, result);
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_subg(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let a = read_reg(state)?;
    let b = read_reg(state)?;
    let protocol = read_varint(state)? as u32;
    let val_a = arith_operand(state, a)?;
    let val_b = arith_operand(state, b)?;

    if super::object_dispatch::try_push_declared_binary(
        state, dst, val_a, val_b, protocol, verum_ast::BinOp::Sub,
    )? {
        return Ok(DispatchResult::Continue);
    }
    let result = if val_a.is_float() {
        Value::from_f64(val_a.as_f64() - val_b.as_f64())
    } else if is_i128_op(val_a, val_b) {
        Value::from_i128_raw_signed(
            val_a.as_i128_raw().wrapping_sub(val_b.as_i128_raw()),
            i128_result_signed(val_a, val_b),
        )
    } else {
        Value::from_i64(
            val_a
                .as_integer_compatible()
                .wrapping_sub(val_b.as_integer_compatible()),
        )
    };
    state.set_reg(dst, result);
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_mulg(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let a = read_reg(state)?;
    let b = read_reg(state)?;
    let protocol = read_varint(state)? as u32;
    let val_a = arith_operand(state, a)?;
    let val_b = arith_operand(state, b)?;

    if super::object_dispatch::try_push_declared_binary(
        state, dst, val_a, val_b, protocol, verum_ast::BinOp::Mul,
    )? {
        return Ok(DispatchResult::Continue);
    }
    let result = if val_a.is_float() {
        Value::from_f64(val_a.as_f64() * val_b.as_f64())
    } else if is_i128_op(val_a, val_b) {
        Value::from_i128_raw_signed(
            val_a.as_i128_raw().wrapping_mul(val_b.as_i128_raw()),
            i128_result_signed(val_a, val_b),
        )
    } else {
        Value::from_i64(
            val_a
                .as_integer_compatible()
                .wrapping_mul(val_b.as_integer_compatible()),
        )
    };
    state.set_reg(dst, result);
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_divg(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let a = read_reg(state)?;
    let b = read_reg(state)?;
    let protocol = read_varint(state)? as u32;
    let val_a = arith_operand(state, a)?;
    let val_b = arith_operand(state, b)?;

    if super::object_dispatch::try_push_declared_binary(
        state, dst, val_a, val_b, protocol, verum_ast::BinOp::Div,
    )? {
        return Ok(DispatchResult::Continue);
    }
    let result = if val_a.is_float() {
        Value::from_f64(val_a.as_f64() / val_b.as_f64())
    } else if is_i128_op(val_a, val_b) {
        // Generic divide is signed (matches DivI / handle_divg's i64 arm).
        let divisor = val_b.as_i128_raw() as i128;
        if divisor == 0 {
            return Err(InterpreterError::DivisionByZero);
        }
        Value::from_i128_raw_signed(
            (val_a.as_i128_raw() as i128).wrapping_div(divisor) as u128,
            i128_result_signed(val_a, val_b),
        )
    } else {
        let divisor = val_b.as_integer_compatible();
        if divisor == 0 {
            return Err(InterpreterError::DivisionByZero);
        }
        Value::from_i64(val_a.as_integer_compatible().wrapping_div(divisor))
    };
    state.set_reg(dst, result);
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Handler Implementations - Bitwise Operations
// ============================================================================

pub(in super::super) fn handle_band(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if raw_a.is_inline_int() && raw_b.is_inline_int() {
        let result = inline_int_i64(raw_a) & inline_int_i64(raw_b);
        state.set_reg(dst, Value::from_i64(result));
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    if is_i128_op(va, vb) {
        let result = va.as_i128_raw() & vb.as_i128_raw();
        state.set_reg(
            dst,
            Value::try_from_i128_raw_signed(result, i128_result_signed(va, vb))?,
        );
        return Ok(DispatchResult::Continue);
    }
    let result = va.as_integer_compatible() & vb.as_integer_compatible();
    state.set_word(dst, result)?;
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_bor(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if raw_a.is_inline_int() && raw_b.is_inline_int() {
        let result = inline_int_i64(raw_a) | inline_int_i64(raw_b);
        state.set_reg(dst, Value::try_from_i64(result)?);
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    if is_i128_op(va, vb) {
        let result = va.as_i128_raw() | vb.as_i128_raw();
        state.set_reg(
            dst,
            Value::try_from_i128_raw_signed(result, i128_result_signed(va, vb))?,
        );
        return Ok(DispatchResult::Continue);
    }
    let result = va.as_integer_compatible() | vb.as_integer_compatible();
    state.set_word(dst, result)?;
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_bxor(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if raw_a.is_inline_int() && raw_b.is_inline_int() {
        let result = inline_int_i64(raw_a) ^ inline_int_i64(raw_b);
        state.set_reg(dst, Value::try_from_i64(result)?);
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    if is_i128_op(va, vb) {
        let result = va.as_i128_raw() ^ vb.as_i128_raw();
        state.set_reg(
            dst,
            Value::try_from_i128_raw_signed(result, i128_result_signed(va, vb))?,
        );
        return Ok(DispatchResult::Continue);
    }
    let result = va.as_integer_compatible() ^ vb.as_integer_compatible();
    state.set_word(dst, result)?;
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_shl(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if raw_a.is_inline_int() && raw_b.is_inline_int() {
        let shift = (inline_int_i64(raw_b) & 63) as u32;
        let result = inline_int_i64(raw_a).wrapping_shl(shift);
        state.set_word(dst, result)?;
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    // 128-bit arm (T0272): shift the full 128-bit value; the shift amount is
    // masked mod 128 (vs mod 64 for the i64 path).
    if va.is_boxed_i128() {
        let shift = (vb.as_integer_compatible() & 127) as u32;
        let result = va.as_i128_raw().wrapping_shl(shift);
        state.set_reg(
            dst,
            Value::try_from_i128_raw_signed(result, va.boxed_i128_is_signed())?,
        );
        return Ok(DispatchResult::Continue);
    }
    let shift = (vb.as_integer_compatible() & 63) as u32;
    let result = va.as_integer_compatible().wrapping_shl(shift);
    state.set_word(dst, result)?;
    Ok(DispatchResult::Continue)
}

/// Arithmetic (signed) shift right: `dst = a >> b`
/// Sign bit is preserved (sign-extended)
pub(in super::super) fn handle_shr(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if raw_a.is_inline_int() && raw_b.is_inline_int() {
        let shift = (inline_int_i64(raw_b) & 63) as u32;
        let result = inline_int_i64(raw_a).wrapping_shr(shift);
        state.set_reg(dst, Value::try_from_i64(result)?);
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    // 128-bit arm (T0272): arithmetic (sign-preserving) shift of the full
    // 128-bit value, amount masked mod 128.
    if va.is_boxed_i128() {
        let shift = (vb.as_integer_compatible() & 127) as u32;
        let result = (va.as_i128_raw() as i128).wrapping_shr(shift) as u128;
        state.set_reg(
            dst,
            Value::try_from_i128_raw_signed(result, va.boxed_i128_is_signed())?,
        );
        return Ok(DispatchResult::Continue);
    }
    let shift = (vb.as_integer_compatible() & 63) as u32;
    // Arithmetic shift: shift i64 directly to preserve sign bit
    let result = va.as_integer_compatible().wrapping_shr(shift);
    state.set_word(dst, result)?;
    Ok(DispatchResult::Continue)
}

/// Logical (unsigned) shift right: `dst = a >>> b`
pub(in super::super) fn handle_ushr(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if raw_a.is_inline_int() && raw_b.is_inline_int() {
        let shift = (inline_int_i64(raw_b) & 63) as u32;
        let result = (inline_int_i64(raw_a) as u64).wrapping_shr(shift) as i64;
        state.set_word(dst, result)?;
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    // 128-bit arm (T0272): logical (zero-fill) shift of the full 128-bit
    // value, amount masked mod 128. Result is unsigned.
    if va.is_boxed_i128() {
        let shift = (vb.as_integer_compatible() & 127) as u32;
        let result = va.as_i128_raw().wrapping_shr(shift);
        state.set_reg(dst, Value::try_from_i128_raw_signed(result, false)?);
        return Ok(DispatchResult::Continue);
    }
    let shift = (vb.as_integer_compatible() & 63) as u32;
    let result = (va.as_integer_compatible() as u64).wrapping_shr(shift) as i64;
    state.set_word(dst, result)?;
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_bnot(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // Bnot uses 3-register encoding (dst, a, b) for consistency with other bitwise ops
    // but b is ignored for NOT operation
    let (dst, src, _ignored) = read_reg3(state)?;
    let raw = state.get_reg(src);
    if raw.is_inline_int() {
        state.set_reg(dst, Value::try_from_i64(!inline_int_i64(raw))?);
        return Ok(DispatchResult::Continue);
    }
    let sv = resolve_arith_value(state, raw)?;
    // 128-bit arm (T0272): complement the full 128 bits.
    if sv.is_boxed_i128() {
        let result = !sv.as_i128_raw();
        state.set_reg(
            dst,
            Value::try_from_i128_raw_signed(result, sv.boxed_i128_is_signed())?,
        );
        return Ok(DispatchResult::Continue);
    }
    let result = !sv.as_integer_compatible();
    state.set_word(dst, result)?;
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Native 1-Byte DispatchStatus Hot Handlers (T6604)
// ============================================================================

use super::super::return_channel::DispatchStatus;

macro_rules! define_narrow_bitwise_op {
    ($narrow:ident, $legacy:ident, $op:expr) => {
        pub(in super::super) fn $narrow(state: &mut InterpreterState) -> DispatchStatus {
            if let Some((dst, a, b)) = read_reg3_fast(state) {
                let raw_a = state.get_reg(a);
                let raw_b = state.get_reg(b);
                if raw_a.is_inline_int() && raw_b.is_inline_int() {
                    let result: i64 = ($op)(inline_int_i64(raw_a), inline_int_i64(raw_b));
                    if (result << 16) >> 16 == result {
                        state.set_reg(dst, Value::from_i64(result));
                        return DispatchStatus::Continue;
                    }
                    return match Value::try_from_i64(result) {
                        Ok(v) => {
                            state.set_reg(dst, v);
                            DispatchStatus::Continue
                        }
                        Err(err) => state.dispatch_return.record(Err(err.into())),
                    };
                }
                if raw_a.is_int()
                    && raw_b.is_int()
                    && !raw_a.is_boxed_i128()
                    && !raw_b.is_boxed_i128()
                {
                    let result: i64 = ($op)(raw_a.as_i64(), raw_b.as_i64());
                    if (result << 16) >> 16 == result {
                        state.set_reg(dst, Value::from_i64(result));
                        return DispatchStatus::Continue;
                    }
                    return match Value::try_from_i64(result) {
                        Ok(v) => {
                            state.set_reg(dst, v);
                            DispatchStatus::Continue
                        }
                        Err(err) => state.dispatch_return.record(Err(err.into())),
                    };
                }
                let prev = state.pc().wrapping_sub(3);
                state.call_stack.set_pc(prev);
            }
            #[cold]
            #[inline(never)]
            fn slow(state: &mut InterpreterState) -> DispatchStatus {
                let res = $legacy(state);
                state.dispatch_return.record(res)
            }
            slow(state)
        }
    };
}

define_narrow_bitwise_op!(handle_band_narrow, handle_band, |a: i64, b: i64| a & b);
define_narrow_bitwise_op!(handle_bor_narrow, handle_bor, |a: i64, b: i64| a | b);
define_narrow_bitwise_op!(handle_bxor_narrow, handle_bxor, |a: i64, b: i64| a ^ b);
define_narrow_bitwise_op!(handle_shl_narrow, handle_shl, |a: i64, b: i64| a.wrapping_shl((b & 63) as u32));
define_narrow_bitwise_op!(handle_shr_narrow, handle_shr, |a: i64, b: i64| a.wrapping_shr((b & 63) as u32));
define_narrow_bitwise_op!(handle_ushr_narrow, handle_ushr, |a: i64, b: i64| ((a as u64).wrapping_shr((b & 63) as u32)) as i64);

pub(in super::super) fn handle_bnot_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, src, _ignored)) = read_reg3_fast(state) {
        let raw = state.get_reg(src);
        if raw.is_inline_int() {
            let result = !inline_int_i64(raw);
            if (result << 16) >> 16 == result {
                state.set_reg(dst, Value::from_i64(result));
                return DispatchStatus::Continue;
            }
        }
        let prev = state.pc().wrapping_sub(3);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_bnot(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}
