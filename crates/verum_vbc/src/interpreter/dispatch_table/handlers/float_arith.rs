//! Float arithmetic handlers for VBC interpreter dispatch.

use super::super::super::autodiff::TapeOp;
use super::super::super::autodiff_record::{
    note_unsupported, record_binop, record_unop, unary_float_tape_op,
};
use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::arith_helpers::{fast_as_f64, resolve_arith_value};
use super::bytecode_io::*;
use crate::instruction::{Opcode, UnaryFloatOp};
use crate::value::Value;
use verum_common::Maybe;

// ============================================================================
// Handler Implementations - Float Arithmetic
// ============================================================================

#[inline(always)]
pub(super) fn direct_operand(raw: Value) -> Maybe<f64> {
    if raw.is_float() && !raw.is_nan_float() {
        Some(f64::from_bits(raw.to_bits()))
    } else {
        None
    }
}

#[inline(always)]
fn float_operand(state: &InterpreterState, reg: crate::instruction::Reg) -> InterpreterResult<f64> {
    let raw = state.get_reg(reg);
    if let Some(value) = direct_operand(raw) {
        return Ok(value);
    }
    Ok(fast_as_f64(resolve_arith_value(state, raw)?))
}

// Keep the operation and the matching tape event together. Every individual
// VBC result, including an intermediate NaN, crosses Value::from_f64.
#[inline(always)]
pub(super) fn binary(op: Opcode, a: f64, b: f64) -> Maybe<(f64, TapeOp)> {
    Some(match op {
        Opcode::AddF => (a + b, TapeOp::Add),
        Opcode::SubF => (a - b, TapeOp::Sub),
        Opcode::MulF => (a * b, TapeOp::Mul),
        Opcode::DivF => (a / b, TapeOp::Div),
        _ => return None,
    })
}

#[inline(always)]
pub(super) fn direct_binary(op: Opcode, a: Value, b: Value) -> Maybe<Value> {
    let (result, _) = binary(op, direct_operand(a)?, direct_operand(b)?)?;
    Some(Value::from_f64(result))
}

#[inline(always)]
fn handle_binary(
    state: &mut InterpreterState,
    op: Opcode,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let av = float_operand(state, a)?;
    let bv = float_operand(state, b)?;
    let (result, tape) = binary(op, av, bv).ok_or_else(|| InterpreterError::InvalidOpcode {
        opcode: op as u8,
        pc: state.pc() as usize,
    })?;
    state.set_reg(dst, Value::from_f64(result));
    if state.grad_recording {
        record_binop(state, tape, dst, a, b, av, bv, result);
    }
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_addf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    handle_binary(state, Opcode::AddF)
}

pub(in super::super) fn handle_subf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    handle_binary(state, Opcode::SubF)
}

pub(in super::super) fn handle_mulf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    handle_binary(state, Opcode::MulF)
}

pub(in super::super) fn handle_divf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    handle_binary(state, Opcode::DivF)
}

// ============================================================================
// Handler Implementations - Unary Float Operations
// ============================================================================

/// Shared by ordinary execution and the typed call graph. Keep operand
/// resolution, Value conversion and observation of tape events at the edges.
#[inline]
pub(super) fn unary(op: UnaryFloatOp, x: f64) -> f64 {
    use UnaryFloatOp::*;
    match op {
        Neg => -x,
        Abs => x.abs(),
        Sqrt => x.sqrt(),
        Exp => x.exp(),
        Log => x.ln(),
        Sin => x.sin(),
        Cos => x.cos(),
        Tan => x.tan(),
        Floor => x.floor(),
        Ceil => x.ceil(),
        Round => x.round(),
        Asin => x.asin(),
        Acos => x.acos(),
        Atan => x.atan(),
        Sinh => x.sinh(),
        Cosh => x.cosh(),
        Tanh => x.tanh(),
        Asinh => x.asinh(),
        Acosh => x.acosh(),
        Atanh => x.atanh(),
        Log10 => x.log10(),
        Log2 => x.log2(),
        Exp2 => x.exp2(),
        Cbrt => x.cbrt(),
        Expm1 => x.exp_m1(),
        Ln1p => x.ln_1p(),
        Signum => x.signum(),
        Trunc => x.trunc(),
        Fract => x.fract(),
        Recip => x.recip(),
    }
}

/// Unary float dispatch. Format: `[0x25] [sub_op:u8] [dst:reg] [src:reg]`
pub(in super::super) fn handle_negf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // Read sub-opcode byte for the specific unary float operation
    let sub_op = read_u8(state)?;
    let (dst, src) = read_reg2(state)?;

    let x = float_operand(state, src)?;

    let op = UnaryFloatOp::try_from(sub_op).map_err(|()| InterpreterError::InvalidSubOpcode {
        opcode: Opcode::NegF as u8,
        sub_opcode: sub_op,
    })?;
    let result = unary(op, x);
    state.set_reg(dst, Value::from_f64(result));
    match unary_float_tape_op(sub_op) {
        Some(op) => record_unop(state, op, dst, src, x, result),
        None => note_unsupported(state, "float unary operation without a VJP rule"),
    }
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Handler Implementations - More Float Arithmetic (0x28-0x2F)
// ============================================================================

/// Float power: `dst = a ** b`
pub(in super::super) fn handle_powf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, base, exp) = read_reg3(state)?;
    let bv = float_operand(state, base)?;
    let ev = float_operand(state, exp)?;
    let result = bv.powf(ev);
    state.set_reg(dst, Value::from_f64(result));
    if state.grad_recording {
        record_binop(state, TapeOp::Pow, dst, base, exp, bv, ev, result);
    }
    Ok(DispatchResult::Continue)
}

/// Float modulo: `dst = a % b`
pub(in super::super) fn handle_modf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let result = float_operand(state, a)? % float_operand(state, b)?;
    state.set_reg(dst, Value::from_f64(result));
    note_unsupported(state, "float modulo has no VJP rule");
    Ok(DispatchResult::Continue)
}

/// Float absolute value: `dst = |src|`
pub(in super::super) fn handle_absf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, src) = read_reg2(state)?;
    let x = float_operand(state, src)?;
    let result = unary(UnaryFloatOp::Abs, x);
    state.set_reg(dst, Value::from_f64(result));
    if state.grad_recording {
        record_unop(state, TapeOp::Abs, dst, src, x, result);
    }
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Native 1-Byte DispatchStatus Hot Handlers (T6604)
// ============================================================================

use super::super::return_channel::DispatchStatus;

macro_rules! define_narrow_binary_float_op {
    ($narrow:ident, $legacy:ident, $opcode:expr) => {
        pub(in super::super) fn $narrow(state: &mut InterpreterState) -> DispatchStatus {
            if !state.grad_recording
                && let Some((dst, a, b)) = read_reg3_fast(state)
            {
                let ra = state.get_reg(a);
                let rb = state.get_reg(b);
                if let Some(val) = direct_binary($opcode, ra, rb) {
                    state.set_reg(dst, val);
                    return DispatchStatus::Continue;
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

define_narrow_binary_float_op!(handle_addf_narrow, handle_addf, Opcode::AddF);
define_narrow_binary_float_op!(handle_subf_narrow, handle_subf, Opcode::SubF);
define_narrow_binary_float_op!(handle_mulf_narrow, handle_mulf, Opcode::MulF);
define_narrow_binary_float_op!(handle_divf_narrow, handle_divf, Opcode::DivF);

pub(in super::super) fn handle_absf_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if !state.grad_recording
        && let Some((dst, src)) = read_reg2_fast(state)
    {
        if let Some(x) = direct_operand(state.get_reg(src)) {
            state.set_reg(dst, Value::from_f64(unary(UnaryFloatOp::Abs, x)));
            return DispatchStatus::Continue;
        }
        let prev = state.pc().wrapping_sub(2);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_absf(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_negf_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if !state.grad_recording
        && let Some((sub_op, dst, src)) = read_u8_reg2_fast(state)
    {
        if sub_op <= 2
            && let Some(x) = direct_operand(state.get_reg(src))
        {
            let op = match sub_op {
                0 => UnaryFloatOp::Neg,
                1 => UnaryFloatOp::Abs,
                _ => UnaryFloatOp::Sqrt,
            };
            let r = unary(op, x);
            state.set_reg(dst, Value::from_f64(r));
            return DispatchStatus::Continue;
        }
        let prev = state.pc().wrapping_sub(3);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_negf(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_modf_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if !state.grad_recording
        && let Some((dst, a, b)) = read_reg3_fast(state)
    {
        if let (Some(av), Some(bv)) = (
            direct_operand(state.get_reg(a)),
            direct_operand(state.get_reg(b)),
        ) {
            state.set_reg(dst, Value::from_f64(av % bv));
            return DispatchStatus::Continue;
        }
        let prev = state.pc().wrapping_sub(3);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_modf(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}
