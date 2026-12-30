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
use crate::instruction::Opcode;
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

/// Unary float operations with sub-opcode dispatch.
///
/// Format: `[0x25] [sub_op:u8] [dst:reg] [src:reg]`
///
/// Sub-opcodes (basic, aligned with UnaryFloatOp enum):
/// - 0: Neg - Negate
/// - 1: Abs - Absolute value
/// - 2: Sqrt - Square root
/// - 3: Exp - Natural exponential (e^x)
/// - 4: Log - Natural logarithm (ln)
/// - 5: Sin - Sine
/// - 6: Cos - Cosine
/// - 7: Tan - Tangent
/// - 8: Floor - Floor (round down)
/// - 9: Ceil - Ceiling (round up)
/// - 10: Round - Round to nearest
///
/// Extended sub-opcodes (transcendental functions):
/// - 11: Asin - Inverse sine (arcsin)
/// - 12: Acos - Inverse cosine (arccos)
/// - 13: Atan - Inverse tangent (arctan)
/// - 14: Sinh - Hyperbolic sine
/// - 15: Cosh - Hyperbolic cosine
/// - 16: Tanh - Hyperbolic tangent
/// - 17: Asinh - Inverse hyperbolic sine
/// - 18: Acosh - Inverse hyperbolic cosine
/// - 19: Atanh - Inverse hyperbolic tangent
/// - 20: Log10 - Base-10 logarithm
/// - 21: Log2 - Base-2 logarithm
/// - 22: Exp2 - Base-2 exponential (2^x)
/// - 23: Cbrt - Cube root
/// - 24: Expm1 - exp(x) - 1 (accurate for small x)
/// - 25: Ln1p - ln(1 + x) (accurate for small x)
/// - 26: Signum - Sign function (-1, 0, or 1)
/// - 27: Trunc - Truncate toward zero
/// - 28: Fract - Fractional part
/// - 29: Recip - Reciprocal (1/x)
pub(in super::super) fn handle_negf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // Read sub-opcode byte for the specific unary float operation
    let sub_op = read_u8(state)?;
    let (dst, src) = read_reg2(state)?;

    let x = float_operand(state, src)?;

    let result = match sub_op {
        // Basic operations (0-10)
        0 => -x,         // Neg
        1 => x.abs(),    // Abs
        2 => x.sqrt(),   // Sqrt
        3 => x.exp(),    // Exp (e^x)
        4 => x.ln(),     // Log (natural log)
        5 => x.sin(),    // Sin
        6 => x.cos(),    // Cos
        7 => x.tan(),    // Tan
        8 => x.floor(),  // Floor
        9 => x.ceil(),   // Ceil
        10 => x.round(), // Round

        // Inverse trigonometric (11-13)
        11 => x.asin(), // Asin
        12 => x.acos(), // Acos
        13 => x.atan(), // Atan

        // Hyperbolic (14-16)
        14 => x.sinh(), // Sinh
        15 => x.cosh(), // Cosh
        16 => x.tanh(), // Tanh

        // Inverse hyperbolic (17-19)
        17 => x.asinh(), // Asinh
        18 => x.acosh(), // Acosh
        19 => x.atanh(), // Atanh

        // Logarithms and exponentials (20-22)
        20 => x.log10(), // Log10
        21 => x.log2(),  // Log2
        22 => x.exp2(),  // Exp2 (2^x)

        // Special functions (23-29)
        23 => x.cbrt(),   // Cbrt (cube root)
        24 => x.exp_m1(), // Expm1 (exp(x) - 1)
        25 => x.ln_1p(),  // Ln1p (ln(1 + x))
        26 => x.signum(), // Signum
        27 => x.trunc(),  // Trunc
        28 => x.fract(),  // Fract
        29 => x.recip(),  // Recip (1/x)

        _ => {
            return Err(InterpreterError::InvalidSubOpcode {
                opcode: 0x25,
                sub_opcode: sub_op,
            });
        }
    };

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
    let result = x.abs();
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
            state.set_reg(dst, Value::from_f64(x.abs()));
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
            let r = match sub_op {
                0 => -x,
                1 => x.abs(),
                _ => x.sqrt(),
            };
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
