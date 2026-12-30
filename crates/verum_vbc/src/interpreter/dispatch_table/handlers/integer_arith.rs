//! Integer arithmetic handlers for VBC interpreter dispatch.

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::super::format_value_for_print;
use super::arith_helpers::{fast_as_f64, inline_int_i64, resolve_arith_value};
use super::bytecode_io::*;
use crate::value::Value;

// ============================================================================
// Handler Implementations - Integer Arithmetic
// ============================================================================

/// Coerce an operand to `f64` for the generic-arithmetic float arms
/// (T0497).
///
/// Generic arithmetic erases `a: T, b: T` (with `T = Float`) to a
/// type-param `TypeKind`, so codegen emits the integer `AddI/SubI/…`
/// opcodes rather than their float twins. The handlers below add a
/// float arm that fires when either operand is a real NaN-box float, so
/// the value is computed in `f64` instead of being truncated through
/// `as_integer_compatible`. A real float decodes via `as_f64`; an
/// integer-tagged operand (a mixed `Float`/`Int` generic instantiation)
/// converts through its integer value — never `as_f64` on an int
/// bitcast, whose bit pattern reads back as `NaN`.
#[inline]
fn operand_as_f64(v: Value) -> f64 {
    if v.is_float() {
        fast_as_f64(v)
    } else {
        v.as_integer_compatible() as f64
    }
}

/// T0272: true when either operand is a boxed 128-bit integer, so the op MUST
/// be evaluated at full 128-bit width instead of narrowing through `as_i64`
/// (which keeps only the low 64 bits, silently corrupting wide values). Shared
/// with the bitwise handlers (`super::bitwise`).
#[inline]
pub(super) fn is_i128_op(a: Value, b: Value) -> bool {
    a.is_boxed_i128() || b.is_boxed_i128()
}

/// Signedness to stamp on a 128-bit arithmetic *result*: the primary boxed
/// operand's flag (the typechecker guarantees both operands share a type, so
/// they agree), signed by default. Steers display only — the arithmetic bits
/// are two's-complement and identical for a given signed/unsigned opcode.
#[inline]
pub(super) fn i128_result_signed(a: Value, b: Value) -> bool {
    if a.is_boxed_i128() {
        a.boxed_i128_is_signed()
    } else if b.is_boxed_i128() {
        b.boxed_i128_is_signed()
    } else {
        true
    }
}

pub(in super::super) fn handle_addi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);

    // Pre-`arith_operand` fast path: inline integers (TAG_INTEGER) are disjoint
    // from every reference encoding, float, boxed int, string, and pointer.
    if let Some(value) = super::scalar_run::binary(crate::instruction::Opcode::AddI, raw_a, raw_b) {
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }

    let val_a = resolve_arith_value(state, raw_a)?;
    let val_b = resolve_arith_value(state, raw_b)?;

    // Post-resolve fast path (e.g. `&Int + Int` after deref):
    if val_a.is_inline_int() && val_b.is_inline_int() {
        let result = inline_int_i64(val_a).wrapping_add(inline_int_i64(val_b));
        state.set_reg(dst, Value::try_from_i64(result)?);
        return Ok(DispatchResult::Continue);
    }

    // ADDI-RESOLVE-1 used to sit here, resolving reference shapes for this
    // handler alone: `acc += &(*w).clone()` reaches AddI with a CBGR ref to
    // the clone's TEMP register on the RHS, the classification saw neither a
    // small string nor an inline int, and the integer-extract arm summed
    // NaN-box/pointer BITS ("26826347891").  The resolve now happens for
    // every handler in the family, in `arith_operand` above — see the note
    // there for what the thirty siblings answered without it. Refs are never
    // inline ints, so the fast path above is unaffected either way.

    // FLOAT arm (T0497): a generic `a + b` on `Float` type-params reaches
    // AddI (codegen sees a non-`Float` type-param `TypeKind` and never
    // emits AddF), so without this arm the integer path below truncates
    // both operands (`add_them(2.5, 1.0)` → 3). Placed alongside the
    // string-concat arm, after the reference resolve. Real floats reach
    // AddI only via that generic erasure — the typechecker never feeds
    // AddI two concrete floats — so this is strictly-better, and the
    // both-inline-int fast path above is left untouched (zero cost).
    if val_a.is_float() || val_b.is_float() {
        let result = operand_as_f64(val_a) + operand_as_f64(val_b);
        state.set_reg(dst, Value::from_f64(result));
        return Ok(DispatchResult::Continue);
    }

    // 128-bit arm (T0272): when either operand is a boxed Int128/UInt128,
    // compute the sum at full width and re-box, so the result never collapses
    // through the i64 window. `wrapping_add` on the raw u128 bits is correct
    // for both signednesses (two's complement).
    if is_i128_op(val_a, val_b) {
        let result = val_a.as_i128_raw().wrapping_add(val_b.as_i128_raw());
        state.set_reg(
            dst,
            Value::try_from_i128_raw_signed(result, i128_result_signed(val_a, val_b))?,
        );
        return Ok(DispatchResult::Continue);
    }

    // Slow path: string concatenation fallback.  Heap Texts count —
    // an accumulator that outgrew the 6-byte small-string form must
    // keep concatenating, not fall into the integer-extract arm.
    if val_a.is_small_string()
        || val_b.is_small_string()
        || super::string_helpers::is_heap_string(&val_a)
        || super::string_helpers::is_heap_string(&val_b)
    {
        let a_str = format_value_for_print(state, val_a);
        let b_str = format_value_for_print(state, val_b);
        let concat = format!("{}{}", a_str, b_str);
        let result = if let Some(small) = Value::from_small_string(&concat) {
            small
        } else {
            // Canonical heap Text record (ARCH-P5 final leg).
            let obj = state.heap.alloc_text(concat.as_bytes())?;
            state.record_allocation();
            Value::from_ptr(obj.as_ptr() as *mut u8)
        };
        state.set_reg(dst, result);
    } else if val_a.is_ptr()
        && super::object_dispatch::try_push_operator_method_frame(
            state,
            dst,
            val_a,
            Some(val_b),
            "add",
        )?
    {
        // OBJECT arm: a heap record whose type implements `add`
        // (generic `a + b` with T = a user type, e.g. Complex inside
        // matmul) dispatches to it; the pushed frame's return lands in
        // `dst`. Pre-fix this fell into the integer-extract arm below
        // and summed the two NaN-box pointers.
        return Ok(DispatchResult::Continue);
    } else {
        // Non-inline integers (boxed, pointer-tagged from compiled stdlib, etc.) — extract and add
        let result = val_a
            .as_integer_compatible()
            .wrapping_add(val_b.as_integer_compatible());
        state.set_reg(dst, Value::try_from_i64(result)?);
    }
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_subi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if let Some(value) = super::scalar_run::binary(crate::instruction::Opcode::SubI, raw_a, raw_b) {
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    if va.is_inline_int() && vb.is_inline_int() {
        let result = inline_int_i64(va).wrapping_sub(inline_int_i64(vb));
        state.set_reg(dst, Value::try_from_i64(result)?);
        return Ok(DispatchResult::Continue);
    }
    // FLOAT arm (T0497): generic `a - b` on `Float` type-params erases to
    // SubI; without this the integer path truncates the operands. See
    // `handle_addi` for the full rationale.
    if va.is_float() || vb.is_float() {
        let result = operand_as_f64(va) - operand_as_f64(vb);
        state.set_reg(dst, Value::from_f64(result));
        return Ok(DispatchResult::Continue);
    }
    // 128-bit arm (T0272): full-width subtraction, see `handle_addi`.
    if is_i128_op(va, vb) {
        let result = va.as_i128_raw().wrapping_sub(vb.as_i128_raw());
        state.set_reg(
            dst,
            Value::try_from_i128_raw_signed(result, i128_result_signed(va, vb))?,
        );
        return Ok(DispatchResult::Continue);
    }
    // OBJECT arm: see `handle_addi` — user types with a `sub` impl
    // reached through generic erasure dispatch instead of extracting.
    if va.is_ptr()
        && super::object_dispatch::try_push_operator_method_frame(
            state,
            dst,
            va,
            Some(vb),
            "sub",
        )?
    {
        return Ok(DispatchResult::Continue);
    }
    // Use `as_integer_compatible` (matches `handle_addi`) so operands that
    // are not tagged Int — pointer-tagged values from compiled stdlib,
    // Unit/Nil holes, small-string residuals — do not panic. The CBGR
    // allocator's `Shared::new` path passes `SharedInner<T>.size` through
    // a codegen path that lands here on a value still wearing its
    // construction-time tag (observed in `Shared<Int>::new(42)`).
    let result = va
        .as_integer_compatible()
        .wrapping_sub(vb.as_integer_compatible());
    state.set_reg(dst, Value::from_i64(result));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_muli(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if let Some(value) = super::scalar_run::binary(crate::instruction::Opcode::MulI, raw_a, raw_b) {
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    if va.is_inline_int() && vb.is_inline_int() {
        let result = inline_int_i64(va).wrapping_mul(inline_int_i64(vb));
        state.set_reg(dst, Value::from_i64(result));
        return Ok(DispatchResult::Continue);
    }
    // FLOAT arm (T0497): generic `a * b` on `Float` type-params erases to
    // MulI; see `handle_addi`.
    if va.is_float() || vb.is_float() {
        let result = operand_as_f64(va) * operand_as_f64(vb);
        state.set_reg(dst, Value::from_f64(result));
        return Ok(DispatchResult::Continue);
    }
    // 128-bit arm (T0272): full-width multiply, see `handle_addi`. This is the
    // case that catches two moderate Int128 operands whose product overflows
    // i64 (e.g. 10^12 * 10^12) — the pre-fix i64 path silently wrapped it.
    if is_i128_op(va, vb) {
        let result = va.as_i128_raw().wrapping_mul(vb.as_i128_raw());
        state.set_reg(
            dst,
            Value::from_i128_raw_signed(result, i128_result_signed(va, vb)),
        );
        return Ok(DispatchResult::Continue);
    }
    // OBJECT arm: see `handle_addi` — user types with a `mul` impl
    // reached through generic erasure dispatch instead of extracting.
    if va.is_ptr()
        && super::object_dispatch::try_push_operator_method_frame(
            state,
            dst,
            va,
            Some(vb),
            "mul",
        )?
    {
        return Ok(DispatchResult::Continue);
    }
    // Same tag-robustness as handle_addi / handle_subi.
    let result = va
        .as_integer_compatible()
        .wrapping_mul(vb.as_integer_compatible());
    state.set_reg(dst, Value::from_i64(result));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_divi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if raw_a.is_inline_int() && raw_b.is_inline_int() {
        let divisor = inline_int_i64(raw_b);
        if divisor == 0 {
            return Err(InterpreterError::DivisionByZero);
        }
        let result = inline_int_i64(raw_a).wrapping_div(divisor);
        state.set_reg(dst, Value::from_i64(result));
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    // FLOAT arm (T0497): generic `a / b` on `Float` type-params erases to
    // DivI; see `handle_addi`. Divide-by-zero is guarded consistently with
    // the integer path below.
    if va.is_float() || vb.is_float() {
        let divisor = operand_as_f64(vb);
        if divisor == 0.0 {
            return Err(InterpreterError::DivisionByZero);
        }
        state.set_reg(dst, Value::from_f64(operand_as_f64(va) / divisor));
        return Ok(DispatchResult::Continue);
    }
    // 128-bit arm (T0272): signed full-width division (DivI is the signed
    // opcode; codegen emits UDivI for unsigned operands, handled separately).
    if is_i128_op(va, vb) {
        let b = vb.as_i128_raw() as i128;
        if b == 0 {
            return Err(InterpreterError::DivisionByZero);
        }
        let result = (va.as_i128_raw() as i128).wrapping_div(b);
        state.set_reg(
            dst,
            Value::from_i128_raw_signed(result as u128, i128_result_signed(va, vb)),
        );
        return Ok(DispatchResult::Continue);
    }
    // OBJECT arm: see `handle_addi` — user types with a `div` impl
    // reached through generic erasure dispatch instead of extracting.
    // Placed before the divisor extraction so a heap-object divisor
    // never reads as a spurious integer zero.
    if va.is_ptr()
        && super::object_dispatch::try_push_operator_method_frame(
            state,
            dst,
            va,
            Some(vb),
            "div",
        )?
    {
        return Ok(DispatchResult::Continue);
    }
    let divisor = vb.as_integer_compatible();
    if divisor == 0 {
        return Err(InterpreterError::DivisionByZero);
    }
    let result = va.as_integer_compatible().wrapping_div(divisor);
    state.set_reg(dst, Value::from_i64(result));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_modi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if raw_a.is_inline_int() && raw_b.is_inline_int() {
        let divisor = inline_int_i64(raw_b);
        if divisor == 0 {
            return Err(InterpreterError::DivisionByZero);
        }
        let result = inline_int_i64(raw_a).wrapping_rem(divisor);
        state.set_reg(dst, Value::from_i64(result));
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    // FLOAT arm (T0497): generic `a % b` on `Float` type-params erases to
    // ModI; see `handle_addi`. Divide-by-zero is guarded consistently with
    // the integer path below.
    if va.is_float() || vb.is_float() {
        let divisor = operand_as_f64(vb);
        if divisor == 0.0 {
            return Err(InterpreterError::DivisionByZero);
        }
        state.set_reg(dst, Value::from_f64(operand_as_f64(va) % divisor));
        return Ok(DispatchResult::Continue);
    }
    // 128-bit arm (T0272): signed full-width remainder, see `handle_divi`.
    if is_i128_op(va, vb) {
        let b = vb.as_i128_raw() as i128;
        if b == 0 {
            return Err(InterpreterError::DivisionByZero);
        }
        let result = (va.as_i128_raw() as i128).wrapping_rem(b);
        state.set_reg(
            dst,
            Value::from_i128_raw_signed(result as u128, i128_result_signed(va, vb)),
        );
        return Ok(DispatchResult::Continue);
    }
    // OBJECT arm: see `handle_addi`/`handle_divi` — `rem` impls
    // dispatch; heap-object divisors never read as integer zero.
    if va.is_ptr()
        && super::object_dispatch::try_push_operator_method_frame(
            state,
            dst,
            va,
            Some(vb),
            "rem",
        )?
    {
        return Ok(DispatchResult::Continue);
    }
    let divisor = vb.as_integer_compatible();
    if divisor == 0 {
        return Err(InterpreterError::DivisionByZero);
    }
    let result = va.as_integer_compatible().wrapping_rem(divisor);
    state.set_reg(dst, Value::from_i64(result));
    Ok(DispatchResult::Continue)
}

#[inline]
fn extract_u64_operand(value: Value, operation: &'static str) -> InterpreterResult<u64> {
    value.try_as_u64_bits().ok_or(InterpreterError::TypeMismatch {
        expected: "Int/UInt64",
        got: "non-integer",
        operation,
    })
}

#[inline]
fn extract_u128_operand(value: Value, operation: &'static str) -> InterpreterResult<u128> {
    value.try_as_u128_bits().ok_or(InterpreterError::TypeMismatch {
        expected: "Int/UInt128",
        got: "non-integer",
        operation,
    })
}

/// Unsigned integer division: `dst = (a as u64) / (b as u64)`.
///
/// Reinterprets the i64 register payloads as `u64` for the division,
/// then stores the u64 result back as the same bit pattern. Required
/// because `(u64::MAX) / 10 = 1844674407370955161` whereas
/// `(i64)(-1) / 10 = 0` — same bit pattern, different operations.
/// `Text.parse_int` and any other stdlib path that operates on
/// `UInt64` magnitudes ≥ 2^63 depends on this.
pub(in super::super) fn handle_udivi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if raw_a.is_inline_int() && raw_b.is_inline_int() {
        let divisor = inline_int_i64(raw_b) as u64;
        if divisor == 0 {
            return Err(InterpreterError::DivisionByZero);
        }
        let result = (inline_int_i64(raw_a) as u64).wrapping_div(divisor) as i64;
        state.set_reg(dst, Value::from_i64(result));
        return Ok(DispatchResult::Continue);
    }
    // 128-bit arm (T0272/T1960): full-width unsigned division with checked
    // zero-extension of mixed narrow 64-bit operands and explicit rejection
    // of non-integer inputs.
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    if is_i128_op(va, vb) {
        let dividend = extract_u128_operand(va, "UDivI")?;
        let divisor = extract_u128_operand(vb, "UDivI")?;
        if divisor == 0 {
            return Err(InterpreterError::DivisionByZero);
        }
        let result = dividend.wrapping_div(divisor);
        state.set_reg(dst, Value::from_i128_raw_signed(result, false));
        return Ok(DispatchResult::Continue);
    }
    let dividend = extract_u64_operand(va, "UDivI")?;
    let divisor = extract_u64_operand(vb, "UDivI")?;
    if divisor == 0 {
        return Err(InterpreterError::DivisionByZero);
    }
    let result = dividend.wrapping_div(divisor) as i64;
    state.set_reg(dst, Value::from_i64(result));
    Ok(DispatchResult::Continue)
}

/// Unsigned integer remainder: `dst = (a as u64) % (b as u64)`.
/// Sister handler to `handle_udivi` — same justification.
pub(in super::super) fn handle_umodi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if raw_a.is_inline_int() && raw_b.is_inline_int() {
        let divisor = inline_int_i64(raw_b) as u64;
        if divisor == 0 {
            return Err(InterpreterError::DivisionByZero);
        }
        let result = (inline_int_i64(raw_a) as u64).wrapping_rem(divisor) as i64;
        state.set_reg(dst, Value::from_i64(result));
        return Ok(DispatchResult::Continue);
    }
    // 128-bit arm (T0272/T1960): full-width unsigned remainder with checked
    // zero-extension of mixed narrow 64-bit operands and explicit rejection
    // of non-integer inputs.
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    if is_i128_op(va, vb) {
        let dividend = extract_u128_operand(va, "UModI")?;
        let divisor = extract_u128_operand(vb, "UModI")?;
        if divisor == 0 {
            return Err(InterpreterError::DivisionByZero);
        }
        let result = dividend.wrapping_rem(divisor);
        state.set_reg(dst, Value::from_i128_raw_signed(result, false));
        return Ok(DispatchResult::Continue);
    }
    let dividend = extract_u64_operand(va, "UModI")?;
    let divisor = extract_u64_operand(vb, "UModI")?;
    if divisor == 0 {
        return Err(InterpreterError::DivisionByZero);
    }
    let result = dividend.wrapping_rem(divisor) as i64;
    state.set_reg(dst, Value::from_i64(result));
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Handler Implementations - Unary Integer Operations
// ============================================================================

pub(in super::super) fn handle_negi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, src) = read_reg2(state)?;
    let raw = state.get_reg(src);
    if raw.is_inline_int() {
        state.set_reg(dst, Value::from_i64(inline_int_i64(raw).wrapping_neg()));
        return Ok(DispatchResult::Continue);
    }
    let sv = resolve_arith_value(state, raw)?;
    // FLOAT arm (T0497): generic unary `-x` on a `Float` type-param erases
    // to NegI; see `handle_addi`.
    if sv.is_float() {
        state.set_reg(dst, Value::from_f64(-fast_as_f64(sv)));
        return Ok(DispatchResult::Continue);
    }
    // 128-bit arm (T0272): full-width negation (two's complement), preserving
    // the operand's signedness for display.
    if sv.is_boxed_i128() {
        let result = 0u128.wrapping_sub(sv.as_i128_raw());
        state.set_reg(
            dst,
            Value::from_i128_raw_signed(result, sv.boxed_i128_is_signed()),
        );
        return Ok(DispatchResult::Continue);
    }
    // OBJECT arm: see `handle_addi` — user types with a `neg` impl
    // (generic unary `-x` with T = a user type) dispatch instead of
    // extracting.
    if sv.is_ptr()
        && super::object_dispatch::try_push_operator_method_frame(state, dst, sv, None, "neg")?
    {
        return Ok(DispatchResult::Continue);
    }
    let result = sv.as_integer_compatible().wrapping_neg();
    state.set_reg(dst, Value::from_i64(result));
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Handler Implementations - More Arithmetic (0x28-0x2F)
// ============================================================================

/// Integer power: `dst = a ** b`
pub(in super::super) fn handle_powi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, base, exp) = read_reg3(state)?;
    let raw_base = state.get_reg(base);
    let raw_exp = state.get_reg(exp);
    if raw_base.is_inline_int() && raw_exp.is_inline_int() {
        let base_val = inline_int_i64(raw_base);
        let exp_val = inline_int_i64(raw_exp);
        let result = if exp_val >= 0 && exp_val <= u32::MAX as i64 {
            base_val.wrapping_pow(exp_val as u32)
        } else {
            0
        };
        state.set_reg(dst, Value::from_i64(result));
        return Ok(DispatchResult::Continue);
    }
    let base_v = resolve_arith_value(state, raw_base)?;
    let exp_v = resolve_arith_value(state, raw_exp)?;
    // FLOAT arm (T0497): generic `a ** b` on `Float` type-params erases to
    // PowI; compute via `f64::powf`. See `handle_addi`.
    if base_v.is_float() || exp_v.is_float() {
        let result = operand_as_f64(base_v).powf(operand_as_f64(exp_v));
        state.set_reg(dst, Value::from_f64(result));
        return Ok(DispatchResult::Continue);
    }
    // 128-bit arm (T0272): full-width integer power when the base is a boxed
    // Int128. Exponents are small non-negative counts (a negative exponent
    // truncates to 0, matching the i64 path).
    if base_v.is_boxed_i128() {
        let exp_i128 = exp_v.as_i128_raw() as i128;
        let result = if (0..=u32::MAX as i128).contains(&exp_i128) {
            base_v.as_i128_raw().wrapping_pow(exp_i128 as u32)
        } else {
            0
        };
        state.set_reg(
            dst,
            Value::from_i128_raw_signed(result, base_v.boxed_i128_is_signed()),
        );
        return Ok(DispatchResult::Continue);
    }
    let base_val = base_v.as_integer_compatible();
    let exp_val = exp_v.as_integer_compatible();
    // Use checked power to handle overflow
    let result = if exp_val >= 0 && exp_val <= u32::MAX as i64 {
        base_val.wrapping_pow(exp_val as u32)
    } else {
        0 // Negative exponent for int returns 0 (integer truncation)
    };
    state.set_reg(dst, Value::from_i64(result));
    Ok(DispatchResult::Continue)
}

/// Integer absolute value: `dst = |src|`
pub(in super::super) fn handle_absi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, src) = read_reg2(state)?;
    let raw = state.get_reg(src);
    if raw.is_inline_int() {
        state.set_reg(dst, Value::from_i64(inline_int_i64(raw).wrapping_abs()));
        return Ok(DispatchResult::Continue);
    }
    let src_val = resolve_arith_value(state, raw)?;
    // FLOAT arm (T0497): generic `|x|` on a `Float` type-param erases to
    // AbsI; see `handle_addi`.
    // A boxed quiet NaN also carries a Float, outside the unboxed tag range.
    if let Some(x) = src_val.try_as_f64() {
        state.set_reg(dst, Value::from_f64(x.abs()));
        return Ok(DispatchResult::Continue);
    }
    // 128-bit arm (T0272): full-width absolute value. An unsigned value is
    // already non-negative (identity).
    if src_val.is_boxed_i128() {
        let raw = src_val.as_i128_raw();
        let signed = src_val.boxed_i128_is_signed();
        let result = if signed {
            (raw as i128).wrapping_abs() as u128
        } else {
            raw
        };
        state.set_reg(dst, Value::from_i128_raw_signed(result, signed));
        return Ok(DispatchResult::Continue);
    }
    let result = src_val.as_integer_compatible().wrapping_abs();
    state.set_reg(dst, Value::from_i64(result));
    Ok(DispatchResult::Continue)
}

/// Increment: `dst = src + 1`
pub(in super::super) fn handle_inc(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, src) = read_reg2(state)?;
    let raw = state.get_reg(src);
    if raw.is_inline_int() {
        state.set_reg(dst, Value::from_i64(inline_int_i64(raw).wrapping_add(1)));
        return Ok(DispatchResult::Continue);
    }
    let sv = resolve_arith_value(state, raw)?;
    // 128-bit arm (T0272): keep a boxed Int128 at full width across `+ 1`.
    if sv.is_boxed_i128() {
        let result = sv.as_i128_raw().wrapping_add(1);
        state.set_reg(
            dst,
            Value::from_i128_raw_signed(result, sv.boxed_i128_is_signed()),
        );
        return Ok(DispatchResult::Continue);
    }
    let result = sv.as_integer_compatible().wrapping_add(1);
    state.set_reg(dst, Value::from_i64(result));
    Ok(DispatchResult::Continue)
}

/// Decrement: `dst = src - 1`
pub(in super::super) fn handle_dec(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, src) = read_reg2(state)?;
    let raw = state.get_reg(src);
    if raw.is_inline_int() {
        state.set_reg(dst, Value::from_i64(inline_int_i64(raw).wrapping_sub(1)));
        return Ok(DispatchResult::Continue);
    }
    let sv = resolve_arith_value(state, raw)?;
    // 128-bit arm (T0272): keep a boxed Int128 at full width across `- 1`.
    if sv.is_boxed_i128() {
        let result = sv.as_i128_raw().wrapping_sub(1);
        state.set_reg(
            dst,
            Value::from_i128_raw_signed(result, sv.boxed_i128_is_signed()),
        );
        return Ok(DispatchResult::Continue);
    }
    let result = sv.as_integer_compatible().wrapping_sub(1);
    state.set_reg(dst, Value::from_i64(result));
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Native 1-Byte DispatchStatus Hot Handlers (T6604)
// ============================================================================

use super::super::return_channel::DispatchStatus;

macro_rules! define_narrow_binary_int_op {
    ($narrow:ident, $legacy:ident, $opcode:expr) => {
        pub(in super::super) fn $narrow(state: &mut InterpreterState) -> DispatchStatus {
            if let Some((dst, a, b)) = read_reg3_fast(state) {
                let raw_a = state.get_reg(a);
                let raw_b = state.get_reg(b);
                if let Some(value) = super::scalar_run::binary($opcode, raw_a, raw_b) {
                    state.set_reg(dst, value);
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

define_narrow_binary_int_op!(handle_addi_narrow, handle_addi, crate::instruction::Opcode::AddI);
define_narrow_binary_int_op!(handle_subi_narrow, handle_subi, crate::instruction::Opcode::SubI);
define_narrow_binary_int_op!(handle_muli_narrow, handle_muli, crate::instruction::Opcode::MulI);

pub(in super::super) fn handle_inc_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, src)) = read_reg2_fast(state) {
        let raw = state.get_reg(src);
        if raw.is_inline_int() {
            let next = inline_int_i64(raw).wrapping_add(1);
            if (next << 16) >> 16 == next {
                state.set_reg(dst, Value::from_i64(next));
                return DispatchStatus::Continue;
            }
        }
        let prev = state.pc().wrapping_sub(2);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_inc(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_dec_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, src)) = read_reg2_fast(state) {
        let raw = state.get_reg(src);
        if raw.is_inline_int() {
            let next = inline_int_i64(raw).wrapping_sub(1);
            if (next << 16) >> 16 == next {
                state.set_reg(dst, Value::from_i64(next));
                return DispatchStatus::Continue;
            }
        }
        let prev = state.pc().wrapping_sub(2);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_dec(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_divi_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, a, b)) = read_reg3_fast(state) {
        let raw_a = state.get_reg(a);
        let raw_b = state.get_reg(b);
        if raw_a.is_inline_int() && raw_b.is_inline_int() {
            let divisor = inline_int_i64(raw_b);
            if divisor != 0 {
                let result = inline_int_i64(raw_a).wrapping_div(divisor);
                if (result << 16) >> 16 == result {
                    state.set_reg(dst, Value::from_i64(result));
                    return DispatchStatus::Continue;
                }
            }
        }
        let prev = state.pc().wrapping_sub(3);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_divi(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_modi_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, a, b)) = read_reg3_fast(state) {
        let raw_a = state.get_reg(a);
        let raw_b = state.get_reg(b);
        if raw_a.is_inline_int() && raw_b.is_inline_int() {
            let divisor = inline_int_i64(raw_b);
            if divisor != 0 {
                let result = inline_int_i64(raw_a).wrapping_rem(divisor);
                if (result << 16) >> 16 == result {
                    state.set_reg(dst, Value::from_i64(result));
                    return DispatchStatus::Continue;
                }
            }
        }
        let prev = state.pc().wrapping_sub(3);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_modi(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_negi_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, src)) = read_reg2_fast(state) {
        let raw = state.get_reg(src);
        if raw.is_inline_int() {
            let result = inline_int_i64(raw).wrapping_neg();
            if (result << 16) >> 16 == result {
                state.set_reg(dst, Value::from_i64(result));
                return DispatchStatus::Continue;
            }
        }
        let prev = state.pc().wrapping_sub(2);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_negi(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_absi_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, src)) = read_reg2_fast(state) {
        let raw = state.get_reg(src);
        if raw.is_inline_int() {
            let result = inline_int_i64(raw).wrapping_abs();
            if (result << 16) >> 16 == result {
                state.set_reg(dst, Value::from_i64(result));
                return DispatchStatus::Continue;
            }
        }
        let prev = state.pc().wrapping_sub(2);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_absi(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}
