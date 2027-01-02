//! Arithmetic helper functions for VBC interpreter dispatch.
//! Includes wrapping and saturating arithmetic with bit-width support.

// ============================================================================
// Bit Mask and Sign Extension
// ============================================================================

/// Computes the mask for a given bit width.
#[inline(always)]
pub(super) fn type_mask(width: u8) -> u64 {
    match width {
        8 => 0xFF,
        16 => 0xFFFF,
        32 => 0xFFFF_FFFF,
        64 | 128 => u64::MAX,
        _ => u64::MAX, // Default to 64-bit
    }
}

/// Sign-extends a value from the given bit width to i64.
#[inline(always)]
pub(super) fn sign_extend(value: u64, width: u8, mask: u64) -> i64 {
    let sign_bit = 1u64 << (width - 1);
    if value & sign_bit != 0 {
        (value | !mask) as i64
    } else {
        value as i64
    }
}

// ============================================================================
// Wrapping Arithmetic Helpers
// ============================================================================

/// Wrapping addition with truncation to bit width.
/// If signed=true, sign-extends the result.
#[inline(always)]
pub(super) fn wrapping_add(a: i64, b: i64, width: u8, signed: bool) -> i64 {
    let mask = type_mask(width);
    let result = (a as u64).wrapping_add(b as u64) & mask;
    if signed {
        sign_extend(result, width, mask)
    } else {
        result as i64
    }
}

/// Wrapping subtraction with truncation to bit width.
/// If signed=true, sign-extends the result.
#[inline(always)]
pub(super) fn wrapping_sub(a: i64, b: i64, width: u8, signed: bool) -> i64 {
    let mask = type_mask(width);
    let result = (a as u64).wrapping_sub(b as u64) & mask;
    if signed {
        sign_extend(result, width, mask)
    } else {
        result as i64
    }
}

/// Wrapping multiplication with truncation to bit width.
/// If signed=true, sign-extends the result.
#[inline(always)]
pub(super) fn wrapping_mul(a: i64, b: i64, width: u8, signed: bool) -> i64 {
    let mask = type_mask(width);
    let result = (a as u64).wrapping_mul(b as u64) & mask;
    if signed {
        sign_extend(result, width, mask)
    } else {
        result as i64
    }
}

/// Wrapping negation with truncation to bit width.
#[inline(always)]
pub(super) fn wrapping_neg(a: i64, width: u8, signed: bool) -> i64 {
    let mask = type_mask(width);
    if signed {
        // For signed, negate and truncate
        let result = (a as u64).wrapping_neg() & mask;
        // Sign extend if necessary
        let sign_bit = 1u64 << (width - 1);
        if result & sign_bit != 0 {
            (result | !mask) as i64
        } else {
            result as i64
        }
    } else {
        // Unsigned negation: -x mod 2^width = (2^width - x) mod 2^width
        ((0u64.wrapping_sub(a as u64)) & mask) as i64
    }
}

/// Wrapping division. Caller must reject `b == 0` (DivisionByZero) before
/// calling. Unlike non-wrapping `div`, the signed `T::MIN / -1` pair wraps to
/// `T::MIN` instead of trapping (modular semantics).
#[inline(always)]
pub(super) fn wrapping_div(a: i64, b: i64, width: u8, signed: bool) -> i64 {
    let mask = type_mask(width);
    if signed {
        let av = sign_extend((a as u64) & mask, width, mask);
        let bv = sign_extend((b as u64) & mask, width, mask);
        sign_extend((av.wrapping_div(bv) as u64) & mask, width, mask)
    } else {
        let av = (a as u64) & mask;
        let bv = (b as u64) & mask;
        (av.wrapping_div(bv) & mask) as i64
    }
}

/// Wrapping remainder. Caller must reject `b == 0`. The signed `T::MIN % -1`
/// pair wraps to `0` instead of trapping.
#[inline(always)]
pub(super) fn wrapping_rem(a: i64, b: i64, width: u8, signed: bool) -> i64 {
    let mask = type_mask(width);
    if signed {
        let av = sign_extend((a as u64) & mask, width, mask);
        let bv = sign_extend((b as u64) & mask, width, mask);
        sign_extend((av.wrapping_rem(bv) as u64) & mask, width, mask)
    } else {
        let av = (a as u64) & mask;
        let bv = (b as u64) & mask;
        (av.wrapping_rem(bv) & mask) as i64
    }
}

/// Wrapping absolute value. `T::MIN` wraps to `T::MIN` (its `|·|` is
/// unrepresentable). Unsigned values are already non-negative.
#[inline(always)]
pub(super) fn wrapping_abs(a: i64, width: u8, signed: bool) -> i64 {
    let mask = type_mask(width);
    if signed {
        let av = sign_extend((a as u64) & mask, width, mask);
        sign_extend((av.wrapping_abs() as u64) & mask, width, mask)
    } else {
        (a as u64 & mask) as i64
    }
}

/// Wrapping left shift with shift amount mod width.
/// If signed=true, sign-extends the result.
#[inline(always)]
pub(super) fn wrapping_shl(a: i64, b: u32, width: u8, signed: bool) -> i64 {
    let shift = b % (width as u32);
    let mask = type_mask(width);
    let result = ((a as u64) << shift) & mask;
    if signed {
        sign_extend(result, width, mask)
    } else {
        result as i64
    }
}

/// Wrapping right shift with shift amount mod width.
/// For signed types, performs arithmetic shift (sign-extends).
/// For unsigned types, performs logical shift (zero-extends).
#[inline(always)]
pub(super) fn wrapping_shr(a: i64, b: u32, width: u8, signed: bool) -> i64 {
    let shift = b % (width as u32);
    let mask = type_mask(width);

    if signed {
        // For signed, need to sign-extend before shift, then truncate
        let sign_bit = 1i64 << (width as i64 - 1);
        let val = a & (mask as i64);
        // Sign extend to full width if negative
        let extended = if val & sign_bit != 0 {
            val | !(mask as i64)
        } else {
            val
        };
        // Arithmetic shift right
        (extended >> shift) & (mask as i64)
    } else {
        // Unsigned: logical shift
        (((a as u64) & mask) >> shift) as i64
    }
}

// ============================================================================
// Saturating Arithmetic Helpers
// ============================================================================

/// Returns (min, max) bounds for a given bit width and signedness.
#[inline(always)]
pub(super) fn type_bounds(width: u8, signed: bool) -> (i64, i64) {
    if signed {
        match width {
            8 => (i8::MIN as i64, i8::MAX as i64),
            16 => (i16::MIN as i64, i16::MAX as i64),
            32 => (i32::MIN as i64, i32::MAX as i64),
            64 | 128 => (i64::MIN, i64::MAX),
            _ => (i64::MIN, i64::MAX),
        }
    } else {
        match width {
            8 => (0, u8::MAX as i64),
            16 => (0, u16::MAX as i64),
            32 => (0, u32::MAX as i64),
            64 | 128 => (0, i64::MAX), // Can't represent full u64 max in i64
            _ => (0, i64::MAX),
        }
    }
}

/// Saturating addition.
#[inline(always)]
pub(super) fn saturating_add(a: i64, b: i64, width: u8, signed: bool) -> i64 {
    let (min_val, max_val) = type_bounds(width, signed);

    if signed {
        // Check for signed overflow/underflow
        match a.checked_add(b) {
            Some(result) if result > max_val => max_val,
            Some(result) if result < min_val => min_val,
            Some(result) => result,
            None => {
                // Overflow occurred
                if b > 0 { max_val } else { min_val }
            }
        }
    } else {
        // Unsigned: treat as unsigned and saturate
        let au = a as u64;
        let bu = b as u64;
        match au.checked_add(bu) {
            Some(result) if result > max_val as u64 => max_val,
            Some(result) => result as i64,
            None => max_val,
        }
    }
}

/// Saturating subtraction.
#[inline(always)]
pub(super) fn saturating_sub(a: i64, b: i64, width: u8, signed: bool) -> i64 {
    let (min_val, max_val) = type_bounds(width, signed);

    if signed {
        match a.checked_sub(b) {
            Some(result) if result > max_val => max_val,
            Some(result) if result < min_val => min_val,
            Some(result) => result,
            None => {
                // Overflow occurred
                if b < 0 { max_val } else { min_val }
            }
        }
    } else {
        // Unsigned: saturate at 0
        let au = a as u64;
        let bu = b as u64;
        if bu > au { 0 } else { (au - bu) as i64 }
    }
}

/// Saturating signed negation.
///
/// `T::MIN` saturates to `T::MAX` (mathematically `-T::MIN = T::MAX + 1`
/// is unrepresentable in two's complement; saturate rather than wrap).
/// For unsigned T the operation is meaningless (negation produces a
/// negative value); we saturate to 0 to give callers a sensible
/// definite result.
#[inline(always)]
pub(super) fn saturating_neg(a: i64, width: u8, signed: bool) -> i64 {
    if !signed {
        // Unsigned: -x is meaningless; saturate at 0.
        return 0;
    }
    let (min_val, max_val) = type_bounds(width, true);
    if a == min_val {
        max_val
    } else {
        // Negation of any other value fits in width.
        -a
    }
}

/// Saturating signed absolute value.
///
/// `|T::MIN|` saturates to `T::MAX` (same overflow as `saturating_neg`).
/// For unsigned T the value is already non-negative, so identity.
#[inline(always)]
pub(super) fn saturating_abs(a: i64, width: u8, signed: bool) -> i64 {
    if !signed {
        return a;
    }
    let (min_val, max_val) = type_bounds(width, true);
    if a == min_val {
        max_val
    } else if a < 0 {
        -a
    } else {
        a
    }
}

/// Checked signed negation. Returns `Maybe<i64>` encoded as `(value, is_some)`.
/// Caller wraps this into a Maybe Value at dispatch time.
///
/// Returns `(0, false)` for `T::MIN` (the only value that overflows
/// negation in two's complement); `(- a, true)` for every other input.
/// For unsigned T, negation of non-zero is unrepresentable; only 0
/// returns `(0, true)`.
#[inline(always)]
pub(super) fn checked_neg(a: i64, width: u8, signed: bool) -> (i64, bool) {
    if !signed {
        if a == 0 { (0, true) } else { (0, false) }
    } else {
        let (min_val, _) = type_bounds(width, true);
        if a == min_val { (0, false) } else { (-a, true) }
    }
}

/// Checked signed absolute value. Returns `(value, is_some)` like
/// `checked_neg`.
///
/// Returns `(|a|, true)` for every value EXCEPT `T::MIN` (which
/// returns `(0, false)` because `|T::MIN|` is unrepresentable in
/// two's complement). For unsigned T the value is already
/// non-negative, so always returns `(a, true)`.
#[inline(always)]
pub(super) fn checked_abs(a: i64, width: u8, signed: bool) -> (i64, bool) {
    if !signed {
        return (a, true);
    }
    let (min_val, _) = type_bounds(width, true);
    if a == min_val {
        (0, false)
    } else if a < 0 {
        (-a, true)
    } else {
        (a, true)
    }
}

/// Saturating multiplication.
#[inline(always)]
pub(super) fn saturating_mul(a: i64, b: i64, width: u8, signed: bool) -> i64 {
    let (min_val, max_val) = type_bounds(width, signed);

    if signed {
        match a.checked_mul(b) {
            Some(result) if result > max_val => max_val,
            Some(result) if result < min_val => min_val,
            Some(result) => result,
            None => {
                // Overflow - determine direction
                if (a > 0 && b > 0) || (a < 0 && b < 0) {
                    max_val
                } else {
                    min_val
                }
            }
        }
    } else {
        let au = a as u64;
        let bu = b as u64;
        match au.checked_mul(bu) {
            Some(result) if result > max_val as u64 => max_val,
            Some(result) => result as i64,
            None => max_val,
        }
    }
}

// ============================================================================
// Operand reads
// ============================================================================

/// Sign-extend an inline 48-bit integer Value directly to `i64`.
///
/// PRECONDITION: `v.is_inline_int()` MUST be true. Equivalent to the inline arm
/// of `Value::as_i64` without boxed-int / boxed-i128 / type-dispatch checks.
#[inline(always)]
pub(super) fn inline_int_i64(v: crate::value::Value) -> i64 {
    debug_assert!(v.is_inline_int());
    ((v.to_bits() as i64) << 16) >> 16
}

/// A wider register must not alias a small index, length or capacity by
/// truncation. Keep representable values, including signed negative indices.
#[inline]
pub(super) fn exact_int(value: crate::value::Value) -> verum_common::Maybe<i64> {
    if value.is_inline_int() {
        return Some(inline_int_i64(value));
    }
    non_inline_int(value)
}

#[inline]
fn non_inline_int(value: crate::value::Value) -> verum_common::Maybe<i64> {
    if value.is_boxed_int() {
        return value.try_as_u64_bits().map(|bits| bits as i64);
    }
    if !value.is_boxed_i128() {
        return value.try_as_i64();
    }
    let bits = value.try_as_u128_bits()?;
    if value.boxed_i128_is_signed() {
        i64::try_from(bits as i128).ok()
    } else {
        i64::try_from(bits).ok()
    }
}

/// Fast-path `f64` extraction for normal IEEE floats without invoking
/// `Value::as_f64`'s unguarded `VERUM_TRACE_ASF64` environment lookup.
/// Falls back to `Value::as_f64()` for boxed NaNs and non-float operands,
/// preserving exact semantics and diagnostic tracing on type mismatches.
#[inline(always)]
pub(super) fn fast_as_f64(v: crate::value::Value) -> f64 {
    if v.is_float() && !v.is_nan_float() {
        f64::from_bits(v.to_bits())
    } else {
        v.as_f64()
    }
}

/// Arithmetic and ordering read the current referent, including a write made
/// by the preceding instruction. A register reference must still name a live
/// slot in the issuing lifetime. The shared reader owns the generation policy
/// and the distinct handling of projections, registered pointers and ThinRefs.
#[inline(always)]
pub(super) fn resolve_arith_value(
    state: &super::super::super::state::InterpreterState,
    val: crate::value::Value,
) -> crate::interpreter::InterpreterResult<crate::value::Value> {
    if val.is_inline_int() {
        return Ok(val);
    }
    super::cbgr_helpers::read_live_reference(state, val)
}

#[inline(always)]
pub(super) fn arith_operand(
    state: &super::super::super::state::InterpreterState,
    reg: crate::instruction::Reg,
) -> crate::interpreter::InterpreterResult<crate::value::Value> {
    resolve_arith_value(state, state.get_reg(reg))
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/arithmetic_references.rs"]
mod tests;
