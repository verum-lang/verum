//! Comparison operation handlers for VBC interpreter dispatch.

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::arith_helpers::{fast_as_f64, inline_int_i64, resolve_arith_value};
use super::bytecode_io::*;
use super::string_helpers::{deep_value_eq, extract_string, is_byte_slice_value};
use crate::instruction::{CompareOp, Reg};
use crate::types::StringId;
use crate::value::Value;

// ============================================================================
// Handler Implementations - Comparison Operations
// ============================================================================

pub(in super::super) fn handle_eqi(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let va = state.get_reg(a);
    let vb = state.get_reg(b);
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceEqRuntime) {
        eprintln!(
            "[eqi-entry] va.is_ptr={} vb.is_ptr={} va.bits=0x{:x} vb.bits=0x{:x}",
            va.is_ptr(), vb.is_ptr(), va.to_bits(), vb.to_bits(),
        );
    }
    if (va.is_inline_int() && vb.is_inline_int())
        || (va.is_small_string() && vb.is_small_string())
        || (va.is_bool() && vb.is_bool())
    {
        state.set_reg(dst, Value::from_bool(va.to_bits() == vb.to_bits()));
        return Ok(DispatchResult::Continue);
    }
    if va.is_int() && vb.is_int() && !va.is_boxed_i128() && !vb.is_boxed_i128() {
        state.set_reg(dst, Value::from_bool(va.as_i64() == vb.as_i64()));
        return Ok(DispatchResult::Continue);
    }
    let result = deep_value_eq(&va, &vb, state)?;
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_nei(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let va = state.get_reg(a);
    let vb = state.get_reg(b);
    if (va.is_inline_int() && vb.is_inline_int())
        || (va.is_small_string() && vb.is_small_string())
        || (va.is_bool() && vb.is_bool())
    {
        state.set_reg(dst, Value::from_bool(va.to_bits() != vb.to_bits()));
        return Ok(DispatchResult::Continue);
    }
    if va.is_int() && vb.is_int() && !va.is_boxed_i128() && !vb.is_boxed_i128() {
        state.set_reg(dst, Value::from_bool(va.as_i64() != vb.as_i64()));
        return Ok(DispatchResult::Continue);
    }
    let result = !deep_value_eq(&va, &vb, state)?;
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

/// T0272: true when either operand is a boxed Int128/UInt128, so the ordering
/// must be decided at full 128-bit width rather than through the truncating
/// `as_integer_compatible` (i64) window.
#[inline]
fn is_i128_cmp(a: Value, b: Value) -> bool {
    a.is_boxed_i128() || b.is_boxed_i128()
}

/// Full-width ordering of two operands, at least one a boxed 128-bit integer.
/// Signedness comes from the boxed operand's flag: a signed `Int128` compares
/// as `i128`, an unsigned `UInt128` as `u128`. A narrower operand widens with
/// sign extension via `as_i128_raw`.
#[inline]
fn i128_ordering(a: Value, b: Value) -> std::cmp::Ordering {
    let ra = a.as_i128_raw();
    let rb = b.as_i128_raw();
    let signed = if a.is_boxed_i128() {
        a.boxed_i128_is_signed()
    } else if b.is_boxed_i128() {
        b.boxed_i128_is_signed()
    } else {
        true
    };
    if signed {
        (ra as i128).cmp(&(rb as i128))
    } else {
        ra.cmp(&rb)
    }
}

pub(in super::super) fn handle_lti(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if let Some(value) = super::scalar_run::binary(crate::instruction::Opcode::LtI, raw_a, raw_b) {
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    let result = if is_i128_cmp(va, vb) {
        i128_ordering(va, vb) == std::cmp::Ordering::Less
    } else {
        va.as_integer_compatible() < vb.as_integer_compatible()
    };
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_lei(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if let Some(value) = super::scalar_run::binary(crate::instruction::Opcode::LeI, raw_a, raw_b) {
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    let result = if is_i128_cmp(va, vb) {
        i128_ordering(va, vb) != std::cmp::Ordering::Greater
    } else {
        va.as_integer_compatible() <= vb.as_integer_compatible()
    };
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_gti(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if let Some(value) = super::scalar_run::binary(crate::instruction::Opcode::GtI, raw_a, raw_b) {
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    let result = if is_i128_cmp(va, vb) {
        i128_ordering(va, vb) == std::cmp::Ordering::Greater
    } else {
        va.as_integer_compatible() > vb.as_integer_compatible()
    };
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_gei(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let raw_a = state.get_reg(a);
    let raw_b = state.get_reg(b);
    if let Some(value) = super::scalar_run::binary(crate::instruction::Opcode::GeI, raw_a, raw_b) {
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }
    let va = resolve_arith_value(state, raw_a)?;
    let vb = resolve_arith_value(state, raw_b)?;
    let result = if is_i128_cmp(va, vb) {
        i128_ordering(va, vb) != std::cmp::Ordering::Less
    } else {
        va.as_integer_compatible() >= vb.as_integer_compatible()
    };
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Native 1-Byte DispatchStatus Hot Handlers (T6604)
// ============================================================================

use super::super::return_channel::DispatchStatus;

pub(in super::super) fn handle_eqi_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if !crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceEqRuntime)
        && let Some((dst, a, b)) = read_reg3_fast(state)
    {
        let va = state.get_reg(a);
        let vb = state.get_reg(b);
        if (va.is_inline_int() && vb.is_inline_int())
            || (va.is_small_string() && vb.is_small_string())
            || (va.is_bool() && vb.is_bool())
        {
            state.set_reg(dst, Value::from_bool(va.to_bits() == vb.to_bits()));
            return DispatchStatus::Continue;
        }
        if va.is_int() && vb.is_int() && !va.is_boxed_i128() && !vb.is_boxed_i128() {
            state.set_reg(dst, Value::from_bool(va.as_i64() == vb.as_i64()));
            return DispatchStatus::Continue;
        }
        let prev = state.pc().wrapping_sub(3);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_eqi(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_nei_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, a, b)) = read_reg3_fast(state) {
        let va = state.get_reg(a);
        let vb = state.get_reg(b);
        if (va.is_inline_int() && vb.is_inline_int())
            || (va.is_small_string() && vb.is_small_string())
            || (va.is_bool() && vb.is_bool())
        {
            state.set_reg(dst, Value::from_bool(va.to_bits() != vb.to_bits()));
            return DispatchStatus::Continue;
        }
        if va.is_int() && vb.is_int() && !va.is_boxed_i128() && !vb.is_boxed_i128() {
            state.set_reg(dst, Value::from_bool(va.as_i64() != vb.as_i64()));
            return DispatchStatus::Continue;
        }
        let prev = state.pc().wrapping_sub(3);
        state.call_stack.set_pc(prev);
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_nei(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

macro_rules! define_narrow_int_cmp_op {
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

define_narrow_int_cmp_op!(handle_lti_narrow, handle_lti, crate::instruction::Opcode::LtI);
define_narrow_int_cmp_op!(handle_lei_narrow, handle_lei, crate::instruction::Opcode::LeI);
define_narrow_int_cmp_op!(handle_gti_narrow, handle_gti, crate::instruction::Opcode::GtI);
define_narrow_int_cmp_op!(handle_gei_narrow, handle_gei, crate::instruction::Opcode::GeI);

/// Only the numeric predicate. Each caller obtains its operands under
/// the corresponding wire rules for ordering or equality.
#[inline(always)]
pub(super) fn compare_float(op: CompareOp, a: f64, b: f64) -> bool {
    match op {
        CompareOp::Eq => a == b,
        CompareOp::Ne => a != b,
        CompareOp::Lt => a < b,
        CompareOp::Le => a <= b,
        CompareOp::Gt => a > b,
        CompareOp::Ge => a >= b,
    }
}

pub(in super::super) fn handle_eqf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let result = compare_float(
        CompareOp::Eq,
        fast_as_f64(state.get_reg(a)),
        fast_as_f64(state.get_reg(b)),
    );
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_nef(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let result = compare_float(
        CompareOp::Ne,
        fast_as_f64(state.get_reg(a)),
        fast_as_f64(state.get_reg(b)),
    );
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

/// Resolve both operands before publishing the result, even when the
/// destination aliases the right-hand reference.
#[inline]
fn float_ordering_operands(
    state: &InterpreterState,
    a: Value,
    b: Value,
) -> InterpreterResult<(f64, f64)> {
    if a.is_float() && b.is_float() {
        return Ok((fast_as_f64(a), fast_as_f64(b)));
    }
    Ok((
        fast_as_f64(resolve_arith_value(state, a)?),
        fast_as_f64(resolve_arith_value(state, b)?),
    ))
}

pub(in super::super) fn handle_ltf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let (av, bv) = float_ordering_operands(state, state.get_reg(a), state.get_reg(b))?;
    state.set_reg(dst, Value::from_bool(compare_float(CompareOp::Lt, av, bv)));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_lef(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let (av, bv) = float_ordering_operands(state, state.get_reg(a), state.get_reg(b))?;
    state.set_reg(dst, Value::from_bool(compare_float(CompareOp::Le, av, bv)));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_gtf(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let (av, bv) = float_ordering_operands(state, state.get_reg(a), state.get_reg(b))?;
    state.set_reg(dst, Value::from_bool(compare_float(CompareOp::Gt, av, bv)));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_gef(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (dst, a, b) = read_reg3(state)?;
    let (av, bv) = float_ordering_operands(state, state.get_reg(a), state.get_reg(b))?;
    state.set_reg(dst, Value::from_bool(compare_float(CompareOp::Ge, av, bv)));
    Ok(DispatchResult::Continue)
}

macro_rules! define_narrow_float_cmp_op {
    ($narrow:ident, $legacy:ident, $cmp:expr) => {
        pub(in super::super) fn $narrow(state: &mut InterpreterState) -> DispatchStatus {
            if let Some((dst, a, b)) = read_reg3_fast(state) {
                let va = state.get_reg(a);
                let vb = state.get_reg(b);
                if va.is_float() && vb.is_float() {
                    let result = compare_float($cmp, fast_as_f64(va), fast_as_f64(vb));
                    state.set_reg(dst, Value::from_bool(result));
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

define_narrow_float_cmp_op!(handle_eqf_narrow, handle_eqf, CompareOp::Eq);
define_narrow_float_cmp_op!(handle_nef_narrow, handle_nef, CompareOp::Ne);
define_narrow_float_cmp_op!(handle_ltf_narrow, handle_ltf, CompareOp::Lt);
define_narrow_float_cmp_op!(handle_lef_narrow, handle_lef, CompareOp::Le);
define_narrow_float_cmp_op!(handle_gtf_narrow, handle_gtf, CompareOp::Gt);
define_narrow_float_cmp_op!(handle_gef_narrow, handle_gef, CompareOp::Ge);

/// EqG (0x3C) - Generic equality via Eq protocol.
///
/// Encoding: opcode + dst:reg + a:reg + b:reg + protocol_id:varint
/// Effect: Sets `dst` to true if `a` equals `b` using deep structural comparison.
///
/// Supports:
/// - Primitive types (int, float, bool, unit, nil)
/// - Strings (both small strings and heap strings)
/// - Variants (Maybe<T>, Result<T,E>, etc.) with recursive payload comparison
pub(in super::super) fn handle_eqg(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let a = read_reg(state)?;
    let b = read_reg(state)?;
    let protocol_id = read_varint(state)? as u32;

    // BOTH OPERANDS ARE RESOLVED FIRST (T1491). A register-ref (`&x` on
    // a local) and a heap-interior pointer (`Maybe.Some(ref l)`) are
    // reference ENCODINGS, not the values being compared, and the
    // type-name probe below reads its operand's bytes as an
    // `ObjectHeader` — on a payload slot that fabricates a type and
    // dispatches somebody else's `eq`. See
    // `cbgr_helpers::resolve_comparison_operand` for the measurement.
    let va = super::cbgr_helpers::resolve_comparison_operand(state, state.get_reg(a))?;
    let vb = super::cbgr_helpers::resolve_comparison_operand(state, state.get_reg(b))?;

    // Remember the operands for a failing `Assert` further down the
    // block (see `InterpreterState::last_generic_eq`). Recorded HERE, at
    // the single entry point, because this handler has a dozen exits —
    // protocol dispatch, byte-slice fast path, deep compare — and the
    // values are the same at all of them.
    state.last_generic_eq = Some((dst, va, vb, state.pc()));

    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceEqRuntime) {
        eprintln!(
            "[eqg-entry] protocol_id={} va.is_ptr={} vb.is_ptr={} va.bits=0x{:x} vb.bits=0x{:x}",
            protocol_id, va.is_ptr(), vb.is_ptr(), va.to_bits(), vb.to_bits(),
        );
    }

    // A byte-slice operand — a BYTE_SLICE byte-view object
    // (`Text.as_bytes()`, ARCH-P5) or a byte/raw-element slice FatRef
    // (reserved != 0, generic `slice_from_raw_parts` output) — has no
    // nominal `.eq`: its equality is purely structural over byte
    // ranges. Route straight to the byte-slice-aware `deep_value_eq`
    // (#20), bypassing the type-name dispatch below, which would
    // otherwise resolve the OTHER operand's runtime type (e.g. the
    // `U8` const-bytes object from `b"..."`) and dispatch that type's
    // `.eq` — the reason `subtype.as_bytes() == b"*"`
    // (select_best_media wildcard) was always false.
    if is_byte_slice_value(&va)
        || is_byte_slice_value(&vb)
        || (va.is_fat_ref() && va.as_fat_ref().reserved != 0)
        || (vb.is_fat_ref() && vb.as_fat_ref().reserved != 0)
    {
        let result = deep_value_eq(&va, &vb, state)?;
        state.set_reg(dst, Value::from_bool(result));
        return Ok(DispatchResult::Continue);
    }

    // **Eq dispatch chain** (most-specific → most-general):
    //
    // (1) **protocol_id != 0** — codegen knew the static type at the
    //     callsite and encoded `<TypeName>.eq` directly.  Fast path.
    //
    // (2) **protocol_id == 0** with a heap receiver — codegen lost the
    //     static type (typical inside a `<T: Eq>`-blanket impl body
    //     like `<T: Eq> Eq for Maybe<T> { fn eq(&self, other) { match
    //     (self,other) { (Some(a),Some(b)) => a == b, ... } } }`).  At
    //     codegen time T is generic so the `a == b` emits
    //     CmpG{protocol_id=0}; at runtime `a` and `b` carry a concrete
    //     TypeId in their ObjectHeader.  Read it, look up the type's
    //     name from `state.module.types`, and dispatch through
    //     `<RuntimeType>.eq` so user-defined Eq impls (e.g. OSError.eq
    //     which compares only `code`, ignoring `message`) are honoured
    //     instead of the structural fallback below.
    //
    // (3) **Fallback** — `deep_value_eq` (recursive structural).  Used
    //     for primitives, strings, variants without user Eq, and any
    //     type whose runtime TypeId has no Eq impl in the module.
    //
    // This chain closes the entire "blanket-impl<T: Eq> on a record T
    // calls deep_value_eq because static T is generic" class — every
    // `Maybe<RecordType>.eq` / `Result<RecordType, _>.eq` /
    // `List<RecordType>.eq` / user-blanket-impl-Eq site now honours
    // the concrete type's `eq` semantics, not the field-by-field
    // structural form.  Mirrors the architectural rule pinned for
    // Display dispatch (task #9/#10): the runtime must dispatch
    // through the concrete TypeId when the static path lost the type.
    let resolved_type_name = if protocol_id > 0 {
        Some(StringId(protocol_id - 1))
    } else {
        // Fall-back inspection of the receiver's runtime TypeId.
        // Only heap-allocated values carry an ObjectHeader → TypeId.
        // We probe `va` first; if it is a primitive or carries an
        // unknown TypeId we fall through to `deep_value_eq` below.
        runtime_type_name_for_eq(&va, state)
            .or_else(|| runtime_type_name_for_eq(&vb, state))
    };

    if let Some(type_name) = resolved_type_name {
        if let Some(func_id) = state.equality_targets.lookup(&state.module, type_name)
            && let Some(func) = state.module.get_function(func_id)
        {
            let reg_count = func.register_count;
            let return_pc = state.pc();

            let new_base = state
                .call_stack
                .push_frame(func_id, reg_count, return_pc, dst)?;
            state.registers.push_frame(reg_count);

            // arg0 = self (va), arg1 = other (vb)
            state.registers.set(new_base, Reg(0), va);
            state.registers.set(new_base, Reg(1), vb);

            state.set_pc(0);
            state.record_call();
            return Ok(DispatchResult::Continue);
        }
        // Fall through to structural comparison if function not found
    }

    // Default: use recursive deep structural equality comparison
    let result = deep_value_eq(&va, &vb, state)?;
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

/// Read the runtime TypeId from a heap-allocated `Value`'s ObjectHeader
/// and resolve it to the declared type name via `state.module.types`.
/// Returns `None` for primitives (NaN-boxed ints, bools, floats,
/// pointers without a valid header) and for TypeIds that aren't
/// registered in the module's type table.
///
/// Used by `handle_eqg`'s protocol_id-0 fallback to dispatch through
/// `<RuntimeType>.eq` when the codegen-side type was lost (typical
/// inside `<T: Eq>` blanket-impl bodies — see the dispatch-chain
/// comment in `handle_eqg`).
fn runtime_type_name_for_eq(v: &Value, state: &InterpreterState) -> Option<StringId> {
    // ONE authority: `object_dispatch::runtime_type_for_dispatch` owns
    // the header-probe guards (raw-slice FatRef, BYTE_SLICE views,
    // `ref_or_stub` stubbing). The guards' rationale lives there; this
    // wrapper only keeps the Eq-specific trace hook.
    let resolved = super::object_dispatch::runtime_type_for_dispatch(v, state);
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceEqRuntime) {
        match &resolved {
            Some((raw_id, name)) => eprintln!(
                "[eq-runtime] raw_id={} (0x{:x}) name={} is_synthetic={} is_maybe={} is_result={}",
                raw_id,
                raw_id,
                state.module.get_string(*name).unwrap_or_default(),
                verum_common::layout::is_synthetic_variant_type_id(*raw_id),
                *raw_id == crate::types::TypeId::MAYBE.0,
                *raw_id == crate::types::TypeId::RESULT.0,
            ),
            None => eprintln!("[eq-runtime] unresolved (guarded or headerless)"),
        }
    }
    resolved.map(|(_, name)| name)
}

/// CmpG (0x4D) - Generic comparison via Ord protocol.
///
/// Encoding: opcode + dst:reg + a:reg + b:reg + protocol_id:varint
/// Effect: Sets `dst` to ordering value (-1 for Less, 0 for Equal, 1 for Greater).
///
/// Supports:
/// - Primitive types (int, float)
/// - Strings (lexicographic comparison)
/// - Complex types via deep comparison
pub(in super::super) fn handle_cmpg(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let a = read_reg(state)?;
    let b = read_reg(state)?;
    // Read protocol_id (future: call protocol method)
    let _protocol_id = read_varint(state)? as u32;

    // Same resolution as `handle_eqg` (T1491) — `<` over a `ref`
    // binding or a `&local` is the identical question, and an
    // unresolved operand here reads a reference encoding as an
    // integer-like value.
    let va = super::cbgr_helpers::resolve_comparison_operand(state, state.get_reg(a))?;
    let vb = super::cbgr_helpers::resolve_comparison_operand(state, state.get_reg(b))?;

    // Determine ordering based on value types
    // Bool values are treated as integers (false=0, true=1) for comparison
    let va_is_int_like = va.is_int() || va.is_bool();
    let vb_is_int_like = vb.is_int() || vb.is_bool();
    let ordering: i64 = if va_is_int_like && vb_is_int_like {
        let ia = if va.is_bool() {
            va.as_bool() as i64
        } else {
            va.as_i64()
        };
        let ib = if vb.is_bool() {
            vb.as_bool() as i64
        } else {
            vb.as_i64()
        };
        if ia < ib {
            -1
        } else if ia > ib {
            1
        } else {
            0
        }
    } else if va.is_float() && vb.is_float() {
        let fa = va.as_f64();
        let fb = vb.as_f64();
        // Handle NaN: NaN is not equal to anything, not less or greater
        if fa.is_nan() || fb.is_nan() {
            // NaN comparisons return 0 (undefined ordering)
            0
        } else if fa < fb {
            -1
        } else if fa > fb {
            1
        } else {
            0
        }
    } else if va.is_small_string() || vb.is_small_string() || (va.is_ptr() && vb.is_ptr()) {
        // Borrow both live Text values for the duration of this read.
        // Byte views and malformed UTF-8 retain the original rendered order.
        // A denied read must propagate before fallback or publication.
        let order = super::text_storage::with_direct_utf8(state, va, vb, str::cmp)?
            .unwrap_or_else(|| extract_string(&va, state).cmp(&extract_string(&vb, state)));
        match order {
            std::cmp::Ordering::Less => -1,
            std::cmp::Ordering::Greater => 1,
            std::cmp::Ordering::Equal => 0,
        }
    } else {
        // Fallback: compare raw bits
        let bits_a = va.to_bits();
        let bits_b = vb.to_bits();
        if bits_a < bits_b {
            -1
        } else if bits_a > bits_b {
            1
        } else {
            0
        }
    };

    state.set_reg(dst, Value::from_i64(ordering));
    Ok(DispatchResult::Continue)
}

/// EqRef (0x3E) - Reference equality (pointer comparison).
///
/// Encoding: opcode + dst:reg + a:reg + b:reg
/// Effect: Sets `dst` to true if `a` and `b` point to the same memory location.
///
/// This compares raw pointer values, not the content they point to.
/// For content comparison, use EqG instead.
pub(in super::super) fn handle_eqref(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let a = read_reg(state)?;
    let b = read_reg(state)?;

    let va = state.get_reg(a);
    let vb = state.get_reg(b);

    // Compare raw bit representations (pointer equality)
    let result = va.to_bits() == vb.to_bits();
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

/// CmpExtended (0x4F) - Extended comparison operations (unsigned comparisons).
///
/// Encoding: opcode(0x4F) + sub_op:u8 + dst:reg + a:reg + b:reg
/// Sub-opcodes:
/// - 0x00: LtU (unsigned less-than)
/// - 0x01: LeU (unsigned less-or-equal)
/// - 0x02: GtU (unsigned greater-than)
/// - 0x03: GeU (unsigned greater-or-equal)
///
/// Operands are interpreted as u64 for comparison purposes.
pub(in super::super) fn handle_cmp_extended(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let sub_op_byte = read_u8(state)?;
    let (dst, a, b) = read_reg3(state)?;

    // 128-bit arm (T0272): a UInt128 comparison decodes both operands at full
    // width and compares as u128 (this IS the unsigned opcode). Pre-fix the
    // `as_i64 as u64` narrowing made `UInt128::MAX < 1` read as `0xFFFF… < 1`.
    let vao = state.get_reg(a);
    let vbo = state.get_reg(b);
    let (va, vb) = if vao.is_inline_int() && vbo.is_inline_int() {
        (inline_int_i64(vao) as u64, inline_int_i64(vbo) as u64)
    } else if vao.is_boxed_i128() || vbo.is_boxed_i128() {
        let ua = vao.as_i128_raw();
        let ub = vbo.as_i128_raw();
        let result = match sub_op_byte {
            0x00 => ua < ub,
            0x01 => ua <= ub,
            0x02 => ua > ub,
            0x03 => ua >= ub,
            _ => {
                return Err(InterpreterError::NotImplemented {
                    feature: "CmpExtended unknown sub-opcode",
                    opcode: Some(crate::instruction::Opcode::CmpExtended),
                });
            }
        };
        state.set_reg(dst, Value::from_bool(result));
        return Ok(DispatchResult::Continue);
    } else {
        (vao.as_integer_compatible() as u64, vbo.as_integer_compatible() as u64)
    };

    let result = match sub_op_byte {
        0x00 => va < vb,  // LtU
        0x01 => va <= vb, // LeU
        0x02 => va > vb,  // GtU
        0x03 => va >= vb, // GeU
        _ => {
            return Err(InterpreterError::NotImplemented {
                feature: "CmpExtended unknown sub-opcode",
                opcode: Some(crate::instruction::Opcode::CmpExtended),
            });
        }
    };

    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

// ============================================================================
// T0220 — unsigned/signed extraction coherence
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::FunctionId;
    use crate::module::{FunctionDescriptor, VbcModule};
    use std::sync::Arc;

    const REGS: u16 = 8;

    /// A state whose current frame's bytecode IS `operands`, so the handler
    /// decodes those bytes off the real instruction stream.
    fn state_over_operands(operands: &[u8]) -> InterpreterState {
        let mut module = VbcModule::new("t0220_cmp_extraction".to_string());
        let offset = module.append_bytecode(operands);
        let name = module.intern_string("t0220_probe");
        let desc = FunctionDescriptor {
            id: FunctionId(0),
            name,
            bytecode_offset: offset,
            bytecode_length: operands.len() as u32,
            register_count: REGS,
            ..FunctionDescriptor::default()
        };
        module.add_function(desc);

        let mut state = InterpreterState::new(Arc::new(module));
        state.registers.push_frame(REGS);
        state
            .call_stack
            .push_frame(FunctionId(0), REGS, 0, crate::instruction::Reg(0))
            .expect("frame");
        state.set_pc(0);
        state
    }

    /// **The crash this closes.**  An unsigned comparison whose operand is not
    /// integer-tagged used to reach `as_i64`, whose `debug_assert!(is_int())`
    /// aborted the interpreter — one nil-returning intrinsic took a whole test
    /// batch down with "Expected int, got Some(0)".  The signed orderings had
    /// always handled the same operand totally via `as_integer_compatible`;
    /// the unsigned arm now uses that one authority too.
    ///
    /// Pre-fix this test PANICS rather than fails.
    #[test]
    fn unsigned_compare_of_a_non_integer_operand_does_not_abort() {
        // CmpExtended: [sub_op=0x03 GeU][dst=3][a=1][b=2]
        let mut state = state_over_operands(&[0x03, 3, 1, 2]);
        state.set_reg(crate::instruction::Reg(1), Value::nil());
        state.set_reg(crate::instruction::Reg(2), Value::from_i64(0));

        handle_cmp_extended(&mut state).expect("unsigned compare must not abort");
        // nil carries a zero payload, so `nil >= 0` is true — the same verdict
        // the signed `Ge` handler has always produced for this operand pair.
        assert!(state.get_reg(crate::instruction::Reg(3)).as_bool());
    }

    /// The unsigned arm and the signed arm must agree on how an operand is
    /// read.  Two extraction policies for one operand class is what let a
    /// defect pass vacuously through `Ge` while aborting on `GeU`.
    #[test]
    fn unsigned_and_signed_orderings_read_operands_the_same_way() {
        for v in [Value::nil(), Value::unit(), Value::from_bool(true)] {
            let mut state = state_over_operands(&[0x03, 3, 1, 2]);
            state.set_reg(crate::instruction::Reg(1), v);
            state.set_reg(crate::instruction::Reg(2), Value::from_i64(0));
            handle_cmp_extended(&mut state).expect("no abort");
            let unsigned = state.get_reg(crate::instruction::Reg(3)).as_bool();

            let signed = v.as_integer_compatible() >= 0_i64;
            assert_eq!(
                unsigned, signed,
                "GeU and Ge disagree on operand {v:?}",
            );
        }
    }
}
