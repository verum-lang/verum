//! Generic Extended (`Opcode::Extended` = `0x1F`) opcode handler.
//!
//! Implements #167 Part A — the general-purpose extension-byte scheme.
//! The dispatcher reads a single sub-op byte, then routes to the
//! sub-op handler. Sub-op `0x00` is reserved as a forward-compat
//! anchor; encoders must never emit it, decoders accept-and-skip it.
//!
//! Future #167 Part B work (and any later first-class instruction
//! that doesn't fit an existing extension namespace) wires its
//! handler here.

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::bytecode_io::*;
use crate::instruction::{ExtendedSubOpcode, Opcode, Reg};
use crate::interpreter::transient;
use crate::types::{VariantDescriptor, VariantKind};
use crate::value::Value;
use verum_common::Maybe;

#[cfg(test)]
#[path = "../../../../tests/interpreter/layout_queries.rs"]
mod layout_queries;

/// Execute a proven private return through its immediate last read. Only
/// ordinary slot writes, one optional trivial drop, and the real frame exit
/// remain. Issuing the slot bits to an instruction or a caller is forbidden.
#[inline]
fn finish_transient(
    state: &mut InterpreterState,
    dst: Reg,
    window: transient::Committed,
) -> InterpreterResult<DispatchResult> {
    state.record_allocation();
    // Preserve even the bits left behind in the popped register window.
    // They name a vacant slot, never a live reference or heap object.
    let base = state.reg_base();
    state.registers.set(base, dst, window.bits);
    for &copy in &window.copies[..usize::from(window.count)] {
        state.registers.set(base, copy, window.bits);
    }
    if let Some(src) = window.retirement {
        super::cbgr::retire_register(&mut state.registers, base, src);
    }

    // Both frames are active, no recording, pending throw, suspension or
    // callback is possible. Preserve the context pop and slot generations.
    // The only reads before this slot is cleared are supplied below.
    let result = super::super::do_return(state, Value::unit())?;
    if !matches!(result, DispatchResult::Continue) {
        return Ok(result);
    }
    publish_projection(state, &window, None);
    Ok(DispatchResult::Continue)
}

/// Complete the same caller-side projection for physical and private frames.
#[inline]
pub(super) fn publish_projection(
    state: &mut InterpreterState,
    window: &transient::Committed,
    reads: Maybe<(
        &mut super::memory_collections::RepeatedReads,
        &mut super::scalar_run::TurnValues,
    )>,
) {
    let base = state.reg_base();
    if window
        .projection
        .is_none_or(|(out, _)| out != window.condition)
    {
        state.registers.set(
            base,
            window.condition,
            Value::from_bool(window.projection.is_none()),
        );
    }
    if let Some((out, value)) = window.projection {
        state.registers.set(base, out, value);
    }
    state.set_pc(window.end);
    state.global_instruction_count = window.due;
    if let Some(edge) = window.edge
        && let Some((_, value)) = window.projection
    {
        edge.resume(state, value, reads);
    }
}

/// Use the actual constructor site for validation, return-window proof,
/// materialization and retirement, including after a lowered cursor write.
pub(super) fn make_variant_typed(
    state: &mut InterpreterState,
    dst_reg: Reg,
    type_id: crate::types::TypeId,
    tag: u32,
    field_count: u32,
) -> InterpreterResult<DispatchResult> {
    make_variant_with(
        state,
        dst_reg,
        type_id,
        tag,
        field_count,
        InterpreterState::get_reg,
        |_, _| {},
    )
}

/// Read the payload from its producer. Publish the whole prefix before an
/// error or a real allocation, and only surviving definitions before a
/// committed private return. No user code runs between read and publish.
#[inline]
pub(super) fn make_variant_with(
    state: &mut InterpreterState,
    dst_reg: Reg,
    type_id: crate::types::TypeId,
    tag: u32,
    field_count: u32,
    read: impl FnOnce(&InterpreterState, Reg) -> Value,
    publish: impl FnOnce(&mut InterpreterState, Maybe<&transient::Committed>),
) -> InterpreterResult<DispatchResult> {
    if let Err(error) = validate_make_variant_typed(&state.module, type_id, tag, field_count) {
        publish(state, None);
        return Err(error);
    }
    let candidate = transient::prepare(state, dst_reg, type_id, tag, field_count, read);
    let window = candidate
        .as_ref()
        .and_then(|c| c.commit(state, super::super::POLL_MASK));
    let publish = if window.is_none()
        && let Some(candidate) = candidate.as_ref()
        && candidate.may_observe(state)
    {
        match finish_observers(state, dst_reg, candidate, publish) {
            Ok(result) => return result,
            Err(publish) => publish,
        }
    } else {
        publish
    };
    publish(state, window.as_ref());
    if let Some(window) = window {
        return finish_transient(state, dst_reg, window);
    }
    let object = super::pattern_matching::alloc_variant_into_with_type_id(
        state,
        dst_reg,
        tag,
        field_count,
        type_id,
    )?;
    #[cfg(feature = "heap_census")]
    {
        let after_make = state.pc();
        state.heap.variant_published(Some(&state.module), after_make, type_id, tag, field_count);
    }
    transient::produced(state, &object, candidate);
    Ok(DispatchResult::Continue)
}

/// Compute the expected payload-field count for a declared variant.
///
/// `MakeVariantTyped` Phase 3b validation cross-checks the bytecode
/// `field_count` operand against this:
///  - `Unit` → 0 (no payload),
///  - `Tuple` → `arity` (positional fields),
///  - `Record` → `fields.len()` (named fields).
///
/// Inlined in the dispatcher's hot path; the match is exhaustive so
/// the codegen folds it to a single load + cmov on most targets.
#[inline]
fn expected_field_count(variant: &VariantDescriptor) -> u32 {
    match variant.kind {
        VariantKind::Unit => 0,
        VariantKind::Tuple => variant.arity as u32,
        VariantKind::Record => variant.fields.len() as u32,
    }
}

/// Pure-function validation for `MakeVariantTyped` operands —
/// extracted so the dispatcher's hot path stays branch-light AND
/// the validator is unit-testable without bytecode-stream
/// construction.
///
/// Returns `Ok(())` on success. On failure the
/// `InterpreterError::LayoutMismatch` payload distinguishes the
/// three rejection classes via `reason`: "unknown type_id",
/// "unknown tag for type", "field_count mismatch".
///
/// Builtin-range type ids (`is_builtin()`, < 0x100) bypass this
/// validation: they're scalar primitives and never carry a
/// `variants` list — codegen never emits MakeVariantTyped for
/// builtin types, and bytecode that does so will be caught by
/// the unknown-type-id branch on the synthetic ids the legacy
/// `MakeVariant` path uses (`0x8000 + tag`, well above the
/// builtin range).
///
/// WELL-KNOWN SEMANTIC TYPES bypass it too (T1111), and the rule is
/// not new here — the module validator already states it, in
/// `validate.rs`:
///
/// ```text
///     Built-in primitives (<16) and well-known semantic types
///     (LIST/MAP/MAYBE/RESULT/etc., 512-1023) have implicit
///     interpreter-known layouts and are not required to live in the
///     per-module TypeDescriptor table — only user-defined types must
///     be in the table.
/// ```
///
/// This function asked only `is_builtin()`, so it applied a STRICTER
/// rule than the validator that decides what a well-formed module
/// contains, and rejected exactly the modules the validator accepts.
/// Measured 2026-09-03: every program that mounted anything real from
/// `core.mem` died at startup with
///
/// ```text
///     LayoutMismatch { type_id: TypeId(515), tag: 0,
///                      got_field_count: 0, reason: "unknown type_id" }
/// ```
///
/// 515 is `MAYBE`, and `tag 0 / 0 fields` is `Maybe.None` — built by
/// `core/mem/heap.vr:1380`, `static mut CURRENT_HEAP: Maybe<LocalHeap>
/// = Maybe.None;`. The whole memory subsystem — heap, capability,
/// segment, epoch — was unreachable from user code, while the same
/// `static mut SLOT: Maybe<Int> = Maybe.None;` in a user file worked,
/// because a fresh compile puts the descriptor in the table and an
/// archive-loaded module relies on the exemption this line withheld.
///
/// Two validators, one rule, and only one of them had it: the pair is
/// the oracle. Asking the same predicate the other one asks
/// (`is_semantic_type`) is the fix, not a new exemption.
#[inline]
pub(in super::super) fn validate_make_variant_typed(
    module: &crate::module::VbcModule,
    type_id: crate::types::TypeId,
    tag: u32,
    field_count: u32,
) -> Result<(), InterpreterError> {
    if type_id.is_builtin() || type_id.is_semantic_type() {
        return Ok(());
    }
    let desc = match module.get_type(type_id) {
        Some(d) => d,
        None => {
            return Err(InterpreterError::LayoutMismatch {
                type_id,
                tag,
                got_field_count: field_count,
                expected_field_count: None,
                reason: "unknown type_id",
            });
        }
    };
    let variant = match desc.variants.iter().find(|v| v.tag == tag) {
        Some(v) => v,
        None => {
            return Err(InterpreterError::LayoutMismatch {
                type_id,
                tag,
                got_field_count: field_count,
                expected_field_count: None,
                reason: "unknown tag for type",
            });
        }
    };
    let expected = expected_field_count(variant);
    if expected != field_count {
        return Err(InterpreterError::LayoutMismatch {
            type_id,
            tag,
            got_field_count: field_count,
            expected_field_count: Some(expected),
            reason: "field_count mismatch",
        });
    }
    Ok(())
}

mod float_math;

const MAX_INIT_ALLOC_BYTES: usize = 1 << 30;

fn init_memory(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let raw_zeroed = read_u8(state)?;
    let zeroed = match raw_zeroed {
        0 => false,
        1 => true,
        other => {
            return Err(InterpreterError::InvalidBytecode {
                pc: state.pc() as usize,
                message: format!("invalid InitMemory zeroed flag {other}"),
            });
        }
    };
    let ty = super::bytecode_io::read_type_ref(state)?;
    let ty = state.resolve_generic_witness(&ty)?;
    let layout = crate::type_layout::storage_init_layout(&state.module, &ty)
        .map_err(|message| InterpreterError::Panic { message: message.into() })?
        .ok_or_else(|| InterpreterError::Panic {
            message: "InitMemory requires a concrete type witness".into(),
        })?;
    let value = materialize_storage_init(state, &layout, zeroed, 0)?;
    state.set_reg(dst, value);
    Ok(DispatchResult::Continue)
}

fn materialize_storage_init(
    state: &mut InterpreterState,
    layout: &crate::type_layout::StorageInitLayout,
    zeroed: bool,
    depth: usize,
) -> InterpreterResult<crate::value::Value> {
    use super::super::super::heap::OBJECT_HEADER_SIZE;
    use crate::type_layout::{StorageInitLayout, ZeroScalar};
    use crate::types::TypeId;
    use crate::value::Value;

    if depth >= 64 {
        return Err(InterpreterError::Panic {
            message: "InitMemory layout nesting exceeds depth limit".into(),
        });
    }
    match layout {
        StorageInitLayout::Scalar(scalar) => Ok(match scalar {
            ZeroScalar::Unit => Value::unit(),
            ZeroScalar::Bool => Value::from_bool(false),
            ZeroScalar::Char => Value::from_char('\0'),
            ZeroScalar::Int | ZeroScalar::RawPtr => Value::from_i64(0),
            ZeroScalar::Int128 { signed } => Value::from_i128_raw_signed(0, *signed),
            ZeroScalar::Float => Value::from_f64(0.0),
        }),
        StorageInitLayout::PackedByteArray { length } => {
            let len = usize::try_from(*length).map_err(|_| InterpreterError::OutOfMemory {
                requested: usize::MAX,
                available: MAX_INIT_ALLOC_BYTES,
            })?;
            if len > MAX_INIT_ALLOC_BYTES {
                return Err(InterpreterError::OutOfMemory {
                    requested: len,
                    available: MAX_INIT_ALLOC_BYTES,
                });
            }
            let obj = state.heap.alloc_with_init(TypeId::U8, len, |buf| buf.fill(0))?;
            state.record_allocation();
            Ok(Value::from_ptr(obj.as_ptr() as *mut u8))
        }
        StorageInitLayout::PackedTypedArray { width, float, length } => {
            let len = usize::try_from(*length).map_err(|_| InterpreterError::OutOfMemory {
                requested: usize::MAX,
                available: MAX_INIT_ALLOC_BYTES,
            })?;
            let total_bytes = len.checked_mul(*width).ok_or(InterpreterError::OutOfMemory {
                requested: usize::MAX,
                available: MAX_INIT_ALLOC_BYTES,
            })?;
            if total_bytes > MAX_INIT_ALLOC_BYTES {
                return Err(InterpreterError::OutOfMemory {
                    requested: total_bytes,
                    available: MAX_INIT_ALLOC_BYTES,
                });
            }
            let type_id = if *float {
                match *width {
                    4 => TypeId::F32,
                    _ => TypeId::F64,
                }
            } else {
                match *width {
                    1 => TypeId::U8,
                    2 => TypeId::U16,
                    4 => TypeId::U32,
                    _ => TypeId::U64,
                }
            };
            let obj = state
                .heap
                .alloc_with_init(type_id, total_bytes, |buf| buf.fill(0))?;
            state.record_allocation();
            Ok(Value::from_ptr(obj.as_ptr() as *mut u8))
        }
        StorageInitLayout::SlotArray { element, length } => {
            let len = usize::try_from(*length).map_err(|_| InterpreterError::OutOfMemory {
                requested: usize::MAX,
                available: MAX_INIT_ALLOC_BYTES,
            })?;
            let slot_bytes = len
                .checked_mul(std::mem::size_of::<Value>())
                .ok_or(InterpreterError::OutOfMemory {
                    requested: usize::MAX,
                    available: MAX_INIT_ALLOC_BYTES,
                })?;
            if slot_bytes > MAX_INIT_ALLOC_BYTES {
                return Err(InterpreterError::OutOfMemory {
                    requested: slot_bytes,
                    available: MAX_INIT_ALLOC_BYTES,
                });
            }
            let cap = len.max(1);
            let backing = state.heap.alloc_array(TypeId::LIST, cap)?;
            state.record_allocation();
            let backing_data =
                unsafe { (backing.as_ptr() as *mut u8).add(OBJECT_HEADER_SIZE) as *mut Value };
            for i in 0..len {
                let elem_val = materialize_storage_init(state, element, zeroed, depth + 1)?;
                // SAFETY: `backing` holds `cap >= len` Value slots past OBJECT_HEADER_SIZE.
                unsafe {
                    *backing_data.add(i) = elem_val;
                }
            }
            let list = state
                .heap
                .alloc(TypeId::LIST, 3 * std::mem::size_of::<Value>())?;
            state.record_allocation();
            let data_ptr =
                unsafe { (list.as_ptr() as *mut u8).add(OBJECT_HEADER_SIZE) as *mut Value };
            // SAFETY: `list` holds 3 Value slots `[len, cap, backing_ptr]`.
            unsafe {
                *data_ptr = Value::from_i64(len as i64);
                *data_ptr.add(1) = Value::from_i64(cap as i64);
                *data_ptr.add(2) = Value::from_ptr(backing.as_ptr() as *mut u8);
            }
            Ok(Value::from_ptr(list.as_ptr() as *mut u8))
        }
        StorageInitLayout::Record { type_id, fields } => {
            let mut values = Vec::with_capacity(fields.len());
            for field in fields {
                values.push(materialize_storage_init(state, field, zeroed, depth + 1)?);
            }
            let size = fields.len().max(1) * std::mem::size_of::<Value>();
            let obj = state.heap.alloc_record_fields(*type_id, size)?;
            state.record_allocation();
            let base = obj.as_ptr() as *mut u8;
            let data_ptr = unsafe { base.add(OBJECT_HEADER_SIZE) as *mut Value };
            for (i, val) in values.into_iter().enumerate() {
                // SAFETY: `obj` holds `fields.len().max(1)` Value slots past OBJECT_HEADER_SIZE.
                unsafe {
                    *data_ptr.add(i) = val;
                }
            }
            Ok(Value::from_ptr(base))
        }
        StorageInitLayout::Tuple(elements) => {
            let mut values = Vec::with_capacity(elements.len());
            for element in elements {
                values.push(materialize_storage_init(state, element, zeroed, depth + 1)?);
            }
            let size = elements.len().max(1) * std::mem::size_of::<Value>();
            let obj = state.heap.alloc(TypeId::TUPLE, size)?;
            state.record_allocation();
            let base = obj.as_ptr() as *mut u8;
            let data_ptr = unsafe { base.add(OBJECT_HEADER_SIZE) as *mut Value };
            for (i, val) in values.into_iter().enumerate() {
                // SAFETY: `obj` holds `elements.len().max(1)` Value slots past OBJECT_HEADER_SIZE.
                unsafe {
                    *data_ptr.add(i) = val;
                }
            }
            Ok(Value::from_ptr(base))
        }
    }
}

fn bounded_integer(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    use crate::Value;
    use crate::instruction::BoundedIntegerOp;
    let invalid = |reason: &str| InterpreterError::InvalidOperand {
        message: reason.into(),
    };
    if state.module.header.version_minor < crate::format::BOUNDED_INTEGER_VERSION {
        return Err(invalid("bounded integer arithmetic requires VBC 2.147"));
    }
    let op = BoundedIntegerOp::from_byte(read_u8(state)?)
        .ok_or_else(|| invalid("invalid bounded integer operation"))?;
    let dst = read_reg(state)?;
    let a = read_reg(state)?;
    let b = read_reg(state)?;
    let ty = read_type_ref(state)?;
    let frame = state
        .call_stack
        .current()
        .ok_or_else(|| invalid("bounded integer operation outside a frame"))?;
    let function = state
        .module
        .get_function(frame.function)
        .ok_or_else(|| invalid("bounded integer operation without a function"))?;
    if [dst, a, b].iter().any(|reg| reg.0 >= frame.reg_count) {
        return Err(invalid("invalid bounded integer register"));
    }
    for input in [a, b] {
        crate::type_layout::check_integer_parameter(&state.module, function, input, &ty)
            .map_err(invalid)?;
    }
    let resolved = state.resolve_generic_witness(&ty)?;
    let (bits, signed) =
        crate::type_layout::bounded_integer_with(&resolved, |id| state.module.get_type(id))
            .map_err(invalid)?
            .ok_or_else(|| invalid("unresolved bounded integer witness"))?;
    let read = |reg| {
        state
            .get_reg(reg)
            .try_as_i64()
            .ok_or_else(|| invalid("bounded arithmetic received a non-integer value"))
    };
    let (a, b) = (read(a)?, read(b)?);
    // Use the exact Rust scalar operation at the VBC-declared width. In
    // particular UInt64 operands are unsigned even with the high bit set.
    macro_rules! evaluate {
        ($ty:ty) => {{
            let (x, y) = (a as $ty, b as $ty);
            match op {
                BoundedIntegerOp::CheckedAdd => x.checked_add(y),
                BoundedIntegerOp::CheckedSub => x.checked_sub(y),
                BoundedIntegerOp::CheckedMul => x.checked_mul(y),
                BoundedIntegerOp::SaturatingAdd => Some(x.saturating_add(y)),
                BoundedIntegerOp::SaturatingSub => Some(x.saturating_sub(y)),
                BoundedIntegerOp::SaturatingMul => Some(x.saturating_mul(y)),
            }
            .map(|value| Value::from_i64(value as i64))
        }};
    }
    let result = match (bits, signed) {
        (8, false) => evaluate!(u8),
        (8, true) => evaluate!(i8),
        (16, false) => evaluate!(u16),
        (16, true) => evaluate!(i16),
        (32, false) => evaluate!(u32),
        (32, true) => evaluate!(i32),
        (64, false) => evaluate!(u64),
        (64, true) => evaluate!(i64),
        _ => return Err(invalid("unsupported bounded integer width")),
    };
    if op.checked() {
        super::arith_extended::emit_maybe(state, dst, result)?;
    } else {
        state.set_reg(
            dst,
            result.ok_or_else(|| invalid("missing saturated result"))?,
        );
    }
    Ok(DispatchResult::Continue)
}
fn floating_operation(
    state: &mut InterpreterState,
    quotient: bool,
) -> InterpreterResult<DispatchResult> {
    use crate::Value;
    let invalid = |reason: &str| InterpreterError::InvalidOperand { message: reason.into() };
    if state.module.header.version_minor < crate::format::FLOAT_MATH_VERSION {
        return Err(invalid("typed floating operations require VBC 2.140"));
    }
    let dst = read_reg(state)?;
    let lhs = read_reg(state)?;
    let rhs = if quotient { Some(read_reg(state)?) } else { None };
    let ty = super::bytecode_io::read_type_ref(state)?;
    let frame = state.call_stack.current().ok_or_else(|| invalid("floating operation outside a frame"))?;
    let function = state.module.get_function(frame.function)
        .ok_or_else(|| invalid("floating operation without a function"))?;
    if dst.0 >= frame.reg_count { return Err(invalid("invalid floating result register")); }
    for input in [Some(lhs), rhs].into_iter().flatten() {
        if input.0 >= frame.reg_count { return Err(invalid("invalid floating operand register")); }
        crate::type_layout::check_float_parameter(&state.module, function, input, &ty).map_err(invalid)?;
    }
    let ty = state.resolve_generic_witness(&ty)?;
    let precision = crate::type_layout::float_math_width_with(&ty, |id| state.module.get_type(id))
        .map_err(invalid)?.ok_or_else(|| invalid("unresolved floating witness"))?;
    let round = |value: f64| if precision == crate::instruction::FloatWidth::F32 { f64::from(value as f32) } else { value };
    let read = |reg| state.get_reg(reg).try_as_f64().map(round)
        .ok_or_else(|| invalid("floating operation received a non-floating value"));
    let x = read(lhs)?;
    let value = if let Some(rhs) = rhs {
        let (r, q) = float_math::remquo(x, read(rhs)?);
        state.alloc_tuple(&[Value::from_f64(round(r)), Value::from_i64(q)])?
    } else {
        Value::from_f64(round(float_math::exp10(x)))
    };
    state.set_reg(dst, value);
    Ok(DispatchResult::Continue)
}

/// Read each declared scalar through its own VM carrier. Never copy a NaN
/// box as a raw integer, even when both declarations have width 64.
fn scalar_bitcast(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    use crate::{Value, type_layout::NumericRepresentation::{Float, Integer}};
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let source = super::bytecode_io::read_type_ref(state)?;
    let target = super::bytecode_io::read_type_ref(state)?;
    let source = state.resolve_generic_witness(&source)?;
    let target = state.resolve_generic_witness(&target)?;
    let invalid = |reason: &str| InterpreterError::InvalidOperand { message: reason.into() };
    let (source, target) = crate::type_layout::scalar_bitcast_with(
        &source, &target, |id| state.module.get_type(id),
    ).map_err(invalid)?.ok_or_else(|| invalid("bitcast requires both type witnesses"))?;
    let value = state.get_reg(src);
    let mismatch = || invalid("bitcast source does not match its declared scalar carrier");
    let raw = match source {
        Integer { bits: 128, .. } if value.is_boxed_i128() => value.as_i128_raw(),
        Integer { bits: 1..=64, .. } if !value.is_boxed_i128() =>
            u128::from(value.try_as_i64().ok_or_else(mismatch)? as u64),
        Float { bits: 32 } => u128::from(value.try_as_f32_bits().ok_or_else(mismatch)?),
        Float { bits: 64 } => u128::from(value.try_as_f64().ok_or_else(mismatch)?.to_bits()),
        _ => return Err(mismatch()),
    };
    let result = match target {
        Integer { bits: 128, signed } => Value::from_i128_raw_signed(raw, signed),
        Integer { bits: bits @ 1..=64, signed } => {
            let shift = 64 - bits;
            let high = (raw as u64) << shift;
            Value::from_i64(if signed { (high as i64) >> shift } else { (high >> shift) as i64 })
        }
        Float { bits: 32 } => Value::from_f32_bits(raw as u32),
        Float { bits: 64 } => super::super::exact_f64(raw as u64, "bitcast")?,
        _ => return Err(invalid("unsupported bitcast destination width")),
    };
    state.set_reg(dst, result);
    Ok(DispatchResult::Continue)
}

/// Dispatcher for `Opcode::Extended` (0x1F) — #167 Part A.
///
/// Format: `[0x1F] [sub_op:u8] [operands...]`. The sub-op byte
/// selects the extended-instruction kind from a 256-entry secondary
/// space. An unknown sub-op surfaces `InterpreterError::NotImplemented`
/// with `opcode = Some(Opcode::Extended)` so the caller can identify
/// the extension family.
pub(in super::super) fn handle_extended(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let sub_op_byte = read_u8(state)?;
    match ExtendedSubOpcode::from_byte(sub_op_byte) {
        Some(op @ (ExtendedSubOpcode::Trap | ExtendedSubOpcode::DebugTrap)) => {
            Err(InterpreterError::ControlTrap {
                operation: if op == ExtendedSubOpcode::Trap { "trap" } else { "debugtrap" },
                pc: state.pc() as usize,
            })
        }
        Some(ExtendedSubOpcode::Assume) => {
            let condition = read_reg(state)?;
            match state.get_reg(condition).try_as_bool() {
                Some(true) => Ok(DispatchResult::Continue),
                Some(false) => Err(InterpreterError::ControlTrap {
                    operation: "assume(false)",
                    pc: state.pc() as usize,
                }),
                None => Err(InterpreterError::InvalidBytecode {
                    pc: state.pc() as usize,
                    message: "assume requires Bool".into(),
                }),
            }
        }
        Some(ExtendedSubOpcode::PrefetchRead | ExtendedSubOpcode::PrefetchWrite) => {
            // A cache hint has no observable memory access. Consume both
            // operands and never dereference an untrusted guest address.
            let _address = read_reg(state)?;
            let locality = read_reg(state)?;
            if !state.get_reg(locality).try_as_i64().is_some_and(|n| u32::try_from(n).is_ok()) {
                return Err(InterpreterError::InvalidBytecode {
                    pc: state.pc() as usize,
                    message: "prefetch locality requires UInt32".into(),
                });
            }
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::PanicAt) => {
            let message = read_reg(state)?;
            let file = read_reg(state)?;
            let line = read_reg(state)?;
            let column = read_reg(state)?;
            super::panic_runtime::raise_at(state, message, file, line, column)
        }
        Some(ExtendedSubOpcode::CallClosureTyped) => {
            let dst = read_reg(state)?;
            let closure = read_reg(state)?;
            let start = read_reg(state)?;
            let count = read_u8(state)?;
            let signature = super::typed_calls::Operand::read(state, count)?;
            super::calls::call_closure(state, dst, closure, start, count, Some(signature))
        }
        Some(ExtendedSubOpcode::TakePanic) => {
            let message = read_reg(state)?;
            let file = read_reg(state)?;
            let line = read_reg(state)?;
            let column = read_reg(state)?;
            super::panic_runtime::take_panic(state, message, file, line, column)
        }
        Some(ExtendedSubOpcode::PanicValue) => {
            let source = read_reg(state)?;
            let value = super::cbgr_helpers::resolve_arg_value(state, state.get_reg(source))?;
            let message = super::string_helpers::extract_string(&value, state);
            Err(InterpreterError::Panic { message })
        }
        Some(ExtendedSubOpcode::WriteStderr) => {
            let source = read_reg(state)?;
            let value = super::cbgr_helpers::resolve_arg_value(state, state.get_reg(source))?;
            let text = super::string_helpers::extract_string(&value, state);
            state.write_stderr(&text);
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::SpawnWitnessed) => super::async_nursery::spawn(state, true),
        Some(ExtendedSubOpcode::NewClosureTyped) => super::calls::handle_new_closure_typed(state),
        Some(ExtendedSubOpcode::NewClosureWitnessed) => super::calls::handle_new_closure_witnessed(state),
        Some(ExtendedSubOpcode::Reserved) => {
            // Forward-compat anchor. Encoders MUST NOT emit this
            // sub-op; decoders accept it as a no-op so a future
            // extension that lands here can roll out without breaking
            // older interpreters.
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::TargetHasAtomic) => {
            let dst = read_reg(state)?;
            let ty = super::bytecode_io::read_type_ref(state)?;
            let ty = state.resolve_generic_witness(&ty)?;
            let target = state.config.target_capabilities.as_ref().ok_or_else(|| InterpreterError::Panic {
                message: "execution target capabilities were not supplied".into(),
            })?;
            let supported = target.has_atomic(&state.module, &ty).map_err(|error| InterpreterError::Panic { message: error.to_string() })?;
            state.set_reg(dst, crate::value::Value::from_bool(supported));
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::TargetHasFeature) => {
            let dst = read_reg(state)?;
            let operand = read_reg(state)?;
            let feature = state.read_text(state.get_reg(operand)).ok_or_else(|| InterpreterError::Panic {
                message: "target_has_feature requires Text".into(),
            })?;
            let target = state.config.target_capabilities.as_ref().ok_or_else(|| InterpreterError::Panic {
                message: "execution target capabilities were not supplied".into(),
            })?;
            let supported = target.has_feature(&feature);
            state.set_reg(dst, crate::value::Value::from_bool(supported));
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::TypeIdentity) => {
            let dst = read_reg(state)?;
            let ty = super::bytecode_io::read_type_ref(state)?;
            let ty = state.resolve_generic_witness(&ty)?;
            let id = state.module.type_identity(&ty)
                .map_err(|message| InterpreterError::Panic { message: message.into() })?;
            state.set_reg(dst, crate::value::Value::from_i64(id as i64));
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::TypeInspect) => {
            use crate::instruction::TypeInspection;
            let dst = read_reg(state)?;
            let raw = read_u8(state)?;
            let query = TypeInspection::from_byte(raw).ok_or_else(|| InterpreterError::InvalidBytecode {
                pc: state.pc() as usize,
                message: format!("invalid type inspection {raw}"),
            })?;
            let ty = super::bytecode_io::read_type_ref(state)?;
            let ty = state.resolve_generic_witness(&ty)?;
            let value = match query {
                TypeInspection::Name => {
                    let name = crate::type_information::name(&state.module, &ty)
                        .map_err(|message| InterpreterError::Panic { message: message.into() })?;
                    super::string_helpers::alloc_string_value(state, &name)?
                }
                TypeInspection::NeedsDrop => {
                    let needs_drop = crate::type_information::needs_drop(&state.module, &ty)
                        .map_err(|message| InterpreterError::Panic { message: message.into() })?;
                    crate::value::Value::from_bool(needs_drop)
                }
                TypeInspection::Min | TypeInspection::Max => {
                    let machine = state.config.target_capabilities.as_deref()
                        .map_or(&crate::target_layout::TargetLayout::VBC, |facts| &facts.layout);
                    let bound = crate::type_information::numeric_bound(
                        &state.module, &ty, query == TypeInspection::Max, machine,
                    ).map_err(|message| InterpreterError::Panic { message: message.into() })?;
                    match bound {
                        crate::type_layout::NumericBound::Integer { raw, bits, signed } if bits > 64 =>
                            crate::value::Value::from_i128_raw_signed(raw, signed),
                        crate::type_layout::NumericBound::Integer { raw, .. } => crate::value::Value::from_i64(raw as i64),
                        crate::type_layout::NumericBound::Float { value, .. } => crate::value::Value::from_f64(value),
                    }
                }
            };
            state.set_reg(dst, value);
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::TypeResource) => {
            let dst = read_reg(state)?;
            let ty = super::bytecode_io::read_type_ref(state)?;
            let ty = state.resolve_generic_witness(&ty)?;
            let mode = state.module.resource_discipline(&ty);
            state.set_reg(dst, crate::value::Value::from_i64(mode as u8 as i64));
            Ok(DispatchResult::Continue)
        }
        Some(binding @ (ExtendedSubOpcode::BindMethodReceiver | ExtendedSubOpcode::BindProtocolReceiver)) => {
            super::method_dispatch::handle_bound_method(state, binding == ExtendedSubOpcode::BindProtocolReceiver)
        }
        Some(ExtendedSubOpcode::ProvideContextMethods) => super::context::provide_methods(state),
        Some(ExtendedSubOpcode::CallContextMethod) => super::context::call_method(state),
        Some(ExtendedSubOpcode::CtxCheckNegative) => super::context::check_negative(state),
        Some(ExtendedSubOpcode::BoundedInteger) => bounded_integer(state),
        Some(ExtendedSubOpcode::Exp10) => floating_operation(state, false),
        Some(ExtendedSubOpcode::RemQuo) => floating_operation(state, true),
        Some(ExtendedSubOpcode::ScalarBitcast) => scalar_bitcast(state),
        Some(ExtendedSubOpcode::InitMemory) => init_memory(state),
        Some(ExtendedSubOpcode::CloneTyped) => super::copy_typed::handle(state),
        Some(ExtendedSubOpcode::RetainCopy) => super::retain_copy::handle(state),
        Some(ExtendedSubOpcode::DropTyped) => super::cbgr::handle_drop_typed(state),
        Some(ExtendedSubOpcode::DiscardException) => super::exceptions::handle_discard_exception(state),
        Some(ExtendedSubOpcode::RethrowException) => super::exceptions::handle_rethrow_exception(state),
        Some(ExtendedSubOpcode::StaticSlotRef) => {
            let dst = read_reg(state)?;
            let slot = read_u16(state)?;
            let _declaration = super::bytecode_io::read_type_ref(state)?;
            let flags = read_u8(state)?;
            if flags > 3 {
                return Err(InterpreterError::InvalidOperand { message: "invalid static borrow flags".into() });
            }
            let reference = state.borrow_static_slot(slot, flags & 1 != 0, flags & 2 != 0)?;
            state.set_reg(dst, reference);
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::ProgramStaticGet) => {
            let dst = read_reg(state)?;
            let slot = read_u16(state)?;
            let value = state.read_program_slot(slot)?;
            state.set_reg(dst, value);
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::ProgramStaticSet) => {
            let src = read_reg(state)?;
            let slot = read_u16(state)?;
            super::super::super::autodiff_record::reject_hessian_store(state, src);
            state.write_program_slot(slot, state.get_reg(src))?;
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::LocalStorage) => {
            // The VM already owns a stable logical register. It exposes native
            // bytes lazily at ToRawPtr, while ordinary borrows keep their grant.
            let _local = read_reg(state)?;
            let _declaration = super::bytecode_io::read_type_ref(state)?;
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::TypeLayout) => {
            use crate::interpreter::bound_cache::layout::Query;
            let dst = read_reg(state)?;
            let raw = read_u8(state)?;
            let property = crate::instruction::LayoutProperty::from_byte(raw).ok_or_else(|| InterpreterError::Panic {
                message: format!("invalid type layout property {raw}"),
            })?;
            let machine = state.config.target_capabilities.as_deref()
                .map_or(crate::target_layout::TargetLayout::VBC, |facts| facts.layout);
            let query = Query::current(state, property, machine);
            let value = if let Some(hit) = query.and_then(|key| key.cached(state)) {
                hit
            } else {
                let ty = super::bytecode_io::read_type_ref(state)?;
                let ty = state.resolve_generic_witness(&ty)?;
                let result = crate::type_layout::query_for_target(&state.module, &ty, property, &machine)
                    .ok_or_else(|| InterpreterError::Panic {
                        message: format!("unresolved declared type layout: {ty:?}"),
                    })?;
                if let Some(key) = query {
                    key.remember(state, result);
                }
                result
            };
            let value = if property == crate::instruction::LayoutProperty::IsSigned {
                crate::value::Value::from_bool(value != 0)
            } else {
                crate::value::Value::from_i64(value as i64)
            };
            state.set_reg(dst, value);
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::SetCallWitness) => {
            // #44-B generic-witness sidecar: stage the call site's static
            // type args for the immediately-following CallM. `Generic`
            // entries resolve against the CURRENT frame's witness table
            // (nested generic chains), mirroring handle_call_generic.
            let count = super::bytecode_io::read_witness_count(state)?;
            let mut type_args: Vec<crate::types::TypeRef> =
                Vec::with_capacity(count.min(16));
            for _ in 0..count {
                let tr = super::bytecode_io::read_type_ref(state)?;
                type_args.push(state.resolve_generic_witness(&tr)?);
            }
            state.pending_call_witness = Some(type_args.into_boxed_slice());
            Ok(DispatchResult::Continue)
        }
        // FIELD-ACCESS-BYNAME-1 (task #42, phase 1): runtime-resolved
        // field READ.  The receiver's RUNTIME TypeDescriptor is the
        // authority; the field position is found by comparing field-name
        // STRINGS (StringId numerics across tables are unrelated — the
        // RETNAME-CARRY lesson).  A miss is a LOUD panic naming
        // type+field — never a guessed slot (the codegen-side most-fields
        // guess this instruction retires read 40 bytes into a 16-byte
        // BigInt).  Stream operands: dst:reg, obj:reg, name:varint(StringId).
        Some(ExtendedSubOpcode::GetFieldNamed) => {
            let dst = read_reg(state)?;
            let obj = read_reg(state)?;
            let name_sid = read_varint(state)? as u32;
            let obj_val = state.get_reg(obj);
            let (tid, base_ptr) = field_named_object(state, obj_val, "GetFieldNamed")?;
            let idx = field_named_index(&state.module, tid, name_sid, "GetFieldNamed")?;
            let value = unsafe {
                *(base_ptr.add(
                    super::super::super::heap::OBJECT_HEADER_SIZE + idx * 8,
                ) as *const crate::value::Value)
            };
            state.set_reg(dst, value);
            Ok(DispatchResult::Continue)
        }
        // FIELD-ACCESS-BYNAME-1: runtime-resolved field WRITE.
        // Stream operands: obj:reg, name:varint(StringId), value:reg.
        Some(ExtendedSubOpcode::SetFieldNamed) => {
            let obj = read_reg(state)?;
            let name_sid = read_varint(state)? as u32;
            let value_reg = read_reg(state)?;
            let receiver = super::cbgr_helpers::resolve_receiver_place(
                state, state.get_reg(obj),
            )?.into_record(state)?;
            receiver.require_write()?;
            let obj_val = receiver.value;
            super::super::super::autodiff_record::reject_hessian_store(state, value_reg);
            let (tid, base_ptr) = field_named_object(state, obj_val, "SetFieldNamed")?;
            let idx = field_named_index(&state.module, tid, name_sid, "SetFieldNamed")?;
            let value = state.get_reg(value_reg);
            unsafe {
                *(base_ptr.add(
                    super::super::super::heap::OBJECT_HEADER_SIZE + idx * 8,
                ) as *mut crate::value::Value) = value;
            }
            state.heap.advance_epoch();
            Ok(DispatchResult::Continue)
        }
        Some(ExtendedSubOpcode::MakeVariantTyped) => {
            // Wire format: `reg:dst + varint:type_id + varint:tag +
            // varint:field_count`.
            //

            // Phase 3b — cross-check the (type_id, tag, field_count)
            // tuple against the global type table BEFORE allocating.
            // Three rejection classes mapped to
            // `InterpreterError::LayoutMismatch`:
            //  - type_id has no registered descriptor;
            //  - tag is not a declared variant of that type;
            //  - field_count disagrees with the declared variant's
            //  arity (Unit=0, Tuple=arity, Record=fields.len()).
            // On success: identical heap footprint to legacy
            // `MakeVariant`, with the real sum-type id stored in the
            // heap header so `format_variant_for_print_depth` can
            // resolve the constructor name in O(N_variants_of_type)
            // (vs scanning every type in the module) — and produces
            // the correct name when distinct sum types share variant
            // tags.
            //

            // Builtin-range type ids (`is_builtin()`, < 0x100) bypass
            // the descriptor lookup: they're scalar primitives and
            // never carry a `variants` list. Codegen never emits
            // MakeVariantTyped for builtin types, so the only way to
            // hit a builtin id here is hand-rolled / fuzzed
            // bytecode — the synthetic `0x8000 + tag` sentinel id
            // emitted by the legacy `MakeVariant` path is ALSO non-
            // builtin (it's > 0x8000 by construction), so it
            // triggers the `unknown type_id` rejection rather than
            // a silent skip.
            //

            // Performance: O(1) operand read; single descriptor
            // lookup (Vec<TypeDescriptor> indexed by id); branchless
            // tag scan over the variant list (typically ≤ 8 entries
            // — Result/Maybe have 2, user enums rarely exceed 8).
            // One logical allocation. A private last-use proof can
            // fold its physical construction and retirement.
            let dst_reg = super::bytecode_io::read_reg(state)?;
            let type_id_raw = super::bytecode_io::read_varint(state)? as u32;
            let tag = super::bytecode_io::read_varint(state)? as u32;
            let field_count = super::bytecode_io::read_varint(state)? as u32;
            let type_id = crate::types::TypeId(type_id_raw);

            make_variant_typed(state, dst_reg, type_id, tag, field_count)
        }
        Some(ExtendedSubOpcode::ProcessExit) => {
            // Format: `[0x1F][0x10][reg:u16]`. Read the register holding
            // the exit code and raise a `ProcessExit` control-flow
            // signal that the outer driver translates into
            // `std::process::exit` after running post-execution work
            // (cache store, timing flush, telemetry). Calling
            // `process::exit` directly here would short-circuit those
            // steps and force every script to re-pay full compile cost
            // on its next invocation.
            //

            // Stdio flush happens at the driver boundary (just before
            // `process::exit`) so partial-line `print(...)` output is
            // not lost regardless of which path produced the exit.
            //

            // Permission gate: process termination is a script-level
            // resource boundary just like FFI _exit / kill / fork. A
            // script declaring `permissions = ["time"]` (no `run`)
            // shouldn't be able to terminate the process — denying
            // here mirrors the FFI-level enforcement in
            // `ffi_extended.rs::check_ffi_permission`. Plain scripts
            // with no permission policy installed pass the check
            // unconditionally (router default is allow-all).
            let code_reg = super::bytecode_io::read_reg(state)?;
            let code = state.get_reg(code_reg).as_integer_compatible() as i32;
            use crate::interpreter::permission::{PermissionDecision, PermissionScope};
            if state.check_permission(PermissionScope::Process, 0) == PermissionDecision::Deny {
                use std::io::Write;
                let _ = std::io::stdout().flush();
                let _ = std::io::stderr().flush();
                return Err(InterpreterError::Panic {
                    message: format!("permission denied: exit({code}) requires Process grant"),
                });
            }
            Err(InterpreterError::ProcessExit(code))
        }
        // Embedded scripting engine (0x20-0x2F) — `core.script`. The handlers
        // live in `script_runtime` to keep this dispatcher focused; each reads
        // its own operands (dest-first for value-returning ops).
        Some(ExtendedSubOpcode::ScriptEngineNew) => {
            super::script_runtime::handle_script_engine_new(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineFree) => {
            super::script_runtime::handle_script_engine_free(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineEval) => {
            super::script_runtime::handle_script_engine_eval(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineCall) => {
            super::script_runtime::handle_script_engine_call(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineCallArgs) => {
            super::script_runtime::handle_script_engine_call_args(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineLink2) => {
            super::script_runtime::handle_script_engine_link2(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineLink) => {
            super::script_runtime::handle_script_engine_link(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineStdout) => {
            super::script_runtime::handle_script_engine_stdout(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineLastError) => {
            super::script_runtime::handle_script_engine_last_error(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineLastErrorKind) => {
            super::script_runtime::handle_script_engine_last_error_kind(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineSetGlobalValue) => {
            super::script_runtime::handle_script_engine_set_global_value(state)
        }
        Some(ExtendedSubOpcode::ScriptSessionCall) => {
            super::script_runtime::handle_script_session_call(state)
        }
        Some(ExtendedSubOpcode::ScriptSessionFree) => {
            super::script_runtime::handle_script_session_free(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeIsOk) => {
            super::script_runtime::handle_script_outcome_is_ok(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeKind) => {
            super::script_runtime::handle_script_outcome_kind(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeAsInt) => {
            super::script_runtime::handle_script_outcome_as_int(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeAsFloat) => {
            super::script_runtime::handle_script_outcome_as_float(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeAsBool) => {
            super::script_runtime::handle_script_outcome_as_bool(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeFree) => {
            super::script_runtime::handle_script_outcome_free(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeAsText) => {
            super::script_runtime::handle_script_outcome_as_text(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeError) => {
            super::script_runtime::handle_script_outcome_error(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeStdout) => {
            super::script_runtime::handle_script_outcome_stdout(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineNewSandboxed) => {
            super::script_runtime::handle_script_engine_new_sandboxed(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineSetGlobalInt) => {
            super::script_runtime::handle_script_engine_set_global_int(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineSetGlobalText) => {
            super::script_runtime::handle_script_engine_set_global_text(state)
        }
        Some(ExtendedSubOpcode::ScriptGlobalKind) => {
            super::script_runtime::handle_script_global_kind(state)
        }
        Some(ExtendedSubOpcode::ScriptGlobalInt) => {
            super::script_runtime::handle_script_global_int(state)
        }
        Some(ExtendedSubOpcode::ScriptGlobalText) => {
            super::script_runtime::handle_script_global_text(state)
        }
        Some(ExtendedSubOpcode::ScriptGlobalList) | Some(ExtendedSubOpcode::ScriptGlobalMap) => {
            super::script_runtime::handle_script_global_value(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineRegister) => {
            super::script_runtime::handle_script_engine_register(state)
        }
        Some(ExtendedSubOpcode::ScriptHostCallInt) => {
            super::script_runtime::handle_script_host_call_int(state)
        }
        Some(ExtendedSubOpcode::ScriptWorldNew) => {
            super::script_runtime::handle_script_world_new(state)
        }
        Some(ExtendedSubOpcode::ScriptWorldEval) => {
            super::script_runtime::handle_script_world_eval(state)
        }
        Some(ExtendedSubOpcode::ScriptWorldFree) => {
            super::script_runtime::handle_script_world_free(state)
        }
        Some(ExtendedSubOpcode::ScriptSetInt)
        | Some(ExtendedSubOpcode::ScriptSetText)
        | Some(ExtendedSubOpcode::ScriptSetBool)
        | Some(ExtendedSubOpcode::ScriptSetFloat)
        | Some(ExtendedSubOpcode::ScriptSetList)
        | Some(ExtendedSubOpcode::ScriptSetMap) => {
            super::script_runtime::handle_script_set_value(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineSetGlobalBool) => {
            super::script_runtime::handle_script_engine_set_global_bool(state)
        }
        Some(ExtendedSubOpcode::ScriptEngineSetGlobalFloat) => {
            super::script_runtime::handle_script_engine_set_global_float(state)
        }
        Some(ExtendedSubOpcode::ScriptGlobalBool) => {
            super::script_runtime::handle_script_global_bool(state)
        }
        Some(ExtendedSubOpcode::ScriptGlobalFloat) => {
            super::script_runtime::handle_script_global_float(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeListLen) => {
            super::script_runtime::handle_script_outcome_list_len(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeListElemKind) => {
            super::script_runtime::handle_script_outcome_list_elem_kind(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeListElemInt) => {
            super::script_runtime::handle_script_outcome_list_elem_int(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeListElemFloat) => {
            super::script_runtime::handle_script_outcome_list_elem_float(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeListElemBool) => {
            super::script_runtime::handle_script_outcome_list_elem_bool(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeListElemText) => {
            super::script_runtime::handle_script_outcome_list_elem_text(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapLen) => {
            super::script_runtime::handle_script_outcome_map_len(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapKeyKind) => {
            super::script_runtime::handle_script_outcome_map_key_kind(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapKeyInt) => {
            super::script_runtime::handle_script_outcome_map_key_int(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapKeyFloat) => {
            super::script_runtime::handle_script_outcome_map_key_float(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapKeyBool) => {
            super::script_runtime::handle_script_outcome_map_key_bool(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapKeyText) => {
            super::script_runtime::handle_script_outcome_map_key_text(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapValueKind) => {
            super::script_runtime::handle_script_outcome_map_value_kind(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapValueInt) => {
            super::script_runtime::handle_script_outcome_map_value_int(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapValueFloat) => {
            super::script_runtime::handle_script_outcome_map_value_float(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapValueBool) => {
            super::script_runtime::handle_script_outcome_map_value_bool(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapValueText) => {
            super::script_runtime::handle_script_outcome_map_value_text(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeListElemSub) => {
            super::script_runtime::handle_script_outcome_list_elem_sub(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapKeySub) => {
            super::script_runtime::handle_script_outcome_map_key_sub(state)
        }
        Some(ExtendedSubOpcode::ScriptOutcomeMapValueSub) => {
            super::script_runtime::handle_script_outcome_map_value_sub(state)
        }
        None => Err(InterpreterError::NotImplemented {
            feature: "Extended sub-opcode",
            opcode: Some(Opcode::Extended),
        }),
    }
}

/// FIELD-ACCESS-BYNAME-1 shared resolver: the object's header pointer and
/// TypeId, with a loud typed error for every non-object shape.
pub(in super::super) fn field_named_object(
    state: &InterpreterState,
    obj_val: crate::value::Value,
    op: &str,
) -> InterpreterResult<(crate::types::TypeId, *const u8)> {
    let obj_val = super::cbgr_helpers::resolve_receiver_place(state, obj_val)?
        .into_record(state)?.value;
    if !obj_val.is_regular_ptr() {
        return Err(InterpreterError::Panic {
            message: format!(
                "{}: receiver is not a heap object (kind={})",
                op,
                if obj_val.is_nil() { "nil" } else { "non-pointer" },
            ),
        });
    }
    let ptr = obj_val.as_ptr::<u8>();
    let header = unsafe { super::super::super::heap::ObjectHeader::ref_or_stub(ptr) };
    Ok((header.type_id, ptr))
}

/// FIELD-ACCESS-BYNAME-1 shared resolver: positional index of the field
/// named by `name_sid` in `tid`'s descriptor.  STRING comparison only —
/// numeric StringId equality across tables is meaningless.  Loud miss.
pub(in super::super) fn field_named_index(
    module: &crate::module::VbcModule,
    tid: crate::types::TypeId,
    name_sid: u32,
    op: &str,
) -> InterpreterResult<usize> {
    let want = module
        .strings
        .get(crate::types::StringId(name_sid))
        .unwrap_or("");
    if want.is_empty() {
        return Err(InterpreterError::Panic {
            message: format!("{}: field-name StringId {} unresolvable", op, name_sid),
        });
    }
    let td = module.get_type(tid).ok_or_else(|| InterpreterError::Panic {
        message: format!(
            "{}: no TypeDescriptor for runtime type_id={} (field '{}')",
            op, tid.0, want
        ),
    })?;
    for (idx, fd) in td.fields.iter().enumerate() {
        if module.strings.get(fd.name) == Some(want) {
            return Ok(idx);
        }
    }
    let tname = module.strings.get(td.name).unwrap_or("?");
    Err(InterpreterError::Panic {
        message: format!(
            "{}: type '{}' (id={}) has no field named '{}' — runtime by-name resolution is authoritative and refuses to guess",
            op, tname, tid.0, want
        ),
    })
}

#[cfg(test)]
mod make_variant_typed_validation_tests {
    use super::*;
    use crate::module::VbcModule;
    use crate::types::{TypeDescriptor, TypeId, TypeKind, VariantDescriptor, VariantKind};
    use smallvec::smallvec;

    /// Build a module carrying one user-defined sum type with two
    /// variants — one Tuple (arity 2, tag=0) and one Unit (tag=1).
    /// Returns the module + the assigned `TypeId` so tests can pin
    /// the validator against a known shape.
    fn module_with_pair_or_nil() -> (VbcModule, TypeId) {
        let mut module = VbcModule::new("phase3b_validation".to_string());
        let name_id = module.intern_string("PairOrNil");
        let descriptor = TypeDescriptor {
            name: name_id,
            kind: TypeKind::Sum,
            variants: smallvec![
                VariantDescriptor {
                    method_dispatch: None,
                    name: name_id,
                    tag: 0,
                    payload: None,
                    kind: VariantKind::Tuple,
                    arity: 2,
                    fields: smallvec![],
                },
                VariantDescriptor {
                    method_dispatch: None,
                    name: name_id,
                    tag: 1,
                    payload: None,
                    kind: VariantKind::Unit,
                    arity: 0,
                    fields: smallvec![],
                },
            ],
            ..Default::default()
        };
        let mut descriptor = descriptor;
        let assigned = TypeId(module.types.len() as u32 + TypeId::FIRST_USER);
        descriptor.id = assigned;
        module.types.push(descriptor);
        (module, assigned)
    }

    #[test]
    fn validate_accepts_known_tuple_variant_with_matching_arity() {
        // Pin: well-formed `(type_id, tag=0, field_count=2)` —
        // matches the Tuple variant's declared arity. Validator
        // returns Ok(()).
        let (module, type_id) = module_with_pair_or_nil();
        validate_make_variant_typed(&module, type_id, 0, 2).expect("valid");
    }

    #[test]
    fn validate_accepts_known_unit_variant_with_zero_fields() {
        // Pin: Unit variants (no payload) are valid only when
        // field_count=0.
        let (module, type_id) = module_with_pair_or_nil();
        validate_make_variant_typed(&module, type_id, 1, 0).expect("valid");
    }

    #[test]
    fn validate_rejects_unknown_type_id() {
        // Pin: type_id has no registered descriptor → reason
        // "unknown type_id" with `expected_field_count: None`.
        let (module, _type_id) = module_with_pair_or_nil();
        let bogus = TypeId(99_999);
        let err = validate_make_variant_typed(&module, bogus, 0, 2).unwrap_err();
        match err {
            InterpreterError::LayoutMismatch {
                type_id,
                expected_field_count,
                reason,
                ..
            } => {
                assert_eq!(type_id, bogus);
                assert_eq!(expected_field_count, None);
                assert_eq!(reason, "unknown type_id");
            }
            other => panic!("expected LayoutMismatch, got {:?}", other),
        }
    }

    #[test]
    fn validate_rejects_unknown_tag_for_known_type() {
        // Pin: type_id is registered but the tag is not in the
        // variant list → reason "unknown tag for type" with
        // `expected_field_count: None`.
        let (module, type_id) = module_with_pair_or_nil();
        let err = validate_make_variant_typed(&module, type_id, 99, 0).unwrap_err();
        match err {
            InterpreterError::LayoutMismatch {
                tag,
                expected_field_count,
                reason,
                ..
            } => {
                assert_eq!(tag, 99);
                assert_eq!(expected_field_count, None);
                assert_eq!(reason, "unknown tag for type");
            }
            other => panic!("expected LayoutMismatch, got {:?}", other),
        }
    }

    #[test]
    fn validate_rejects_field_count_mismatch_tuple_variant() {
        // Pin: type_id + tag are valid but field_count disagrees
        // with the declared arity → reason "field_count mismatch"
        // with `expected_field_count: Some(declared_arity)`.
        let (module, type_id) = module_with_pair_or_nil();
        let err = validate_make_variant_typed(&module, type_id, 0, 5).unwrap_err();
        match err {
            InterpreterError::LayoutMismatch {
                got_field_count,
                expected_field_count,
                reason,
                ..
            } => {
                assert_eq!(got_field_count, 5);
                assert_eq!(expected_field_count, Some(2));
                assert_eq!(reason, "field_count mismatch");
            }
            other => panic!("expected LayoutMismatch, got {:?}", other),
        }
    }

    #[test]
    fn validate_rejects_field_count_mismatch_unit_variant() {
        // Pin: Unit variant declared with arity=0 — supplying
        // any field_count > 0 must trip the same mismatch path.
        let (module, type_id) = module_with_pair_or_nil();
        let err = validate_make_variant_typed(&module, type_id, 1, 1).unwrap_err();
        match err {
            InterpreterError::LayoutMismatch {
                expected_field_count,
                reason,
                ..
            } => {
                assert_eq!(expected_field_count, Some(0));
                assert_eq!(reason, "field_count mismatch");
            }
            other => panic!("expected LayoutMismatch, got {:?}", other),
        }
    }

    #[test]
    fn validate_bypasses_builtin_type_ids() {
        // Pin: builtin-range type ids (Bool, Int, Float, ...) skip
        // descriptor lookup and accept any (tag, field_count) pair.
        // Codegen never emits MakeVariantTyped for builtin types, so
        // this branch is unreachable from clean compilation but
        // prevents a panic on hand-rolled / fuzzed bytecode.
        let module = VbcModule::new("builtin_bypass".to_string());
        validate_make_variant_typed(&module, TypeId::INT, 999, 999).expect("builtin bypass");
        validate_make_variant_typed(&module, TypeId::BOOL, 0, 0).expect("builtin bypass");
    }

    #[test]
    fn field_named_index_resolves_by_string_and_misses_loudly() {
        use crate::types::{StringId, TypeDescriptor, TypeId, TypeKind};
        let mut module = VbcModule::new("byname".to_string());
        let tname = module.intern_string("BigIntLike");
        let f_sign = module.intern_string("sign");
        let f_digits = module.intern_string("digits");
        let f_missing = module.intern_string("no_such_field");
        let mk_field = |name: StringId, off: u32| crate::types::FieldDescriptor {
            declaration_type: None,
            declared_visibility: None,
            name,
            type_ref: crate::types::TypeRef::Concrete(TypeId::BOOL),
            offset: off,
            visibility: crate::types::Visibility::Public,
            refinement_src: StringId::EMPTY,
            refinement_binding: StringId::EMPTY,
            type_name: StringId::EMPTY,
        };
        let td = TypeDescriptor {
            resource_discipline: Default::default(),
            origin_module: None,
            id: TypeId(4000),
            name: tname,
            kind: TypeKind::Record,
            type_params: smallvec::SmallVec::new(),
            fields: smallvec::smallvec![mk_field(f_sign, 0), mk_field(f_digits, 8)],
            variants: smallvec::SmallVec::new(),
            size: 16,
            alignment: 8,
            drop_fn: None,
            clone_fn: None,
            protocols: smallvec::SmallVec::new(),
            visibility: crate::types::Visibility::Public,
            alias_target: None,
            // T0533 — test descriptor: no alias target.
            alias_target_name: None,
            is_transparent_wrapper: false,
        declared_layout: None,
        source_declaration: None,
        structural_context_methods: None,
        blanket_implementations: Default::default(),
        source_inherent_implementations: Default::default(),
        };
        module.add_type(td);
        // Runtime objects carry the descriptor's `id` field in their
        // header (get_type matches on it), NOT add_type's positional
        // return — mirror that here.
        let tid = TypeId(4000);

        // FIELD-ACCESS-BYNAME-1 core contract: resolution is POSITIONAL
        // by STRING comparison against the runtime descriptor…
        assert_eq!(
            field_named_index(&module, tid, f_sign.0, "test").unwrap(),
            0
        );
        assert_eq!(
            field_named_index(&module, tid, f_digits.0, "test").unwrap(),
            1
        );
        // …and a miss is a LOUD typed error naming type+field — never a
        // guessed slot (the class this instruction retires guessed
        // PgNumeric.digits@4 into a 2-field BigInt).
        let err = field_named_index(&module, tid, f_missing.0, "test").unwrap_err();
        let msg = format!("{:?}", err);
        assert!(msg.contains("BigIntLike"), "message names the type: {}", msg);
        assert!(msg.contains("no_such_field"), "message names the field: {}", msg);
        // Unknown type id is equally loud.
        let err2 = field_named_index(&module, TypeId(4999), f_sign.0, "test").unwrap_err();
        assert!(format!("{:?}", err2).contains("4999"));
    }
}

/// Keep the bounded shadow off all ordinary constructor stacks. A refusal
/// returns the still unused publisher for the full materialized producer.
#[inline(never)]
fn finish_observers<F>(
    state: &mut InterpreterState,
    dst: Reg,
    candidate: &transient::Candidate,
    publish: F,
) -> Result<InterpreterResult<DispatchResult>, F>
where
    F: FnOnce(&mut InterpreterState, Maybe<&transient::Committed>),
{
    let Some((window, image)) = candidate.commit_observed(state) else {
        return Err(publish);
    };
    publish(state, Some(&window));
    let result = finish_transient(state, dst, window);
    if matches!(result, Ok(DispatchResult::Continue)) {
        image.publish(state);
    }
    Ok(result)
}
