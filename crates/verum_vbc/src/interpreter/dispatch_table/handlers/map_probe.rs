//! Checked linear-probe hash/key scan and direct bucket value operations over
//! canonical `Map<K, V>` slot storage:
//! - `MemSubOpcode::MapProbeHash` (0x3B, VBC 2.162) (T6610)
//! - `MemSubOpcode::MapProbeKey` (0x3D, VBC 2.167) (T6999)
//! - `MemSubOpcode::MapReadValue` (0x3E, VBC 2.167) (T6999)
//! - `MemSubOpcode::MapReplaceValue` (0x3F, VBC 2.167) (T6999)
//!
//! Validates VBC minor version, slot layout alignment, capacity bounds, probe
//! ranges, and complete live backing coverage BEFORE reading or writing any
//! slot word. User-defined `Eq` comparison (`slot.key.eq(key)`) ALWAYS stays
//! in ordinary Verum code (`core/collections/map.vr`).

use super::super::DispatchResult;
use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::{
    arith_helpers::{self, exact_int},
    byte_span, cbgr, cbgr_helpers, text_storage,
};
use crate::encoding::{
    MapProbeError, decode_map_probe, decode_map_probe_key, decode_map_slot_value,
};
use crate::types::{TypeId, TypeRef};
use crate::value::{Capabilities, Value};
use std::mem::align_of;

mod projection;

fn invalid(message: impl Into<verum_common::Text>) -> InterpreterError {
    InterpreterError::InvalidOperand {
        message: message.into().into_string(),
    }
}

fn map_decode_error(bytes_len: usize, op_name: &str, error: MapProbeError) -> InterpreterError {
    match error {
        MapProbeError::Register { start, error } => InterpreterError::InvalidBytecode {
            pc: start,
            message: error.to_string(),
        },
        MapProbeError::Immediates { start } if bytes_len < start + 2 => {
            InterpreterError::InvalidBytecode {
                pc: bytes_len,
                message: crate::VbcError::eof(bytes_len, 1).to_string(),
            }
        }
        MapProbeError::Immediates { start } => InterpreterError::InvalidBytecode {
            pc: start,
            message: format!("invalid {op_name} immediate operands"),
        },
        MapProbeError::Layout(reason) => invalid(reason),
    }
}

/// Validate `entries` pointer alignment, non-overflowing byte extent, and live
/// CBGR bridge or managed heap backing covering `[entries .. entries + total_bytes]`.
/// Returns `(entries_ptr, projection_owner_to_revoke)`.
pub(crate) fn validate_map_entries(
    state: &InterpreterState,
    entries_val: Value,
    total_bytes: usize,
    writable: bool,
    op_name: &str,
) -> InterpreterResult<(*mut u8, Option<usize>)> {
    let entries_ptr: *mut u8 = if entries_val.is_ptr() {
        entries_val.as_ptr::<u8>()
    } else if let Some(raw) = exact_int(entries_val).and_then(|n| usize::try_from(n).ok()) {
        raw as *mut u8
    } else {
        return Err(invalid(format!("{op_name} entries must be a pointer")));
    };
    let addr = entries_ptr as usize;
    if entries_ptr.is_null()
        || !addr.is_multiple_of(align_of::<Value>())
        || addr.checked_add(total_bytes).is_none()
    {
        return Err(invalid(format!(
            "{op_name} entries pointer is null or unaligned"
        )));
    }

    let required_caps = if writable {
        Capabilities::READ | Capabilities::WRITE
    } else {
        Capabilities::READ
    };
    // `cbgr::bridge_projection_extent` already rejects `GEN_UNALLOCATED` (freed bridge blocks).
    if let Some((base, len)) = cbgr::bridge_projection_extent(state, addr)? {
        if total_bytes > len - (addr - base) {
            return Err(invalid(format!(
                "{op_name} table exceeds live bridge allocation"
            )));
        }
        if writable {
            byte_span::check_bridge_access(state, base, required_caps)?;
        }
        return Ok((entries_ptr, Some(base)));
    }

    if state.heap.covers_byte_view(entries_ptr, total_bytes) {
        let backing = state.heap.backing_view_for(entries_ptr, total_bytes);
        if writable
            && let Some(owner) = backing.owner
        {
            // SAFETY: `backing_view_for` verified exact live heap ownership.
            let header = unsafe { &*owner.cast::<super::super::super::heap::ObjectHeader>() };
            byte_span::require(header.capabilities, required_caps & !header.capabilities)?;
        }
        return Ok((entries_ptr, backing.owner.map(|p| p.addr())));
    }

    Err(invalid(format!(
        "{op_name} has no live backing for the complete table"
    )))
}

#[inline(always)]
fn decode_slot_hash(word: Value, op_name: &str) -> InterpreterResult<i64> {
    if word.is_inline_int() {
        Ok(arith_helpers::inline_int_i64(word))
    } else if word.bits() == 0 {
        Ok(0)
    } else if let Some(h) = exact_int(word) {
        Ok(h)
    } else {
        Err(invalid(format!(
            "{op_name} encountered non-Int slot hash word"
        )))
    }
}

/// Execute `MemSubOpcode::MapProbeHash` (0x3B, VBC 2.162):
/// `[dst, entries, cap, start_probed, target_hash, slot_size: u8, hash_offset: u8]`.
///
/// Returns the next probe distance `probed` (`start_probed <= probed < cap`)
/// whose slot carries `slot.hash == target_hash`, or `-1` when an `EMPTY (0)`
/// slot terminates the probe chain or all `cap` buckets have been inspected.
pub(super) fn probe_hash(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    if state.module.header.version_minor < crate::format::MAP_PROBE_HASH_VERSION {
        return Err(invalid(format!(
            "MapProbeHash requires VBC 2.{}",
            crate::format::MAP_PROBE_HASH_VERSION
        )));
    }
    // The enclosing MemExtended dispatcher owns the next PC. Keep each failed
    // read at its own operand, including the leading byte of a wide register.
    let pc = state.pc() as usize;
    let bytes = state
        .operand_bytecode()
        .ok_or_else(|| InterpreterError::InvalidBytecode {
            pc,
            message: "missing current function bytecode".into(),
        })?;
    let (regs, slot_size, hash_offset) =
        decode_map_probe(bytes, pc, |_| {}).map_err(|error| match error {
            MapProbeError::Register { start, error } => InterpreterError::InvalidBytecode {
                pc: start,
                message: error.to_string(),
            },
            MapProbeError::Immediates { start } if bytes.len() < start + 2 => {
                InterpreterError::InvalidBytecode {
                    pc: bytes.len(),
                    message: crate::VbcError::eof(bytes.len(), 1).to_string(),
                }
            }
            MapProbeError::Immediates { start } => InterpreterError::InvalidBytecode {
                pc: start + 2,
                message: "trailing MapProbeHash operands".into(),
            },
            MapProbeError::Layout(reason) => invalid(reason),
        })?;
    if !state
        .call_stack
        .current()
        .is_some_and(|frame| regs.iter().all(|r| r.0 < frame.reg_count))
    {
        return Err(InterpreterError::InvalidBytecode {
            pc,
            message: "MapProbeHash register outside the current frame".into(),
        });
    }
    let [dst, entries_reg, cap_reg, start_probed_reg, target_hash_reg] = regs;
    let cap = exact_int(state.get_reg(cap_reg))
        .ok_or_else(|| invalid("MapProbeHash capacity is not Int"))?;
    let start_probed = exact_int(state.get_reg(start_probed_reg))
        .ok_or_else(|| invalid("MapProbeHash start_probed is not Int"))?;
    let target_hash = exact_int(state.get_reg(target_hash_reg))
        .ok_or_else(|| invalid("MapProbeHash target_hash is not Int"))?;

    if target_hash <= 0 {
        return Err(invalid("MapProbeHash target_hash must be positive"));
    }
    if cap < 0 {
        return Err(invalid("MapProbeHash capacity cannot be negative"));
    }
    if start_probed < 0 || start_probed > cap {
        return Err(invalid(format!(
            "MapProbeHash start_probed {start_probed} outside 0..={cap}"
        )));
    }
    if cap == 0 {
        state.set_reg(dst, Value::from_i64(-1));
        return Ok(DispatchResult::Continue);
    }
    if (cap & (cap - 1)) != 0 {
        return Err(invalid(format!(
            "MapProbeHash capacity {cap} must be a power of 2"
        )));
    }
    let cap_u = cap as usize;
    let total_bytes = cap_u
        .checked_mul(slot_size)
        .filter(|&n| n <= verum_common::layout::MAX_ALLOCATION_SIZE as usize)
        .ok_or_else(|| invalid("MapProbeHash table size exceeds allocation limit"))?;

    let (entries_ptr, _) = validate_map_entries(
        state,
        state.get_reg(entries_reg),
        total_bytes,
        false,
        "MapProbeHash",
    )?;

    let mask = cap_u - 1;
    let start_idx = (target_hash as usize) & mask;
    let mut probed = start_probed as usize;
    while probed < cap_u {
        let idx = (start_idx + probed) & mask;
        // SAFETY: `idx < cap_u`, `hash_offset + 8 <= slot_size`, `entries_ptr`
        // is `Value`-aligned, and `[addr .. addr + total_bytes]` was verified live above.
        let word = unsafe {
            entries_ptr
                .add(idx * slot_size + hash_offset)
                .cast::<Value>()
                .read()
        };
        let slot_hash = decode_slot_hash(word, "MapProbeHash")?;
        if slot_hash == 0 {
            state.set_reg(dst, Value::from_i64(-1));
            return Ok(DispatchResult::Continue);
        }
        if slot_hash == target_hash {
            state.set_reg(dst, Value::try_from_i64(probed as i64)?);
            return Ok(DispatchResult::Continue);
        }
        probed += 1;
    }

    state.set_reg(dst, Value::from_i64(-1));
    Ok(DispatchResult::Continue)
}

/// Resolve a `TypeRef` to a canonical built-in key `TypeId` without allocating
/// when `key_type` is either `Concrete(id)` or a frame-bound `Generic(param)`.
#[inline]
fn resolve_builtin_key_type(state: &InterpreterState, key_type: &TypeRef) -> Option<TypeId> {
    match key_type {
        TypeRef::Concrete(id) => Some(*id),
        TypeRef::Generic(param_id) => {
            let frame = state.call_stack.current()?;
            let args = state.call_stack.current_generic_witnesses()?;
            let func = state.get_function(frame.function)?;
            let pos = func.type_params.iter().position(|p| p.id == *param_id)?;
            match args.get(pos)? {
                TypeRef::Concrete(id) => Some(*id),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The query is already checked. A stored Text.new() can have a zero
/// length and no backing allocation. Validate its read rights even then.
#[inline]
fn text_key_matches(
    state: &InterpreterState,
    slot_key: Value,
    query_val: Value,
    query_bytes: &[u8],
) -> InterpreterResult<bool> {
    if slot_key.to_bits() == query_val.to_bits() {
        return Ok(true);
    }
    if slot_key.is_small_string() {
        return Ok(slot_key.as_small_string().as_bytes() == query_bytes);
    }
    let storage = text_storage::TextStorage::checked(state, slot_key)?;
    if storage.len != query_bytes.len() {
        return Ok(false);
    }
    let key = text_storage::CheckedTextBytes::from_storage(state, storage)?;
    Ok(key.as_slice() == query_bytes)
}

/// Execute `MemSubOpcode::MapProbeKey` (0x3D, VBC 2.167):
/// `[dst, entries, cap, start_probed, target_hash, key_ref, slot_size: u8, hash_offset: u8, key_offset: u8, key_type: TypeRef]`.
///
/// Return value encoding:
/// - `>= 0`: exact bucket index `idx` where `slot.hash == target_hash` AND built-in
///   key equality (`Text`, `Int`, `Char`, `Bool`) matched.
/// - `-1`: empty slot reached or all `cap` buckets exhausted without a match.
/// - `<= -2` (`-(probed + 2)`): `slot.hash == target_hash` at probe distance `probed`,
///   delegating `slot.key.eq(key)` to Verum code (used for all user-defined/non-builtin `K`).
pub(super) fn probe_key(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    if state.module.header.version_minor < crate::format::MAP_DIRECT_OPS_VERSION {
        return Err(invalid(format!(
            "MapProbeKey requires VBC 2.{}",
            crate::format::MAP_DIRECT_OPS_VERSION
        )));
    }
    let pc = state.pc() as usize;
    let bytes = state
        .operand_bytecode()
        .ok_or_else(|| InterpreterError::InvalidBytecode {
            pc,
            message: "missing current function bytecode".into(),
        })?;
    let (regs, slot_size, hash_offset, key_offset, key_type) =
        decode_map_probe_key(bytes, pc, |_| {})
            .map_err(|error| map_decode_error(bytes.len(), "MapProbeKey", error))?;
    if !state
        .call_stack
        .current()
        .is_some_and(|frame| regs.iter().all(|r| r.0 < frame.reg_count))
    {
        return Err(InterpreterError::InvalidBytecode {
            pc,
            message: "MapProbeKey register outside the current frame".into(),
        });
    }
    let [dst, entries_reg, cap_reg, start_probed_reg, target_hash_reg, key_reg] = regs;
    let cap = exact_int(state.get_reg(cap_reg))
        .ok_or_else(|| invalid("MapProbeKey capacity is not Int"))?;
    let start_probed = exact_int(state.get_reg(start_probed_reg))
        .ok_or_else(|| invalid("MapProbeKey start_probed is not Int"))?;
    let target_hash = exact_int(state.get_reg(target_hash_reg))
        .ok_or_else(|| invalid("MapProbeKey target_hash is not Int"))?;

    if target_hash <= 0 {
        return Err(invalid("MapProbeKey target_hash must be positive"));
    }
    if cap < 0 {
        return Err(invalid("MapProbeKey capacity cannot be negative"));
    }
    if start_probed < 0 || start_probed > cap {
        return Err(invalid(format!(
            "MapProbeKey start_probed {start_probed} outside 0..={cap}"
        )));
    }
    if cap == 0 {
        state.set_reg(dst, Value::from_i64(-1));
        return Ok(DispatchResult::Continue);
    }
    if (cap & (cap - 1)) != 0 {
        return Err(invalid(format!(
            "MapProbeKey capacity {cap} must be a power of 2"
        )));
    }
    let cap_u = cap as usize;
    let total_bytes = cap_u
        .checked_mul(slot_size)
        .filter(|&n| n <= verum_common::layout::MAX_ALLOCATION_SIZE as usize)
        .ok_or_else(|| invalid("MapProbeKey table size exceeds allocation limit"))?;

    let (entries_ptr, _) = validate_map_entries(
        state,
        state.get_reg(entries_reg),
        total_bytes,
        false,
        "MapProbeKey",
    )?;

    let mask = cap_u - 1;
    let start_idx = (target_hash as usize) & mask;
    let mut probed = start_probed as usize;

    match resolve_builtin_key_type(state, &key_type) {
        Some(TypeId::TEXT) => {
            let place = cbgr_helpers::resolve_receiver_place(state, state.get_reg(key_reg))?;
            byte_span::require(place.capabilities.0, Capabilities::READ & !place.capabilities.0)?;
            let query_val = place.value;
            let query = if query_val.is_small_string() {
                text_storage::CheckedTextBytes::Small(query_val.as_small_string())
            } else {
                let storage = text_storage::TextStorage::checked(state, query_val)?;
                text_storage::CheckedTextBytes::from_storage(state, storage)?
            };
            let query_bytes = query.as_slice();
            while probed < cap_u {
                let idx = (start_idx + probed) & mask;
                let base = unsafe { entries_ptr.add(idx * slot_size) };
                let word = unsafe { base.add(hash_offset).cast::<Value>().read() };
                let slot_hash = decode_slot_hash(word, "MapProbeKey")?;
                if slot_hash == 0 {
                    state.set_reg(dst, Value::from_i64(-1));
                    return Ok(DispatchResult::Continue);
                }
                if slot_hash == target_hash {
                    let slot_key = unsafe { base.add(key_offset).cast::<Value>().read() };
                    if text_key_matches(state, slot_key, query_val, query_bytes)? {
                        state.set_reg(dst, Value::try_from_i64(idx as i64)?);
                        return Ok(DispatchResult::Continue);
                    }
                }
                probed += 1;
            }
            state.set_reg(dst, Value::from_i64(-1));
            return Ok(DispatchResult::Continue);
        }
        Some(TypeId::INT | TypeId::CHAR) => {
            let place = cbgr_helpers::resolve_receiver_place(state, state.get_reg(key_reg))?;
            byte_span::require(place.capabilities.0, Capabilities::READ & !place.capabilities.0)?;
            if let Some(target_int) = exact_int(place.value) {
                while probed < cap_u {
                    let idx = (start_idx + probed) & mask;
                    let base = unsafe { entries_ptr.add(idx * slot_size) };
                    let word = unsafe { base.add(hash_offset).cast::<Value>().read() };
                    let slot_hash = decode_slot_hash(word, "MapProbeKey")?;
                    if slot_hash == 0 {
                        state.set_reg(dst, Value::from_i64(-1));
                        return Ok(DispatchResult::Continue);
                    }
                    if slot_hash == target_hash {
                        let slot_key = unsafe { base.add(key_offset).cast::<Value>().read() };
                        if slot_key.to_bits() == place.value.to_bits()
                            || exact_int(slot_key) == Some(target_int)
                        {
                            state.set_reg(dst, Value::try_from_i64(idx as i64)?);
                            return Ok(DispatchResult::Continue);
                        }
                    }
                    probed += 1;
                }
                state.set_reg(dst, Value::from_i64(-1));
                return Ok(DispatchResult::Continue);
            }
        }
        Some(TypeId::BOOL) => {
            let place = cbgr_helpers::resolve_receiver_place(state, state.get_reg(key_reg))?;
            byte_span::require(place.capabilities.0, Capabilities::READ & !place.capabilities.0)?;
            if place.value.is_bool() {
                let target_bits = place.value.to_bits();
                while probed < cap_u {
                    let idx = (start_idx + probed) & mask;
                    let base = unsafe { entries_ptr.add(idx * slot_size) };
                    let word = unsafe { base.add(hash_offset).cast::<Value>().read() };
                    let slot_hash = decode_slot_hash(word, "MapProbeKey")?;
                    if slot_hash == 0 {
                        state.set_reg(dst, Value::from_i64(-1));
                        return Ok(DispatchResult::Continue);
                    }
                    if slot_hash == target_hash {
                        let slot_key = unsafe { base.add(key_offset).cast::<Value>().read() };
                        if slot_key.to_bits() == target_bits {
                            state.set_reg(dst, Value::try_from_i64(idx as i64)?);
                            return Ok(DispatchResult::Continue);
                        }
                    }
                    probed += 1;
                }
                state.set_reg(dst, Value::from_i64(-1));
                return Ok(DispatchResult::Continue);
            }
        }
        _ => {}
    }

    // Fallback for user-defined or non-builtin `Eq` types: return `-(probed + 2)`
    // so `core/collections/map.vr` executes the declared `slot.key.eq(key)` method.
    while probed < cap_u {
        let idx = (start_idx + probed) & mask;
        let word = unsafe {
            entries_ptr
                .add(idx * slot_size + hash_offset)
                .cast::<Value>()
                .read()
        };
        let slot_hash = decode_slot_hash(word, "MapProbeKey")?;
        if slot_hash == 0 {
            state.set_reg(dst, Value::from_i64(-1));
            return Ok(DispatchResult::Continue);
        }
        if slot_hash == target_hash {
            let encoded = (probed as i64)
                .checked_add(2)
                .and_then(i64::checked_neg)
                .ok_or_else(|| invalid("MapProbeKey candidate probe distance overflow"))?;
            state.set_reg(dst, Value::try_from_i64(encoded)?);
            return Ok(DispatchResult::Continue);
        }
        probed += 1;
    }

    state.set_reg(dst, Value::from_i64(-1));
    Ok(DispatchResult::Continue)
}

/// Execute `MemSubOpcode::MapReadValue` (0x3E, VBC 2.167):
/// `[dst, entries, cap, index, slot_size: u8, value_offset: u8]`.
///
/// Validates bounds (`0 <= index < cap`) and live table backing, then reads the
/// bucket's `value` word directly into `dst`. Used only when `!needs_drop(V)`.
pub(super) fn read_value(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    if state.module.header.version_minor < crate::format::MAP_DIRECT_OPS_VERSION {
        return Err(invalid(format!(
            "MapReadValue requires VBC 2.{}",
            crate::format::MAP_DIRECT_OPS_VERSION
        )));
    }
    let pc = state.pc() as usize;
    let bytes = state
        .operand_bytecode()
        .ok_or_else(|| InterpreterError::InvalidBytecode {
            pc,
            message: "missing current function bytecode".into(),
        })?;
    let ([dst, entries_reg, cap_reg, index_reg], slot_size, value_offset) =
        decode_map_slot_value::<4>(bytes, pc, "MapReadValue", |_| {})
            .map_err(|error| map_decode_error(bytes.len(), "MapReadValue", error))?;
    if !state.call_stack.current().is_some_and(|frame| {
        [dst, entries_reg, cap_reg, index_reg]
            .iter()
            .all(|r| r.0 < frame.reg_count)
    }) {
        return Err(InterpreterError::InvalidBytecode {
            pc,
            message: "MapReadValue register outside the current frame".into(),
        });
    }
    let cap = exact_int(state.get_reg(cap_reg))
        .ok_or_else(|| invalid("MapReadValue capacity is not Int"))?;
    let index = exact_int(state.get_reg(index_reg))
        .ok_or_else(|| invalid("MapReadValue index is not Int"))?;
    if cap <= 0 || index < 0 || index >= cap {
        return Err(InterpreterError::Panic {
            message: "Map bucket index is outside the allocation".into(),
        });
    }
    let cap_u = cap as usize;
    let idx_u = index as usize;
    let total_bytes = cap_u
        .checked_mul(slot_size)
        .filter(|&n| n <= verum_common::layout::MAX_ALLOCATION_SIZE as usize)
        .ok_or_else(|| invalid("MapReadValue table size exceeds allocation limit"))?;

    let (entries_ptr, _) = validate_map_entries(
        state,
        state.get_reg(entries_reg),
        total_bytes,
        false,
        "MapReadValue",
    )?;
    // SAFETY: `idx_u < cap_u`, `value_offset + 8 <= slot_size`, `entries_ptr`
    // is `Value`-aligned, and the complete table extent was validated live above.
    let value = unsafe {
        entries_ptr
            .add(idx_u * slot_size + value_offset)
            .cast::<Value>()
            .read()
    };
    state.set_reg(dst, value);
    Ok(DispatchResult::Continue)
}

/// Execute `MemSubOpcode::MapReplaceValue` (0x3F, VBC 2.167):
/// `[dst, entries, cap, index, new_value, slot_size: u8, value_offset: u8]`.
///
/// Validates bounds (`0 <= index < cap`), live writable table backing, revokes
/// outstanding projections on the table allocation, exchanges `slot.value` with
/// `new_value`, and writes the prior value into `dst`.
pub(super) fn replace_value(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    if state.module.header.version_minor < crate::format::MAP_DIRECT_OPS_VERSION {
        return Err(invalid(format!(
            "MapReplaceValue requires VBC 2.{}",
            crate::format::MAP_DIRECT_OPS_VERSION
        )));
    }
    let pc = state.pc() as usize;
    let bytes = state
        .operand_bytecode()
        .ok_or_else(|| InterpreterError::InvalidBytecode {
            pc,
            message: "missing current function bytecode".into(),
        })?;
    let ([dst, entries_reg, cap_reg, index_reg, new_val_reg], slot_size, value_offset) =
        decode_map_slot_value::<5>(bytes, pc, "MapReplaceValue", |_| {})
            .map_err(|error| map_decode_error(bytes.len(), "MapReplaceValue", error))?;
    if !state.call_stack.current().is_some_and(|frame| {
        [dst, entries_reg, cap_reg, index_reg, new_val_reg]
            .iter()
            .all(|r| r.0 < frame.reg_count)
    }) {
        return Err(InterpreterError::InvalidBytecode {
            pc,
            message: "MapReplaceValue register outside the current frame".into(),
        });
    }
    super::super::super::autodiff_record::reject_hessian_store(state, new_val_reg);
    let cap = exact_int(state.get_reg(cap_reg))
        .ok_or_else(|| invalid("MapReplaceValue capacity is not Int"))?;
    let index = exact_int(state.get_reg(index_reg))
        .ok_or_else(|| invalid("MapReplaceValue index is not Int"))?;
    if cap <= 0 || index < 0 || index >= cap {
        return Err(InterpreterError::Panic {
            message: "Map bucket index is outside the allocation".into(),
        });
    }
    let cap_u = cap as usize;
    let idx_u = index as usize;
    let total_bytes = cap_u
        .checked_mul(slot_size)
        .filter(|&n| n <= verum_common::layout::MAX_ALLOCATION_SIZE as usize)
        .ok_or_else(|| invalid("MapReplaceValue table size exceeds allocation limit"))?;

    let (entries_ptr, revoke_owner) = validate_map_entries(
        state,
        state.get_reg(entries_reg),
        total_bytes,
        true,
        "MapReplaceValue",
    )?;
    let new_value = state.get_reg(new_val_reg);
    if let Some(owner) = revoke_owner {
        state.heap.revoke_projections(owner);
    }
    // SAFETY: `idx_u < cap_u`, `value_offset + 8 <= slot_size`, `entries_ptr`
    // is `Value`-aligned, and the complete table extent was validated live and writable above.
    let slot_ptr = unsafe { entries_ptr.add(idx_u * slot_size + value_offset).cast::<Value>() };
    let previous = unsafe { std::ptr::replace(slot_ptr, new_value) };
    state.set_reg(dst, previous);
    Ok(DispatchResult::Continue)
}

const CANONICAL_MAP_RECORD_SIZE: usize = 4 * std::mem::size_of::<Value>();
const CANONICAL_SLOT_SIZE: usize = 4 * std::mem::size_of::<Value>();
const CANONICAL_SLOT_KEY_OFF: usize = 0;
const CANONICAL_SLOT_VALUE_OFF: usize = std::mem::size_of::<Value>();
const CANONICAL_SLOT_HASH_OFF: usize = 2 * std::mem::size_of::<Value>();

/// Returns `true` iff `id` is a primitive scalar value type with trivial
/// bitwise copy and zero drop glue (eligible for direct `Map<Text, V>` and
/// `Maybe<V>` synchronous runtime paths).
#[inline]
pub(crate) const fn is_scalar_value_type(id: TypeId) -> bool {
    matches!(
        id,
        TypeId::UNIT
            | TypeId::BOOL
            | TypeId::INT
            | TypeId::FLOAT
            | TypeId::CHAR
            | TypeId::U8
            | TypeId::U16
            | TypeId::U32
            | TypeId::U64
            | TypeId::I8
            | TypeId::I16
            | TypeId::I32
            | TypeId::F32
    )
}

/// Verifies that `tid` is a canonical 2-variant `Maybe` sum declaration
/// (`None` at `maybe_none_tag()`, `Some(T)` at `maybe_success_tag()`) with no
/// custom destructor (`drop_fn.is_none()`).
pub(crate) fn is_canonical_maybe_sum(module: &crate::module::VbcModule, tid: TypeId) -> bool {
    let Some(td) = module.get_type(tid) else {
        return false;
    };
    if td.kind != crate::types::TypeKind::Sum
        || td.variants.len() != 2
        || td.drop_fn.is_some()
        || !matches!(
            module.get_string(td.name),
            Some("Maybe" | "core.base.maybe.Maybe")
        )
    {
        return false;
    }
    let none_tag = verum_common::well_known_types::maybe_none_tag();
    let some_tag = verum_common::well_known_types::maybe_success_tag();
    let mut has_none = false;
    let mut has_some = false;
    for v in &td.variants {
        let Some(name) = module.get_string(v.name) else {
            return false;
        };
        if name == "None"
            && v.tag == none_tag
            && v.arity == 0
            && v.payload.is_none()
            && v.fields.is_empty()
        {
            has_none = true;
        } else if name == "Some"
            && v.tag == some_tag
            && (v.arity == 1 || (v.arity == 0 && v.payload.is_some()))
            && v.fields.len() <= 1
        {
            has_some = true;
        }
    }
    has_none && has_some
}

/// Cached immutable module-level classification for synchronous stdlib method
/// fast-paths at `method_dispatch::enter_method_frame`.
///
/// Keyed by `FunctionId` per active linked image (reset whenever module bindings
/// change), eliminating repeated `StringTable` / `TypeTable` / `WellKnownType`
/// metadata validation on hot `Map.{get,insert}`, `Maybe.{unwrap_or,unwrap}`,
/// and `List.join` calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DirectMethodKind {
    None,
    ListJoin,
    MapGet { map_tid: TypeId, maybe_tid: TypeId },
    MapInsert { map_tid: TypeId, maybe_tid: TypeId },
    MaybeUnwrapOr { maybe_tid: TypeId },
    MaybeUnwrap { maybe_tid: TypeId },
}

/// Classify `target` strictly from its module declarations (immutable for the
/// lifetime of the linked image).
#[cold]
pub(crate) fn classify_direct_method(
    module: &crate::module::VbcModule,
    target: crate::module::FunctionId,
) -> DirectMethodKind {
    use verum_common::well_known_types::WellKnownType as WKT;

    let Some(f) = module.get_function(target) else {
        return DirectMethodKind::None;
    };
    if !f.has_definition() {
        return DirectMethodKind::None;
    }
    let Some(name) = module.get_string(f.name) else {
        return DirectMethodKind::None;
    };
    match name {
        "core.collections.list.List.join" => {
            if f.parent_type
                .and_then(|id| module.declared_runtime_carrier(id))
                == Some(WKT::List)
            {
                DirectMethodKind::ListJoin
            } else {
                DirectMethodKind::None
            }
        }
        "core.collections.map.Map.get" => {
            let Some(map_tid) = f
                .parent_type
                .filter(|id| module.declared_runtime_carrier(*id) == Some(WKT::Map))
            else {
                return DirectMethodKind::None;
            };
            match &f.return_type {
                TypeRef::Instantiated { base, .. } | TypeRef::Concrete(base)
                    if is_canonical_maybe_sum(module, *base) =>
                {
                    DirectMethodKind::MapGet {
                        map_tid,
                        maybe_tid: *base,
                    }
                }
                _ => DirectMethodKind::None,
            }
        }
        "core.collections.map.Map.insert" => {
            let Some(map_tid) = f
                .parent_type
                .filter(|id| module.declared_runtime_carrier(*id) == Some(WKT::Map))
            else {
                return DirectMethodKind::None;
            };
            match &f.return_type {
                TypeRef::Instantiated { base, .. } | TypeRef::Concrete(base)
                    if is_canonical_maybe_sum(module, *base) =>
                {
                    DirectMethodKind::MapInsert {
                        map_tid,
                        maybe_tid: *base,
                    }
                }
                _ => DirectMethodKind::None,
            }
        }
        "core.base.maybe.Maybe.unwrap_or" => {
            if let Some(maybe_tid) = f
                .parent_type
                .filter(|id| is_canonical_maybe_sum(module, *id))
                .filter(|id| projection::proves_projection(module, f, *id, true))
            {
                DirectMethodKind::MaybeUnwrapOr { maybe_tid }
            } else {
                DirectMethodKind::None
            }
        }
        "core.base.maybe.Maybe.unwrap" => {
            if let Some(maybe_tid) = f
                .parent_type
                .filter(|id| is_canonical_maybe_sum(module, *id))
                .filter(|id| projection::proves_projection(module, f, *id, false))
            {
                DirectMethodKind::MaybeUnwrap { maybe_tid }
            } else {
                DirectMethodKind::None
            }
        }
        _ => DirectMethodKind::None,
    }
}

#[inline]
fn pre_check_direct_map_state(state: &InterpreterState) -> bool {
    !(state.config.count_instructions
        || state.config.trace_enabled
        || state.config.cancel_flag.is_some()
        || state.config.max_instructions != 0
        || state
            .dispatch_deadline
            .is_some_and(|d| std::time::Instant::now() >= d)
        || state.cbgr_diagnostics.is_some()
        || state.method_profile.is_some()
        || state.grad_recording
        || state.scalar_recording.is_some()
        || state.hessian_input.is_some()
        || !state.grad_reg_nodes.is_empty()
        || state.current_exception.is_some()
        || state.config.typed_copy_limits.max_work == 0)
}

/// Verifies once per linked module that `map_tid` and its `Slot` record match
/// the exact 4-word canonical `core.collections.map.{Map, Slot}` layouts:
/// - `Map`:  `{ len@0, cap@8, entries@16, tombstones@24 }`
/// - `Slot`: `{ key@0, value@8, hash@16, psl@24 }`
fn has_canonical_map_layout(state: &mut InterpreterState, map_tid: TypeId) -> bool {
    if state.module.header.version_minor < crate::format::MAP_DIRECT_OPS_VERSION {
        return false;
    }
    if let Some((cached_tid, ok)) = state.canonical_map_layout
        && cached_tid == map_tid
    {
        return ok;
    }
    let ok = (|| -> Option<()> {
        let map_desc = state.module.get_type(map_tid)?;
        if map_desc.kind != crate::types::TypeKind::Record || map_desc.fields.len() != 4 {
            return None;
        }
        let expect_fields = |fields: &[crate::types::FieldDescriptor], expected: [(&str, u32); 4]| {
            fields.iter().zip(expected).all(|(f, (name, off))| {
                state.module.get_string(f.name) == Some(name) && f.offset == off
            })
        };
        if !expect_fields(
            map_desc.fields.as_slice(),
            [("len", 0), ("cap", 8), ("entries", 16), ("tombstones", 24)],
        ) {
            return None;
        }
        let entries_field = &map_desc.fields[2];
        let extract_slot_tid = |ty: &TypeRef| -> Option<TypeId> {
            let inner = match ty {
                TypeRef::Reference { inner, .. } => inner.as_ref(),
                other => other,
            };
            match inner {
                TypeRef::Instantiated { base, .. } => Some(*base),
                TypeRef::Concrete(id) if *id != TypeId::PTR => Some(*id),
                _ => None,
            }
        };
        let slot_tid = entries_field
            .declaration_type
            .as_ref()
            .and_then(extract_slot_tid)
            .or_else(|| extract_slot_tid(&entries_field.type_ref))
            .or_else(|| {
                state.module.types.iter().find_map(|t| {
                    (state.module.get_string(t.name) == Some("core.collections.map.Slot"))
                        .then_some(t.id)
                })
            })?;
        let slot_desc = state.module.get_type(slot_tid)?;
        if slot_desc.kind != crate::types::TypeKind::Record || slot_desc.fields.len() != 4 {
            return None;
        }
        if !expect_fields(
            slot_desc.fields.as_slice(),
            [("key", 0), ("value", 8), ("hash", 16), ("psl", 24)],
        ) {
            return None;
        }
        Some(())
    })()
    .is_some();
    state.canonical_map_layout = Some((map_tid, ok));
    ok
}

fn read_canonical_map_header(
    state: &mut InterpreterState,
    map_val: Value,
    map_tid: TypeId,
) -> Option<(usize, Value)> {
    if !has_canonical_map_layout(state, map_tid)
        || !map_val.is_regular_ptr()
        || map_val.is_nil()
        || !state.heap.contains(map_val.as_ptr())
    {
        return None;
    }
    let ptr = map_val.as_ptr::<super::super::super::heap::ObjectHeader>();
    // SAFETY: `state.heap.contains(ptr)` proved a live managed allocation.
    let header = unsafe { &*ptr };
    if !header.is_valid()
        || header.type_id != map_tid
        || header
            .flags
            .contains(super::super::super::heap::ObjectFlags::VARIANT)
        || header.size as usize != CANONICAL_MAP_RECORD_SIZE
    {
        return None;
    }
    // SAFETY: validated 4-Value record payload `[len, cap, entries, tombstones]`.
    let fields = unsafe {
        map_val
            .as_ptr::<u8>()
            .add(super::super::super::heap::OBJECT_HEADER_SIZE)
            .cast::<Value>()
    };
    let (len_v, cap_v, entries_v) = unsafe { (*fields, *fields.add(1), *fields.add(2)) };
    let len_i = exact_int(len_v)?;
    let cap_i = exact_int(cap_v)?;
    if len_i < 0 || cap_i < 0 || (cap_i != 0 && (cap_i & (cap_i - 1)) != 0) {
        return None;
    }
    Some((cap_i as usize, entries_v))
}

fn validate_owned_text_key(
    state: &InterpreterState,
    key_val: Value,
) -> InterpreterResult<Option<(text_storage::CheckedTextBytes, Option<text_storage::TextStorage>)>> {
    if key_val.is_cbgr_regref() {
        return Ok(None);
    }
    let Some((view, heap_storage)) = text_storage::CheckedTextBytes::direct_with_storage(state, key_val)? else {
        return Ok(None);
    };
    let Some(storage) = heap_storage else {
        return Ok(Some((view, None)));
    };
    storage.validate_release(state)?;
    let owned = if storage
        .object
        .header()
        .flags
        .contains(super::super::super::heap::ObjectFlags::MODULE_LITERAL)
    {
        None
    } else {
        let addr = key_val.as_ptr::<u8>() as usize;
        if state.heap.has_projections(addr) {
            return Ok(None);
        }
        Some(storage)
    };
    Ok(Some((view, owned)))
}

#[inline]
fn probe_canonical_text_slot(
    state: &InterpreterState,
    entries_ptr: *mut u8,
    cap: usize,
    target_hash: i64,
    query_val: Value,
    query_bytes: &[u8],
    op_name: &str,
) -> InterpreterResult<Option<(usize, Value)>> {
    let mask = cap - 1;
    let start_idx = (target_hash as usize) & mask;
    for probed in 0..cap {
        let idx = (start_idx + probed) & mask;
        // SAFETY: `entries_ptr` was validated to cover `cap * CANONICAL_SLOT_SIZE` bytes.
        let base = unsafe { entries_ptr.add(idx * CANONICAL_SLOT_SIZE) };
        let word = unsafe { base.add(CANONICAL_SLOT_HASH_OFF).cast::<Value>().read() };
        let slot_hash = decode_slot_hash(word, op_name)?;
        if slot_hash == 0 {
            return Ok(None);
        }
        if slot_hash == target_hash {
            let slot_key = unsafe { base.add(CANONICAL_SLOT_KEY_OFF).cast::<Value>().read() };
            if text_key_matches(state, slot_key, query_val, query_bytes)? {
                return Ok(Some((idx, slot_key)));
            }
        }
    }
    Ok(None)
}

/// Checked synchronous lookup for `core.collections.map.Map.get<Text, Scalar>`.
///
/// Returns:
/// - `Ok(None)`: declined (metered/traced/non-canonical/aliased key) — caller
///   executes the ordinary VBC body with zero state mutated.
/// - `Ok(Some((found, key_freed)))`: completed lookup (`Some(val)` or `None`),
///   with owned heap `key_val` released identically to `Map.get`'s `DropTyped(key)`.
pub(crate) fn try_direct_map_get_text_scalar(
    state: &mut InterpreterState,
    map_val: Value,
    key_val: Value,
    map_tid: TypeId,
) -> InterpreterResult<Option<(Option<Value>, bool)>> {
    if !pre_check_direct_map_state(state) {
        return Ok(None);
    }
    let Some((cap, entries_val)) = read_canonical_map_header(state, map_val, map_tid) else {
        return Ok(None);
    };
    let Some((key_view, key_owned)) = validate_owned_text_key(state, key_val)? else {
        return Ok(None);
    };
    if cap == 0 {
        let key_freed = if let Some(storage) = key_owned {
            storage.destroy_validated(state)?;
            true
        } else {
            false
        };
        return Ok(Some((None, key_freed)));
    }
    let Some(total_bytes) = cap
        .checked_mul(CANONICAL_SLOT_SIZE)
        .filter(|&n| n <= verum_common::layout::MAX_ALLOCATION_SIZE as usize)
    else {
        return Ok(None);
    };
    let (entries_ptr, _) = validate_map_entries(state, entries_val, total_bytes, false, "Map.get")?;
    let query_bytes = key_view.as_slice();
    let raw_hash = super::method_dispatch::fxhash_bytes(0, query_bytes) & i64::MAX;
    let target_hash = if raw_hash == 0 { 1 } else { raw_hash };
    let found = probe_canonical_text_slot(
        state,
        entries_ptr,
        cap,
        target_hash,
        key_val,
        query_bytes,
        "Map.get",
    )?;
    if let Some((idx, slot_key)) = found {
        if key_owned.is_some() && slot_key.to_bits() == key_val.to_bits() {
            // Guard against a forged aliased owned key matching the map's own slot.
            return Ok(None);
        }
        // SAFETY: `idx < cap` and `entries_ptr` covers the validated table.
        let value = unsafe {
            entries_ptr
                .add(idx * CANONICAL_SLOT_SIZE + CANONICAL_SLOT_VALUE_OFF)
                .cast::<Value>()
                .read()
        };
        let key_freed = if let Some(storage) = key_owned {
            storage.destroy_validated(state)?;
            true
        } else {
            false
        };
        return Ok(Some((Some(value), key_freed)));
    }
    let key_freed = if let Some(storage) = key_owned {
        storage.destroy_validated(state)?;
        true
    } else {
        false
    };
    Ok(Some((None, key_freed)))
}

/// Checked synchronous existing-key replacement for `core.collections.map.Map.insert<Text, Scalar>`.
///
/// Handles the common existing-key update path in place without pushing a VBC
/// frame; declines (`Ok(None)`, zero mutations) on empty map, key miss,
/// aliasing, or metered/traced execution so canonical `Map.insert` performs
/// capacity growth and vacant insertion.
pub(crate) fn try_direct_map_insert_text_scalar_hit(
    state: &mut InterpreterState,
    map_val: Value,
    key_val: Value,
    new_val: Value,
    map_tid: TypeId,
) -> InterpreterResult<Option<(Value, bool)>> {
    if !pre_check_direct_map_state(state) || new_val.is_cbgr_regref() {
        return Ok(None);
    }
    let Some((cap, entries_val)) = read_canonical_map_header(state, map_val, map_tid) else {
        return Ok(None);
    };
    if cap == 0 {
        return Ok(None);
    }
    let Some((key_view, key_owned)) = validate_owned_text_key(state, key_val)? else {
        return Ok(None);
    };
    let Some(total_bytes) = cap
        .checked_mul(CANONICAL_SLOT_SIZE)
        .filter(|&n| n <= verum_common::layout::MAX_ALLOCATION_SIZE as usize)
    else {
        return Ok(None);
    };
    let (entries_ptr, revoke_owner) =
        validate_map_entries(state, entries_val, total_bytes, true, "Map.insert")?;
    let query_bytes = key_view.as_slice();
    let raw_hash = super::method_dispatch::fxhash_bytes(0, query_bytes) & i64::MAX;
    let target_hash = if raw_hash == 0 { 1 } else { raw_hash };
    let Some((idx, slot_key)) = probe_canonical_text_slot(
        state,
        entries_ptr,
        cap,
        target_hash,
        key_val,
        query_bytes,
        "Map.insert",
    )?
    else {
        // Key miss: decline cleanly before any mutation so `Map.insert` grows/inserts.
        return Ok(None);
    };
    if key_owned.is_some() && slot_key.to_bits() == key_val.to_bits() {
        return Ok(None);
    }
    if let Some(owner) = revoke_owner {
        state.heap.revoke_projections(owner);
    }
    // SAFETY: `idx < cap` and `entries_ptr` was validated live and writable above.
    let slot_ptr = unsafe {
        entries_ptr
            .add(idx * CANONICAL_SLOT_SIZE + CANONICAL_SLOT_VALUE_OFF)
            .cast::<Value>()
    };
    let previous = unsafe { std::ptr::replace(slot_ptr, new_val) };
    let key_freed = if let Some(storage) = key_owned {
        storage.destroy_validated(state)?;
        true
    } else {
        false
    };
    Ok(Some((previous, key_freed)))
}

/// Checked synchronous consumer for `core.base.maybe.Maybe.{unwrap_or, unwrap}<Scalar>`.
///
/// Validates a live unprojected `Maybe` variant header, frees the consumed
/// `Maybe` allocation, and returns the payload (`Some`) or `default_val` (`None`).
/// Declines (`Ok(None)`, zero mutations) on `unwrap()` of `None`, metered/traced
/// execution, projected/mutable-ref storage, or non-canonical representations.
pub(crate) fn try_direct_maybe_unwrap_scalar(
    state: &mut InterpreterState,
    maybe_val: Value,
    default_val: Option<Value>,
    maybe_tid: TypeId,
) -> InterpreterResult<Option<Value>> {
    if !pre_check_direct_map_state(state)
        || !maybe_val.is_regular_ptr()
        || maybe_val.is_nil()
        || !state.heap.contains(maybe_val.as_ptr())
    {
        return Ok(None);
    }
    let ptr = maybe_val.as_ptr::<super::super::super::heap::ObjectHeader>();
    let addr = ptr as usize;
    if (!state.cbgr_mutable_ptrs.is_empty() && state.cbgr_mutable_ptrs.contains(&addr))
        || state.heap.has_projections(addr)
    {
        return Ok(None);
    }
    // SAFETY: `state.heap.contains(ptr)` proved a live managed allocation.
    let header = unsafe { &*ptr };
    if !header.is_valid()
        || header.generation == 0
        || !header
            .flags
            .contains(super::super::super::heap::ObjectFlags::VARIANT)
        || header
            .flags
            .contains(super::super::super::heap::ObjectFlags::MODULE_LITERAL)
        || header.size < 8
    {
        return Ok(None);
    }
    // SAFETY: `header.size >= 8` covers `[tag: u32, field_count: u32]`.
    let payload_base = unsafe {
        maybe_val
            .as_ptr::<u8>()
            .add(super::super::super::heap::OBJECT_HEADER_SIZE)
    };
    let tag = unsafe { payload_base.cast::<u32>().read() };
    let field_count = unsafe { payload_base.add(4).cast::<u32>().read() };
    if header.type_id != TypeId::MAYBE
        && header.type_id != maybe_tid
        && header.type_id.0 != 0x8000u32.saturating_add(tag)
    {
        return Ok(None);
    }
    let some_tag = verum_common::well_known_types::maybe_success_tag();
    let none_tag = verum_common::well_known_types::maybe_none_tag();
    let result = if tag == some_tag
        && field_count == 1
        && header.size as usize == 8 + std::mem::size_of::<Value>()
    {
        // SAFETY: `header.size == 16` covers the single `Value` payload slot at +8.
        unsafe { payload_base.add(8).cast::<Value>().read() }
    } else if tag == none_tag && field_count == 0 && header.size == 8 {
        match default_val {
            Some(def) => def,
            None => return Ok(None),
        }
    } else {
        return Ok(None);
    };
    // SAFETY: `ptr` is a live, unprojected, non-literal managed variant allocation
    // exclusively owned by this by-value `Maybe<Scalar>` method call.
    let obj = unsafe { super::super::super::heap::Object::from_raw(ptr) }
        .ok_or_else(|| invalid("missing Maybe variant owner"))?;
    unsafe { state.heap.free(obj) };
    Ok(Some(result))
}
