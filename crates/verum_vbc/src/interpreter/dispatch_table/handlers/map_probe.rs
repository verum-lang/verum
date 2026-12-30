//! Checked linear-probe hash scan over canonical `Map<K, V>` slot storage
//! (`MemSubOpcode::MapProbeHash`, 0x3B, VBC 2.162) (T6610).
//!
//! Validates VBC minor version, slot layout alignment, power-of-2 capacity,
//! probe range (`0 <= start_probed <= cap`), non-sentinel `target_hash > 0`,
//! and complete live backing coverage BEFORE reading any slot word.
//! User-defined `Eq` comparison (`slot.key.eq(key)`) remains in ordinary
//! Verum code (`core/collections/map.vr`).

use super::super::DispatchResult;
use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::{arith_helpers, bytecode_io::*, cbgr, ffi_extended};
use crate::value::Value;
use std::mem::align_of;

fn invalid(message: impl Into<verum_common::Text>) -> InterpreterError {
    InterpreterError::InvalidOperand {
        message: message.into().into_string(),
    }
}

#[inline]
fn exact_int(value: Value) -> Option<i64> {
    if value.is_inline_int() {
        return Some(arith_helpers::inline_int_i64(value));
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
    let dst = read_reg(state)?;
    let entries_reg = read_reg(state)?;
    let cap_reg = read_reg(state)?;
    let start_probed_reg = read_reg(state)?;
    let target_hash_reg = read_reg(state)?;
    let slot_size = read_u8(state)? as usize;
    let hash_offset = read_u8(state)? as usize;

    if slot_size < 8
        || slot_size % 8 != 0
        || hash_offset % 8 != 0
        || hash_offset + 8 > slot_size
    {
        return Err(invalid(format!(
            "MapProbeHash invalid slot layout: slot_size={slot_size} hash_offset={hash_offset}"
        )));
    }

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

    let entries_val = state.get_reg(entries_reg);
    let entries_ptr: *const u8 = if entries_val.is_ptr() {
        entries_val.as_ptr::<u8>()
    } else if let Some(raw) = exact_int(entries_val).and_then(|n| usize::try_from(n).ok()) {
        raw as *const u8
    } else {
        return Err(invalid("MapProbeHash entries must be a pointer"));
    };
    let addr = entries_ptr as usize;
    if entries_ptr.is_null()
        || !addr.is_multiple_of(align_of::<Value>())
        || addr.checked_add(total_bytes).is_none()
    {
        return Err(invalid("MapProbeHash entries pointer is null or unaligned"));
    }

    if let Some((base, len)) = cbgr::bridge_projection_extent(state, addr)? {
        if total_bytes > len - (addr - base) {
            return Err(invalid("MapProbeHash table exceeds live bridge allocation"));
        }
        if ffi_extended::cbgr_user_header_generation(state, base as i64)
            .is_some_and(|(generation, _)| generation == 0)
        {
            return Err(invalid("MapProbeHash entries reference a freed allocation"));
        }
    } else if !state.heap.covers_byte_view(entries_ptr.cast_mut(), total_bytes) {
        return Err(invalid(
            "MapProbeHash has no live backing for the complete table",
        ));
    }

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
        let slot_hash = if word.is_inline_int() {
            arith_helpers::inline_int_i64(word)
        } else if word.bits() == 0 {
            0
        } else if let Some(h) = exact_int(word) {
            h
        } else {
            return Err(invalid("MapProbeHash encountered non-Int slot hash word"));
        };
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
