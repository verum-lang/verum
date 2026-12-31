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
use super::{arith_helpers::{self, exact_int}, cbgr, ffi_extended};
use crate::encoding::{MapProbeError, decode_map_probe};
use crate::value::Value;
use std::mem::align_of;

fn invalid(message: impl Into<verum_common::Text>) -> InterpreterError {
    InterpreterError::InvalidOperand {
        message: message.into().into_string(),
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
    let bytes = state.operand_bytecode().ok_or_else(|| InterpreterError::InvalidBytecode {
        pc,
        message: "missing current function bytecode".into(),
    })?;
    let (regs, slot_size, hash_offset) = decode_map_probe(bytes, pc, |_| {}).map_err(|error| {
        match error {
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
        }
    })?;
    if !state.call_stack.current().is_some_and(|frame| regs.iter().all(|r| r.0 < frame.reg_count)) {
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
