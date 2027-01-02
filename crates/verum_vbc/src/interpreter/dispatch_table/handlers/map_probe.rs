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

#[cfg(test)]
#[path = "../../../../tests/interpreter/map_direct_owners.rs"]
mod map_direct_owners;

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
fn decode_slot_hash_with_boxed(
    word: Value,
    boxed_ints: &[i64],
    op_name: &str,
) -> InterpreterResult<i64> {
    if word.is_inline_int() {
        Ok(arith_helpers::inline_int_i64(word))
    } else if word.is_boxed_int() {
        boxed_ints
            .get(word.boxed_int_index())
            .copied()
            .ok_or_else(|| invalid(format!("{op_name} encountered non-Int slot hash word")))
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

/// The same bounded walk serves hash-only probes, declared Eq, built-in
/// keys and direct Text calls. Only a hash hit may inspect a key. Keep the
/// distance (resumption token) distinct from the physical bucket index.
struct Probe<'a> {
    state: &'a InterpreterState,
    entries: *const u8,
    cap: usize,
    stride: usize,
    hash_offset: usize,
    key_offset: usize,
    start: usize,
    target: i64,
    operation: &'static str,
}

impl<'a> Probe<'a> {
    /// Both bytecode decoders have already checked their register encoding
    /// and the alignment and extent of every field within a slot.
    #[inline]
    fn from_registers(
        state: &'a InterpreterState,
        [entries, cap, start, target]: [crate::instruction::Reg; 4],
        stride: usize,
        hash_offset: usize,
        key_offset: usize,
        operation: &'static str,
    ) -> InterpreterResult<Option<Self>> {
        let int = |reg, name| {
            exact_int(state.get_reg(reg))
                .ok_or_else(|| invalid(format!("{operation} {name} is not Int")))
        };
        let cap = int(cap, "capacity")?;
        let start = int(start, "start_probed")?;
        let target = int(target, "target_hash")?;
        if target <= 0 {
            return Err(invalid(format!("{operation} target_hash must be positive")));
        }
        if cap < 0 {
            return Err(invalid(format!("{operation} capacity cannot be negative")));
        }
        if start < 0 || start > cap {
            return Err(invalid(format!(
                "{operation} start_probed {start} outside 0..={cap}"
            )));
        }
        if cap == 0 {
            return Ok(None);
        }
        if (cap & (cap - 1)) != 0 {
            return Err(invalid(format!(
                "{operation} capacity {cap} must be a power of 2"
            )));
        }
        let cap = usize::try_from(cap)
            .map_err(|_| invalid(format!("{operation} table size exceeds allocation limit")))?;
        let bytes = cap
            .checked_mul(stride)
            .filter(|&n| n <= verum_common::layout::MAX_ALLOCATION_SIZE as usize)
            .ok_or_else(|| invalid(format!("{operation} table size exceeds allocation limit")))?;
        let (entries, _) = validate_map_entries(state, state.get_reg(entries), bytes, false, operation)?;
        Ok(Some(Self {
            state,
            entries,
            cap,
            stride,
            hash_offset,
            key_offset,
            start: start as usize,
            target,
            operation,
        }))
    }

    #[inline]
    fn find<T>(
        &self,
        mut accept: impl FnMut(usize, usize) -> InterpreterResult<Option<T>>,
    ) -> InterpreterResult<Option<T>> {
        let mask = self.cap - 1;
        let home = (self.target as usize) & mask;
        let mut distance = self.start;
        while distance < self.cap {
            // Borrow `BOXED_INTS` once across the read-only hash scan and drop
            // the borrow BEFORE invoking `accept` so callbacks never contend
            // with `RefCell` borrows.
            let next_hit = Value::with_boxed_ints(|boxed| -> InterpreterResult<Option<(usize, usize)>> {
                while distance < self.cap {
                    let index = (home + distance) & mask;
                    // SAFETY: both constructors establish a nonzero power-of-two
                    // capacity, live backing for cap * stride, and aligned in-slot
                    // offsets. The VM stays immutably borrowed during the scan.
                    let word = unsafe {
                        self.entries
                            .add(index * self.stride + self.hash_offset)
                            .cast::<Value>()
                            .read()
                    };
                    let hash = decode_slot_hash_with_boxed(word, boxed, self.operation)?;
                    if hash == 0 {
                        return Ok(None);
                    }
                    if hash == self.target {
                        return Ok(Some((distance, index)));
                    }
                    distance += 1;
                }
                Ok(None)
            })?;
            let Some((matched_distance, index)) = next_hit else {
                break;
            };
            if let Some(hit) = accept(matched_distance, index)? {
                return Ok(Some(hit));
            }
            distance = matched_distance + 1;
        }
        Ok(None)
    }

    #[inline]
    fn distance(&self) -> InterpreterResult<Option<usize>> {
        self.find(|distance, _| Ok(Some(distance)))
    }

    #[inline]
    fn by_key(
        &self,
        matches: impl Fn(Value) -> InterpreterResult<bool>,
    ) -> InterpreterResult<Option<(usize, Value)>> {
        self.find(|_, index| {
            // SAFETY: find supplies an in-bounds bucket. The checked key
            // offset addresses a complete, aligned word in this bucket.
            let key = unsafe {
                self.entries
                    .add(index * self.stride + self.key_offset)
                    .cast::<Value>()
                    .read()
            };
            Ok(matches(key)?.then_some((index, key)))
        })
    }

    #[inline]
    fn text(&self, query: Value, bytes: &[u8]) -> InterpreterResult<Option<(usize, Value)>> {
        self.by_key(|key| text_key_matches(self.state, key, query, bytes))
    }

    #[inline]
    fn key_result(&self, ty: Option<TypeId>, key: Value) -> InterpreterResult<i64> {
        if let Some(id @ (TypeId::TEXT | TypeId::INT | TypeId::CHAR | TypeId::BOOL)) = ty {
            let place = cbgr_helpers::resolve_receiver_place(self.state, key)?;
            byte_span::require(place.capabilities.0, Capabilities::READ & !place.capabilities.0)?;
            let query = place.value;
            let hit = match id {
                TypeId::TEXT => {
                    let view = if query.is_small_string() {
                        text_storage::CheckedTextBytes::Small(query.as_small_string())
                    } else {
                        let storage = text_storage::TextStorage::checked(self.state, query)?;
                        text_storage::CheckedTextBytes::from_storage(self.state, storage)?
                    };
                    self.text(query, view.as_slice())?
                }
                TypeId::BOOL if query.is_bool() => {
                    self.by_key(|key| Ok(key.to_bits() == query.to_bits()))?
                }
                TypeId::INT | TypeId::CHAR => {
                    let Some(number) = exact_int(query) else {
                        return self.deferred();
                    };
                    self.by_key(|key| {
                        Ok(key.to_bits() == query.to_bits() || exact_int(key) == Some(number))
                    })?
                }
                _ => return self.deferred(),
            };
            return Ok(hit.map_or(-1, |(index, _)| index as i64));
        }
        self.deferred()
    }

    /// A non-builtin key is compared by the selected Verum Eq body.
    /// The allocation limit bounds distance well below i64::MAX - 2.
    #[inline]
    fn deferred(&self) -> InterpreterResult<i64> {
        Ok(self.distance()?.map_or(-1, |n| -(n as i64) - 2))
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
    let [dst, entries, cap, start, target] = regs;
    let result = match Probe::from_registers(
        state,
        [entries, cap, start, target],
        slot_size,
        hash_offset,
        0,
        "MapProbeHash",
    )? {
        Some(probe) => probe.distance()?.map_or(-1, |distance| distance as i64),
        None => -1,
    };
    state.set_reg(dst, Value::try_from_i64(result)?);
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
    if storage.is_inline() {
        byte_span::require(storage.object.header().capabilities, Capabilities::READ)?;
        if storage.len == 0 {
            return Ok(true);
        }
        // SAFETY: `storage.is_inline()` proved `storage.data[..storage.len]` lies inside
        // the live managed `Text` allocation and `READ` capability was verified above.
        let slice = unsafe { std::slice::from_raw_parts(storage.data, storage.len) };
        return Ok(slice == query_bytes);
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
    let [dst, entries, cap, start, target, key] = regs;
    let result = match Probe::from_registers(
        state,
        [entries, cap, start, target],
        slot_size,
        hash_offset,
        key_offset,
        "MapProbeKey",
    )? {
        Some(probe) => probe.key_result(resolve_builtin_key_type(state, &key_type), state.get_reg(key))?,
        None => -1,
    };
    state.set_reg(dst, Value::try_from_i64(result)?);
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

mod lookup;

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
                    if is_canonical_maybe_sum(module, *base)
                        && lookup::proves_result(module, f, *base) =>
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
    if !has_canonical_map_layout(state, map_tid) || !map_val.is_regular_ptr() {
        return None;
    }
    let backing = state.heap.exact_backing(map_val.as_ptr())?;
    let ptr = backing.owner?.cast::<super::super::super::heap::ObjectHeader>();
    // SAFETY: exact_backing supplied the live allocation's header.
    let header = unsafe { &*ptr };
    if !header.is_valid()
        || header.generation == 0
        || header.type_id != map_tid
        || !header.has_capability(Capabilities::READ)
        || header.flags.contains(super::super::super::heap::ObjectFlags::VARIANT)
        || header.size as usize != CANONICAL_MAP_RECORD_SIZE
        || backing.payload_size? != CANONICAL_MAP_RECORD_SIZE
    {
        return None;
    }
    // SAFETY: both declared and allocated extents cover the four Value
    // fields. Read through the allocator's original pointer.
    let fields = backing.data.cast::<Value>();
    let (len_v, cap_v, entries_v) = unsafe { (*fields, *fields.add(1), *fields.add(2)) };
    let len = usize::try_from(exact_int(len_v)?).ok()?;
    let cap = usize::try_from(exact_int(cap_v)?).ok()?;
    if len > cap || (cap != 0 && !cap.is_power_of_two()) {
        return None;
    }
    Some((cap, entries_v))
}

fn validate_owned_text_key(
    state: &InterpreterState,
    key_val: Value,
) -> InterpreterResult<Option<(text_storage::CheckedTextBytes, Option<text_storage::TextStorage>)>> {
    // direct_with_storage only admits inline strings and regular pointers.
    // Its read_extent already validates the producer's release receipt,
    // including the owned CBGR extent. No guest code has run since.
    let Some((view, heap_storage)) =
        text_storage::CheckedTextBytes::direct_with_storage(state, key_val)?
    else {
        return Ok(None);
    };
    let Some(storage) = heap_storage else {
        return Ok(Some((view, None)));
    };
    let owned = if storage
        .object
        .header()
        .flags
        .contains(super::super::super::heap::ObjectFlags::MODULE_LITERAL)
    {
        None
    } else {
        let addr = storage.object.as_ptr().addr();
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
    op_name: &'static str,
) -> InterpreterResult<Option<(usize, Value)>> {
    Probe {
        state,
        entries: entries_ptr,
        cap,
        stride: CANONICAL_SLOT_SIZE,
        hash_offset: CANONICAL_SLOT_HASH_OFF,
        key_offset: CANONICAL_SLOT_KEY_OFF,
        start: 0,
        target: target_hash,
        operation: op_name,
    }
    .text(query_val, query_bytes)
}

/// Direct replacement only covers an existing key. Growth and insertion
/// into a vacant slot require the declaration's ordinary body.
#[derive(Clone, Copy)]
pub(crate) enum MapAccess {
    Get,
    Replace(Value),
}

pub(crate) struct MapOutcome {
    pub result: Value,
    pub key_freed: bool,
}

struct ResolvedDirectMap {
    hit: Option<(*mut Value, Option<usize>)>,
    key_owned: Option<text_storage::TextStorage>,
}

#[inline]
fn is_scalar_payload_value(payload: Value) -> bool {
    payload.is_int()
        || payload.is_float()
        || payload.is_nan_float()
        || payload.is_bool()
        || payload.is_unit()
}

#[inline]
fn charge_transient_maybe(state: &mut InterpreterState, arity: u32) -> bool {
    let admitted = state.heap.transient_variant(arity, |addr| {
        (state.cbgr_mutable_ptrs.is_empty() || !state.cbgr_mutable_ptrs.contains(&addr))
            && (state.cbgr_allocations.is_empty()
                || !state.cbgr_allocations.contains(
                    &addr.wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize),
                ))
    });
    if admitted.is_some() {
        state.record_allocation();
        true
    } else {
        false
    }
}

/// Window-scoped last-matched slot hint for direct `Map<Text, Scalar>` calls.
///
/// Only accelerates `get` -> `insert` pairs on the same live map/table/slot.
/// Every consumer re-verifies the live map header, entries backing/writability,
/// exact non-zero hash word, and full key byte equality before trusting `slot_idx`.
#[derive(Clone, Copy, Default)]
pub(crate) struct MapProbeHint {
    pub map_bits: u64,
    pub entries_bits: u64,
    pub cap: usize,
    pub slot_idx: usize,
    pub hash_bits: u64,
}

#[inline]
fn resolve_direct_map_text_scalar(
    state: &mut InterpreterState,
    map_val: Value,
    key_val: Value,
    map_tid: TypeId,
    access: MapAccess,
    hint: Option<&mut MapProbeHint>,
) -> InterpreterResult<Option<ResolvedDirectMap>> {
    if !pre_check_direct_map_state(state) {
        return Ok(None);
    }
    let (writable, operation) = match access {
        MapAccess::Get => (false, "Map.get"),
        MapAccess::Replace(v) if v.is_cbgr_regref() => return Ok(None),
        MapAccess::Replace(_) => (true, "Map.insert"),
    };
    let Some((cap, entries)) = read_canonical_map_header(state, map_val, map_tid) else {
        return Ok(None);
    };
    if writable && cap == 0 {
        return Ok(None);
    }
    let Some((view, key_owned)) = validate_owned_text_key(state, key_val)? else {
        return Ok(None);
    };
    let hit = if cap == 0 {
        None
    } else {
        let Some(size) = cap
            .checked_mul(CANONICAL_SLOT_SIZE)
            .filter(|&n| n <= verum_common::layout::MAX_ALLOCATION_SIZE as usize)
        else {
            return Ok(None);
        };
        let (table, owner) = validate_map_entries(state, entries, size, writable, operation)?;
        let bytes = view.as_slice();
        // Fast-check the window's last-matched slot before hashing/probing.
        // All map header, entries extent/capability, non-zero hash word, key
        // equality, and self-alias checks remain enforced identically.
        if let Some(h) = hint.as_deref()
            && h.hash_bits != 0
            && h.map_bits == map_val.to_bits()
            && h.entries_bits == entries.to_bits()
            && h.cap == cap
            && h.slot_idx < cap
        {
            let base = unsafe { table.add(h.slot_idx * CANONICAL_SLOT_SIZE) };
            let slot_hash = unsafe { base.add(CANONICAL_SLOT_HASH_OFF).cast::<Value>().read() };
            if slot_hash.to_bits() == h.hash_bits {
                let stored = unsafe { base.add(CANONICAL_SLOT_KEY_OFF).cast::<Value>().read() };
                if text_key_matches(state, stored, key_val, bytes)? {
                    if key_owned.is_some() && stored.to_bits() == key_val.to_bits() {
                        return Ok(None);
                    }
                    let slot = unsafe { base.add(CANONICAL_SLOT_VALUE_OFF).cast::<Value>() };
                    return Ok(Some(ResolvedDirectMap {
                        hit: Some((slot, owner)),
                        key_owned,
                    }));
                }
            }
        }
        let hash = (super::method_dispatch::fxhash_bytes(0, bytes) & i64::MAX).max(1);
        match probe_canonical_text_slot(state, table, cap, hash, key_val, bytes, operation)? {
            Some((_, stored)) if key_owned.is_some() && stored.to_bits() == key_val.to_bits() => {
                return Ok(None);
            }
            Some((idx, _)) => {
                if let Some(h) = hint {
                    // SAFETY: `idx < cap` and `table` covers `cap * CANONICAL_SLOT_SIZE`.
                    let hash_bits = unsafe {
                        table
                            .add(idx * CANONICAL_SLOT_SIZE + CANONICAL_SLOT_HASH_OFF)
                            .cast::<Value>()
                            .read()
                            .to_bits()
                    };
                    *h = MapProbeHint {
                        map_bits: map_val.to_bits(),
                        entries_bits: entries.to_bits(),
                        cap,
                        slot_idx: idx,
                        hash_bits,
                    };
                }
                // SAFETY: the full aligned table is live and idx is below cap.
                let slot = unsafe {
                    table
                        .add(idx * CANONICAL_SLOT_SIZE + CANONICAL_SLOT_VALUE_OFF)
                        .cast::<Value>()
                };
                Some((slot, owner))
            }
            None => None,
        }
    };
    Ok(Some(ResolvedDirectMap { hit, key_owned }))
}

/// The interpreter and the native bridge share this commit boundary.
/// A decline leaves all operands live for the ordinary call. Reserve the
/// result before invalidating any loan, writing a slot or consuming a key.
pub(crate) fn try_direct_map_text_scalar(
    state: &mut InterpreterState,
    map_val: Value,
    key_val: Value,
    map_tid: TypeId,
    maybe_tid: TypeId,
    access: MapAccess,
) -> InterpreterResult<Option<MapOutcome>> {
    let writable = matches!(access, MapAccess::Replace(_));
    let Some(ResolvedDirectMap { hit, key_owned }) =
        resolve_direct_map_text_scalar(state, map_val, key_val, map_tid, access, None)?
    else {
        return Ok(None);
    };

    let result = match hit {
        Some((slot, owner)) => {
            // SAFETY: the validated slot points to one complete scalar.
            let previous = unsafe { slot.read() };
            let result = super::method_dispatch::alloc_variant_with_payload(
                state,
                maybe_tid,
                verum_common::well_known_types::maybe_success_tag(),
                previous,
            )?;
            if let MapAccess::Replace(value) = access {
                if let Some(owner) = owner {
                    state.heap.revoke_projections(owner);
                }
                // SAFETY: replacement required writable backing. Variant
                // allocation cannot relocate live slots or execute guest code.
                unsafe { slot.write(value) };
            }
            result
        }
        None if writable => return Ok(None),
        None => super::method_dispatch::alloc_unit_variant(
            state,
            maybe_tid,
            verum_common::well_known_types::maybe_none_tag(),
        )?,
    };
    let key_freed = key_owned.is_some();
    if let Some(storage) = key_owned {
        storage.destroy_validated(state);
    }
    Ok(Some(MapOutcome { result, key_freed }))
}

/// Fused `Map.insert` + dead-result `DropTyped(Maybe<Scalar>)` (T6999).
///
/// Preserves exact `T7030` (`max_work >= flat_owner_work(1)`), `T7033`
/// (pre-commit slab/OOM check via `Heap::transient_variant`), logical heap
/// counters, CBGR projection revocation, and key retirement without
/// materializing or freeing a throwaway `Maybe.Some` heap object.
pub(crate) fn try_direct_map_text_scalar_insert_discard(
    state: &mut InterpreterState,
    map_val: Value,
    key_val: Value,
    new_val: Value,
    map_tid: TypeId,
    hint: Option<&mut MapProbeHint>,
) -> InterpreterResult<Option<bool>> {
    if state.config.typed_copy_limits.max_work < crate::drop_plan::DropPlan::flat_owner_work(1) {
        return Ok(None);
    }
    let Some(ResolvedDirectMap {
        hit: Some((slot, owner)),
        key_owned,
    }) = resolve_direct_map_text_scalar(
        state,
        map_val,
        key_val,
        map_tid,
        MapAccess::Replace(new_val),
        hint,
    )?
    else {
        return Ok(None);
    };
    // SAFETY: `resolve_direct_map_text_scalar` verified live writable table bounds.
    let previous = unsafe { slot.read() };
    if !is_scalar_payload_value(previous) {
        return Ok(None);
    }
    if !charge_transient_maybe(state, 1) {
        return Ok(None);
    }
    if let Some(owner) = owner {
        state.heap.revoke_projections(owner);
    }
    // SAFETY: writable backing was verified and transient admission never relocates slots.
    unsafe { slot.write(new_val) };
    let key_freed = key_owned.is_some();
    if let Some(storage) = key_owned {
        storage.destroy_validated(state);
    }
    Ok(Some(key_freed))
}

/// Fused `Map.get` + dead-`Maybe` `Maybe.unwrap_or` (T6999).
///
/// Projects a scalar payload (or uses `default_val` on miss) before committing
/// `T7030` (`max_work >= flat_owner_work(arity)`), `T7033` (`transient_variant`),
/// logical heap stats, and owned key retirement. Any refusal leaves all
/// registers, heap state, and owned keys untouched for Tier-0 fallback.
pub(crate) fn try_direct_map_text_scalar_get_unwrap_or<T>(
    state: &mut InterpreterState,
    map_val: Value,
    key_val: Value,
    default_val: T,
    map_tid: TypeId,
    hint: Option<&mut MapProbeHint>,
    project: impl FnOnce(Value) -> Option<T>,
) -> InterpreterResult<Option<(T, bool)>> {
    let Some(ResolvedDirectMap { hit, key_owned }) =
        resolve_direct_map_text_scalar(state, map_val, key_val, map_tid, MapAccess::Get, hint)?
    else {
        return Ok(None);
    };
    let (arity, projected) = match hit {
        Some((slot, _)) => {
            // SAFETY: `resolve_direct_map_text_scalar` verified live table bounds.
            let previous = unsafe { slot.read() };
            if !is_scalar_payload_value(previous) {
                return Ok(None);
            }
            let Some(out) = project(previous) else {
                return Ok(None);
            };
            (1u32, out)
        }
        None => (0u32, default_val),
    };
    if state.config.typed_copy_limits.max_work
        < crate::drop_plan::DropPlan::flat_owner_work(arity as usize)
    {
        return Ok(None);
    }
    if !charge_transient_maybe(state, arity) {
        return Ok(None);
    }
    let key_freed = key_owned.is_some();
    if let Some(storage) = key_owned {
        storage.destroy_validated(state);
    }
    Ok(Some((projected, key_freed)))
}

/// Project a scalar payload into the caller's representation before consuming
/// the owner. A failed projection or an empty `unwrap()` leaves Tier 0 in
/// possession of the original receiver at the call PC.
#[inline]
pub(crate) fn try_direct_maybe_unwrap_scalar<T>(
    state: &mut InterpreterState,
    maybe_val: Value,
    default_val: Option<T>,
    maybe_tid: TypeId,
    project: impl FnOnce(Value) -> Option<T>,
) -> Option<T> {
    if !pre_check_direct_map_state(state) {
        return None;
    }
    consume_scalar_maybe(state, maybe_val, default_val, maybe_tid, project)
}

/// Shared preflight and commit for direct calls and native DropTyped.
/// The projection may inspect the scalar only. Drop discards it and supplies
/// an empty result for either variant.
#[inline]
pub(crate) fn consume_scalar_maybe<T>(
    state: &mut InterpreterState,
    maybe_val: Value,
    default_val: Option<T>,
    maybe_tid: TypeId,
    project: impl FnOnce(Value) -> Option<T>,
) -> Option<T> {
    if !maybe_val.is_regular_ptr() || maybe_val.is_nil() {
        return None;
    }
    let backing = state.heap.exact_backing(maybe_val.as_ptr())?;
    let ptr = backing.owner?.cast::<super::super::super::heap::ObjectHeader>();
    let addr = ptr as usize;
    if (!state.cbgr_mutable_ptrs.is_empty() && state.cbgr_mutable_ptrs.contains(&addr))
        || state.heap.has_projections(addr)
    {
        return None;
    }
    // SAFETY: exact_backing supplied the live allocation's header.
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
        || backing.payload_size? != header.size as usize
    {
        return None;
    }
    // SAFETY: both the allocation and declared extent cover the tag and arity.
    let (tag, field_count) = unsafe {
        (backing.data.cast::<u32>().read(), backing.data.add(4).cast::<u32>().read())
    };
    if header.type_id != TypeId::MAYBE
        && header.type_id != maybe_tid
        && header.type_id.0 != 0x8000u32.saturating_add(tag)
    {
        return None;
    }
    let some_tag = verum_common::well_known_types::maybe_success_tag();
    let none_tag = verum_common::well_known_types::maybe_none_tag();
    let result = if tag == some_tag
        && field_count == 1
        && header.size as usize == 8 + std::mem::size_of::<Value>()
    {
        // SAFETY: the 16-byte payload includes the complete field at +8.
        let payload = unsafe { backing.data.add(8).cast::<Value>().read() };
        if !(payload.is_int()
            || payload.is_float()
            || payload.is_nan_float()
            || payload.is_bool()
            || payload.is_unit())
        {
            return None;
        }
        project(payload)?
    } else if tag == none_tag && field_count == 0 && header.size == 8 {
        default_val?
    } else {
        return None;
    };
    if state.config.typed_copy_limits.max_work
        < crate::drop_plan::DropPlan::flat_owner_work(field_count as usize)
    {
        return None;
    }
    // SAFETY: this is the unprojected owner of the checked scalar variant.
    // All refusals precede this point. No guest code ran during validation.
    unsafe {
        let owner = super::super::super::heap::Object::from_raw(ptr)?;
        state.heap.free(owner);
    }
    Some(result)
}
