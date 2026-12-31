//! Live CBGR and heap-layout validation for baseline JIT borrowed views (T6607):
//! - `&List<T>` / `&mut List<T>` (delegates to `list_storage::resolve_live_list_view`)
//! - `&[T; N]` / `&mut [T; N]` (live `TypeId::ARRAY` object, exact `N * 8` payload)
//! - `&Record` / `&mut Record` (live record object, exact `field_count * 8` payload)
//! - Derived `RecordFieldArray` (nested `[T; N]` or `List<T>` field read from a
//!   validated record parameter).
//!
//! Every view fails closed to `None` (lossless Tier-0 fallback) on stale
//! generations, epoch mismatches, missing READ/WRITE capabilities, active
//! projections, packed storage, wrong type IDs, or active autodiff tapes.

use super::super::super::heap;
use super::super::super::state::InterpreterState;
use super::{cbgr_helpers, list_storage};
use crate::instruction::Reg;
use crate::jit::verify::{VerifiedArrayViewParam, ViewKind};
use crate::jit::JitArrayView;
use crate::types::TypeId;
use crate::value::{Capabilities, Value};

fn autodiff_active(state: &InterpreterState) -> bool {
    state.scalar_recording.is_some()
        || state.hessian_input.is_some()
        || !state.grad_reg_nodes.is_empty()
}

fn resolve_live_fixed_array_object(
    state: &InterpreterState,
    value: Value,
    expected_len: u64,
    writable: bool,
) -> Option<(*mut u64, u64)> {
    // VBC codegen lowers `[val; N]` repeat literals via `NewList` + `ListPush`
    // (`TypeId::LIST`) and explicit array allocations via `NewArray` (`TypeId::ARRAY`).
    // Accept both canonical managed carriers once exact length (`== expected_len`)
    // and full CBGR read/write/unprojected invariants hold.
    if let Some((data, len)) = list_storage::resolve_live_list_view(state, value, writable) {
        return (len == expected_len).then_some((data, len));
    }
    if !value.is_regular_ptr() || value.is_nil() {
        return None;
    }
    let owner = value.as_ptr::<heap::ObjectHeader>();
    if owner.is_null() {
        return None;
    }
    if state.heap.projection_len(value).ok()?.is_some() {
        return None;
    }
    let required_bytes = usize::try_from(expected_len)
        .ok()?
        .checked_mul(std::mem::size_of::<Value>())?;
    // Single heap-directory probe proves both exact live membership and physical payload size.
    let bv = state
        .heap
        .backing_view_for(owner.cast::<u8>(), required_bytes);
    if bv.owner != Some(owner.cast::<u8>())
        || bv.payload_size != Some(required_bytes)
        || bv.data != owner.cast::<u8>().wrapping_add(heap::OBJECT_HEADER_SIZE)
    {
        return None;
    }
    // SAFETY: exact live heap membership verified by `bv.owner == Some(owner)`.
    let header = unsafe { &*owner };
    if header.type_id != TypeId::ARRAY
        || !header.is_valid()
        || header
            .flags
            .intersects(heap::ObjectFlags::VARIANT | heap::ObjectFlags::FREED)
        || (header.size as usize) != required_bytes
        || (header.capabilities & Capabilities::READ) == 0
    {
        return None;
    }
    if writable && (header.capabilities & Capabilities::WRITE) == 0 {
        return None;
    }
    if writable
        && (state.heap.has_projections(owner as usize)
            || state.source_heap_slots.contains_key(&(owner as usize)))
    {
        return None;
    }
    Some((bv.data.cast::<u64>(), expected_len))
}

fn resolve_live_fixed_array_view(
    state: &InterpreterState,
    receiver: Value,
    expected_len: u64,
    writable: bool,
) -> Option<(*mut u64, u64)> {
    if autodiff_active(state) {
        return None;
    }
    let place = cbgr_helpers::resolve_receiver_place(state, receiver).ok()?;
    if !place.capabilities.has(Capabilities::READ) {
        return None;
    }
    if writable {
        place.require_write().ok()?;
    }
    resolve_live_fixed_array_object(state, place.value, expected_len, writable)
}

fn resolve_live_record_view(
    state: &InterpreterState,
    receiver: Value,
    expected_type: TypeId,
    field_count: u16,
    writable: bool,
) -> Option<(*mut u64, u64)> {
    if autodiff_active(state) {
        return None;
    }
    let place = cbgr_helpers::resolve_receiver_place(state, receiver)
        .ok()?
        .into_record(state)
        .ok()?;
    if !place.capabilities.has(Capabilities::READ) {
        return None;
    }
    if writable {
        place.require_write().ok()?;
    }
    if state.heap.projection_len(place.value).ok()?.is_some() {
        return None;
    }
    if !place.value.is_regular_ptr() || place.value.is_nil() {
        return None;
    }
    let owner = place.value.as_ptr::<heap::ObjectHeader>();
    if owner.is_null() {
        return None;
    }
    let required_bytes = usize::from(field_count).checked_mul(std::mem::size_of::<Value>())?;
    // Single heap-directory probe proves both exact live membership and physical payload size.
    let bv = state
        .heap
        .backing_view_for(owner.cast::<u8>(), required_bytes);
    if bv.owner != Some(owner.cast::<u8>())
        || bv.payload_size != Some(required_bytes)
        || bv.data != owner.cast::<u8>().wrapping_add(heap::OBJECT_HEADER_SIZE)
    {
        return None;
    }
    // SAFETY: exact live heap membership verified by `bv.owner == Some(owner)`.
    let header = unsafe { &*owner };
    if header.type_id != expected_type
        || !header.is_valid()
        || header
            .flags
            .intersects(heap::ObjectFlags::VARIANT | heap::ObjectFlags::FREED)
        || (header.size as usize) != required_bytes
        || (header.capabilities & Capabilities::READ) == 0
    {
        return None;
    }
    if writable && (header.capabilities & Capabilities::WRITE) == 0 {
        return None;
    }
    if writable
        && (state.heap.has_projections(owner as usize)
            || state.source_heap_slots.contains_key(&(owner as usize)))
    {
        return None;
    }
    Some((bv.data.cast::<u64>(), u64::from(field_count)))
}

fn resolve_live_dynamic_array_view(
    state: &InterpreterState,
    receiver: Value,
    writable: bool,
) -> Option<(*mut u64, u64)> {
    if autodiff_active(state) {
        return None;
    }
    let place = cbgr_helpers::resolve_receiver_place(state, receiver).ok()?;
    if !place.capabilities.has(Capabilities::READ) {
        return None;
    }
    if writable {
        place.require_write().ok()?;
    }
    let value = place.value;
    if let Some((data, len)) = list_storage::resolve_live_list_view(state, value, writable) {
        return Some((data, len));
    }
    if !value.is_regular_ptr() || value.is_nil() {
        return None;
    }
    let owner = value.as_ptr::<heap::ObjectHeader>();
    if owner.is_null() {
        return None;
    }
    if state.heap.projection_len(value).ok()?.is_some() {
        return None;
    }
    let bv = state.heap.backing_view(owner.cast::<u8>());
    if bv.owner != Some(owner.cast::<u8>())
        || bv.data != owner.cast::<u8>().wrapping_add(heap::OBJECT_HEADER_SIZE)
    {
        return None;
    }
    // SAFETY: exact live heap membership verified by `bv.owner == Some(owner)`.
    let header = unsafe { &*owner };
    let slot_bytes = std::mem::size_of::<Value>();
    let payload_bytes = header.size as usize;
    if header.type_id != TypeId::ARRAY
        || !header.is_valid()
        || header
            .flags
            .intersects(heap::ObjectFlags::VARIANT | heap::ObjectFlags::FREED)
        || payload_bytes % slot_bytes != 0
        || bv.payload_size != Some(payload_bytes)
        || (header.capabilities & Capabilities::READ) == 0
    {
        return None;
    }
    if writable && (header.capabilities & Capabilities::WRITE) == 0 {
        return None;
    }
    if writable
        && (state.heap.has_projections(owner as usize)
            || state.source_heap_slots.contains_key(&(owner as usize)))
    {
        return None;
    }
    Some((bv.data.cast::<u64>(), (payload_bytes / slot_bytes) as u64))
}

/// Populate `out_views[0..view_params.len()]` with live CBGR-validated base
/// pointers and element counts. Parent `Record` views always precede derived
/// `RecordFieldArray` entries in `view_params`.
#[inline]
pub(crate) fn resolve_live_view_table(
    state: &InterpreterState,
    reg_base: u32,
    view_params: &[VerifiedArrayViewParam],
    out_views: &mut [JitArrayView],
) -> bool {
    resolve_live_view_table_at(state, reg_base, 0, view_params, out_views)
}

/// Same as [`resolve_live_view_table`], reading direct view arguments starting
/// at `Reg(param_offset + vp.param_idx)` in the caller's register window (T6607).
#[allow(dead_code)]
pub(crate) fn resolve_live_view_table_at(
    state: &InterpreterState,
    reg_base: u32,
    param_offset: u16,
    view_params: &[VerifiedArrayViewParam],
    out_views: &mut [JitArrayView],
) -> bool {
    resolve_live_view_table_with_receiver(state, reg_base, None, param_offset, view_params, out_views)
}

/// Resolve verified view parameters for either a direct `Call` (`receiver: None`,
/// reading `Reg(param_offset + vp.param_idx)`) or a `CallM` method call
/// (`receiver: Some(recv)` at `param_idx == 0`, followed by `Reg(param_offset + vp.param_idx - 1)`).
pub(crate) fn resolve_live_view_table_with_receiver(
    state: &InterpreterState,
    reg_base: u32,
    receiver: Option<Value>,
    param_offset: u16,
    view_params: &[VerifiedArrayViewParam],
    out_views: &mut [JitArrayView],
) -> bool {
    let read_param = |param_idx: u16| -> Value {
        match receiver {
            Some(recv) if param_idx == 0 => recv,
            Some(_) => state
                .registers
                .get(reg_base, Reg(param_offset.saturating_add(param_idx - 1))),
            None => state
                .registers
                .get(reg_base, Reg(param_offset.saturating_add(param_idx))),
        }
    };
    for vp in view_params {
        let slot = usize::from(vp.view_idx);
        if slot >= out_views.len() {
            return false;
        }
        let resolved = match vp.kind {
            ViewKind::List { .. } => {
                let val = read_param(vp.param_idx);
                list_storage::resolve_live_list_view(state, val, vp.writable)
            }
            ViewKind::FixedArray { length, .. } => {
                let val = read_param(vp.param_idx);
                resolve_live_fixed_array_view(state, val, length, vp.writable)
            }
            ViewKind::DynamicArray { .. } => {
                let val = read_param(vp.param_idx);
                resolve_live_dynamic_array_view(state, val, vp.writable)
            }
            ViewKind::Record {
                type_id,
                field_count,
            } => {
                let val = read_param(vp.param_idx);
                resolve_live_record_view(state, val, type_id, field_count, vp.writable)
            }
            ViewKind::RecordFieldArray {
                owner_view_idx,
                field_idx,
                fixed_len,
                ..
            } => {
                let parent_slot = usize::from(owner_view_idx);
                if parent_slot >= slot {
                    return false;
                }
                let parent = out_views[parent_slot];
                if parent.data.is_null() || u64::from(field_idx) >= parent.len {
                    return false;
                }
                // SAFETY: parent record view was validated live with `parent.len` Value slots.
                let field_val = unsafe {
                    parent
                        .data
                        .cast::<Value>()
                        .add(usize::from(field_idx))
                        .read_unaligned()
                };
                match fixed_len {
                    Some(n) => resolve_live_fixed_array_object(state, field_val, n, vp.writable),
                    None => list_storage::resolve_live_list_view(state, field_val, vp.writable),
                }
            }
        };
        let Some((data, len)) = resolved else {
            return false;
        };
        out_views[slot] = JitArrayView { data, len };
    }
    true
}
