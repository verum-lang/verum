//! Live CBGR and heap-layout validation for baseline JIT borrowed views (T6607):
//! - `&List<T>` / `&mut List<T>` (delegates to `list_storage::resolve_live_list_view`)
//! - `&[T; N]` / `&mut [T; N]` (direct array or repeated List, exact length N)
//! - `&Record` / `&mut Record` (live record object, exact `field_count * 8` payload)
//! - Derived `RecordFieldArray` (nested `[T; N]` or `List<T>` field read from a
//!   validated record parameter).
//!
//! Every view fails closed to `None` (lossless Tier-0 fallback) on stale
//! generations, epoch mismatches, missing READ/WRITE capabilities, active
//! projections, packed storage, wrong type IDs, or active autodiff tapes.

use super::super::super::heap;
use super::super::super::state::InterpreterState;
use super::{
    cbgr_helpers,
    list_storage::{self, ViewStorage},
};
use crate::instruction::Reg;
use crate::jit::JitArrayView;
use crate::jit::verify::{ArrayElemKind, VerifiedArrayViewParam, ViewKind};
use crate::types::TypeId;
use crate::value::{Capabilities, Value};

fn autodiff_active(state: &InterpreterState) -> bool {
    state.scalar_recording.is_some()
        || state.hessian_input.is_some()
        || !state.grad_reg_nodes.is_empty()
}

fn resolve_live_record_view<const GROUP: bool>(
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
    // A group has proved stability only for its own register loan. A
    // forwarded place may live in a slot written by an earlier reader.
    if (GROUP && place.reference.bits() != receiver.bits())
        || !place.capabilities.has(Capabilities::READ)
    {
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
    let required_bytes = usize::from(field_count).checked_mul(std::mem::size_of::<Value>())?;
    let bv = state.heap.exact_backing(place.value.as_ptr())?;
    let owner = bv.owner?.cast::<heap::ObjectHeader>();
    if bv.payload_size != Some(required_bytes) {
        return None;
    }
    // SAFETY: exact_backing returned a live object in the borrowed heap.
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
    resolve_table::<false>(
        state,
        reg_base,
        receiver,
        param_offset,
        view_params,
        out_views,
    )
}

/// Reader groups validate all views before the first guest write. Each
/// window starts with the same register loan or its already checked view.
pub(crate) fn resolve_reader_views(
    state: &InterpreterState,
    reg_base: u32,
    receiver: Option<Value>,
    param_offset: u16,
    view_params: &[VerifiedArrayViewParam],
    out_views: &mut [JitArrayView],
) -> bool {
    receiver.is_some_and(|r| r.is_cbgr_regref() && !r.cbgr_regref_is_mut())
        && resolve_table::<true>(
            state,
            reg_base,
            receiver,
            param_offset,
            view_params,
            out_views,
        )
}

fn resolve_table<const GROUP: bool>(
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
        if GROUP
            && (vp.writable
                || vp.param_idx != 0
                || !matches!(
                    (slot, vp.kind),
                    (0, ViewKind::Record { .. })
                        | (_, ViewKind::RecordFieldArray { owner_view_idx: 0, .. })
                ))
        {
            return false;
        }
        let resolved = match vp.kind {
            ViewKind::LocalOwned { .. } => {
                // Populated dynamically by `NewList`/`ListPush` inside the
                // native window; zero-initialize the descriptor slot at entry.
                out_views[slot] = JitArrayView::default();
                continue;
            }
            ViewKind::List { .. } => {
                let val = read_param(vp.param_idx);
                list_storage::resolve_live_list_view(state, val, vp.writable)
            }
            ViewKind::FixedArray { length, .. } => {
                array_view(state, read_param(vp.param_idx), Some(length), vp.writable)
            }
            ViewKind::DynamicArray { .. } => {
                array_view(state, read_param(vp.param_idx), None, vp.writable)
            }
            ViewKind::Record {
                type_id,
                field_count,
            } => {
                let val = read_param(vp.param_idx);
                resolve_live_record_view::<GROUP>(state, val, type_id, field_count, vp.writable)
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
                let shape = if let Some(length) = fixed_len {
                    ViewStorage::ArrayField { length }
                } else {
                    ViewStorage::List
                };
                list_storage::resolve_live_indexed_view::<GROUP>(state, field_val, shape, vp.writable)
            }
        };
        let Some((data, len)) = resolved else {
            return false;
        };
        out_views[slot] = JitArrayView { data, len };
    }
    true
}

/// Validate owners and resolve only newly appended views. A write into
/// another List's descriptor can invalidate a disjoint element range.
pub(crate) fn resolve_chain_owners(
    state: &InterpreterState,
    reg_base: u32,
    params: &[VerifiedArrayViewParam],
    prefix: usize,
    views: &mut [JitArrayView],
) -> bool {
    use crate::jit::verify::MAX_JIT_VIEWS;

    let Some(tail) = params.get(prefix..) else { return false };
    if params.len() != views.len() || params.len() > MAX_JIT_VIEWS {
        return false;
    }
    let writable = params.iter().any(|p| p.writable);
    if !writable && tail.is_empty() {
        return true;
    }

    let mut payloads = [0usize; MAX_JIT_VIEWS];
    for (i, p) in params.iter().enumerate() {
        if i < prefix && !writable {
            continue;
        }
        // Tail resolution must never overwrite a previously admitted
        // slot, even on an invalid table or incomplete tail.
        if usize::from(p.view_idx) != i
            || matches!(p.kind, ViewKind::LocalOwned { .. })
            || (writable && matches!(p.kind, ViewKind::RecordFieldArray { .. }))
        {
            return false;
        }
        let mut owner = state.registers.get(reg_base, Reg(p.param_idx));
        // Only the validated prefix may use a loan from an older frame.
        // The tail still requires a direct pointer before any resolution.
        if i < prefix && owner.is_cbgr_regref() {
            let Ok(Some(slot)) = cbgr_helpers::live_register_slot(state, owner) else {
                return false;
            };
            if !state.registers.direct_access() || slot >= reg_base {
                return false;
            }
            owner = state.registers.get_absolute(slot);
        }
        if !owner.is_regular_ptr() {
            return false;
        }
        let base = owner.as_ptr::<u8>();
        if state.cbgr_mutable_ptrs.contains(&base.addr()) {
            return false;
        }
        payloads[i] = base.wrapping_add(heap::OBJECT_HEADER_SIZE).addr();
    }
    if !tail.is_empty() && !resolve_live_view_table(state, reg_base, tail, views) {
        return false;
    }
    if !writable || params.len() < 2 {
        return true;
    }

    if params.len() == 2 {
        return !(params[0].writable && views[0].data.addr() == payloads[1]
            || params[1].writable && views[1].data.addr() == payloads[0]);
    }

    // Each prior owner and every prior writable backing start lie in
    // [lo, hi]. Keep even zero-length views in this descriptor check.
    let (mut lo, mut hi) = (usize::MAX, 0);
    for (i, p) in params.iter().enumerate() {
        let payload = payloads[i];
        let data = views[i].data.addr();
        let key = if p.writable { data } else { payload };
        let first = payload.min(key);
        let last = payload.max(key);
        if first <= hi && lo <= last {
            for j in 0..i {
                if (p.writable && payloads[j] == data)
                    || (params[j].writable && views[j].data.addr() == payload)
                {
                    return false;
                }
            }
        }
        lo = lo.min(first);
        hi = hi.max(last);
    }
    true
}

#[inline]
fn array_view(
    state: &InterpreterState,
    owner: Value,
    length: Option<u64>,
    writable: bool,
) -> Option<(*mut u64, u64)> {
    list_storage::resolve_live_indexed_view::<false>(
        state,
        owner,
        ViewStorage::Array { length },
        writable,
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GuardedViews {
    Rejected,
    HeadOnly,
    Joined,
}

/// Installation checked exact equality with the head, including any
/// extent specialized after the verifier proposed the guarded pair.
/// Resolve each register once for this invocation. An indirect loan can
/// still run the head, but must be checked again after its normal exit.
pub(crate) fn resolve_guarded_views(
    state: &InterpreterState,
    base: u32,
    params: &[VerifiedArrayViewParam],
    out: &mut [JitArrayView],
) -> GuardedViews {
    if params.len() > out.len() {
        return GuardedViews::Rejected;
    }
    let mut direct = state.registers.direct_access();
    for (slot, (p, view)) in params.iter().zip(out).enumerate() {
        if p.writable || usize::from(p.view_idx) != slot {
            return GuardedViews::Rejected;
        }
        let length = match p.kind {
            ViewKind::DynamicArray { .. } => None,
            ViewKind::FixedArray {
                elem: ArrayElemKind::Int | ArrayElemKind::Float,
                length,
            } => Some(length),
            _ => return GuardedViews::Rejected,
        };
        let owner = state.registers.get(base, Reg(p.param_idx));
        let Some((data, len)) = array_view(state, owner, length, false) else {
            return GuardedViews::Rejected;
        };
        *view = JitArrayView { data, len };
        direct = direct
            && owner.is_regular_ptr()
            && !state
                .cbgr_mutable_ptrs
                .contains(&owner.as_ptr::<u8>().addr());
    }
    if direct {
        GuardedViews::Joined
    } else {
        GuardedViews::HeadOnly
    }
}
