#![allow(missing_docs)]
//! Pure-Rust native JIT runtime bridge for typed non-scalar VBC operations (T6963).
//!
//! Invokes existing canonical Rust VBC runtime intrinsics directly from native
//! AArch64 and x86_64 (SysV & Win64) JIT regions without C/C++ shims, without
//! a second execution engine, and without duplicating operation semantics:
//!
//! 1. **Pre-effect guards**: verifies cancellation, timeout, metered budget,
//!    and autodiff taping BEFORE any heap allocation or mutation; any refusal
//!    returns [`BRIDGE_DEOPT_AT_PC`] with zero effects committed.
//! 2. **Canonical execution**: delegates directly to the shared Rust intrinsic
//!    (`list_storage::fill_scalar_values`).
//! 3. **Exact continuation**:
//!    - [`BRIDGE_OK`] (`0`): effects committed and all live `JitArrayView` slots
//!      re-validated in place (reflecting any relocation or length change);
//!      native execution continues immediately at `next_pc`.
//!    - [`BRIDGE_DEOPT_NEXT_PC`] (`1`): effects committed, but at least one
//!      view could not be re-validated; deopt to Tier-0 at `next_pc` without
//!      re-executing the operation.
//!    - [`BRIDGE_ERROR`] (`2`): typed `InterpreterError` stored in
//!      [`JitRuntimeContext::pending_error`] with exact failing PC and opcode;
//!      routed through `handle_dispatch_error` for full `try/recover` parity.
//!    - [`BRIDGE_DEOPT_AT_PC`] (`3`): pre-effect bailout to Tier-0 at `vbc_pc`.

use std::sync::atomic::Ordering;
use std::time::Instant;

use super::{InterpreterError, InterpreterState, JitArrayView};
use super::verify::{ScalarSlotKind, VerifiedArrayViewParam};
use crate::instruction::{Opcode, Reg};
use crate::interpreter::dispatch_table::handlers::{
    cbgr, exceptions, jit_views, list_storage, map_probe, text_storage,
};
use crate::module::{ConstId, FunctionId};
use crate::types::TypeId;
use crate::value::Value;

/// Runtime operation succeeded and all live views refreshed cleanly; continue
/// executing native machine code at `next_pc`.
pub const BRIDGE_OK: u32 = 0;

/// Runtime operation committed its effects, but at least one live view could
/// not be re-validated; deopt cleanly to Tier-0 at `next_pc` (never re-run).
pub const BRIDGE_DEOPT_NEXT_PC: u32 = 1;

/// Runtime operation failed with a typed [`InterpreterError`] stored in
/// [`JitRuntimeContext::pending_error`]; exit with `STATUS_RUNTIME_ERROR` and
/// route directly into `handle_dispatch_error`.
pub const BRIDGE_ERROR: u32 = 2;

/// Pre-effect bailout (cancellation, timeout, budget, or active autodiff);
/// zero effects committed; deopt cleanly to Tier-0 at `vbc_pc`.
pub const BRIDGE_DEOPT_AT_PC: u32 = 3;

const ELEM_KIND_INT: u8 = 0;
const ELEM_KIND_FLOAT: u8 = 1;
const ELEM_KIND_BOOL: u8 = 2;
const ELEM_KIND_UNIT: u8 = 3;
const ELEM_KIND_TAGGED: u8 = 4;

/// Provenance of a frame-local scalar list created by `jit_rt_new_list` inside
/// a whole-function native JIT window (Wave 5C-3B).
#[derive(Clone, Copy)]
pub(crate) struct LocalListProvenance {
    pub after_new_pc: u32,
    pub root_reg: Reg,
    pub owner_ptr: *mut u8,
    pub backing_ptr: *mut u8,
    pub cap: usize,
}

impl Default for LocalListProvenance {
    #[inline]
    fn default() -> Self {
        Self {
            after_new_pc: 0,
            root_reg: Reg(0),
            owner_ptr: std::ptr::null_mut(),
            backing_ptr: std::ptr::null_mut(),
            cap: 0,
        }
    }
}

/// Maximum fields in a locally constructed record tracked for return handoff
/// (matches `transient::MAX_RECORD_FIELDS`).
const MAX_LOCAL_RECORD_FIELDS: usize = 8;

/// Maximum simultaneously live locally owned records tracked inside one
/// native window (for `jit_rt_call_native_ref_owner` and `jit_rt_drop_owned_record`).
const MAX_LOCAL_RECORDS: usize = 4;

/// Provenance of a locally constructed or returned concrete record tracked
/// inside a native JIT window (for `Locals::transferred` handoff, O(1)
/// borrowed-record view construction, and deterministic `DropTyped` reclamation).
#[derive(Clone, Copy)]
pub(crate) struct LocalRecordProvenance {
    pub type_id: TypeId,
    pub record_ptr: *mut u8,
    pub field_count: usize,
    pub fields: [Option<(*mut u8, *mut u8, usize)>; MAX_LOCAL_RECORD_FIELDS],
}

impl LocalRecordProvenance {
    #[inline]
    fn new(type_id: TypeId, record_ptr: *mut u8, field_count: usize) -> Self {
        Self {
            type_id,
            record_ptr,
            field_count,
            fields: [None; MAX_LOCAL_RECORD_FIELDS],
        }
    }
}

/// Concrete Extended::CloneTyped<Text>, never a bitwise Move of a heap owner.
/// Returns a separately droppable word in out_value. Native writeback and
/// instruction retirement remain the caller's responsibility.
pub(crate) const TEXT_OP_CLONE: u8 = 6;

/// Runtime text sub-operation tags packed into `jit_rt_text_op`'s `packed_meta` (T6978).
pub(crate) const TEXT_OP_TRIM: u8 = 0;
pub(crate) const TEXT_OP_HAS_PREFIX: u8 = 1;
pub(crate) const TEXT_OP_HAS_SUFFIX: u8 = 2;
pub(crate) const TEXT_OP_EQ: u8 = 3;
pub(crate) const TEXT_OP_BYTE_LEN: u8 = 4;
pub(crate) const TEXT_OP_INT_TO_TEXT: u8 = 5;
pub(crate) const TEXT_OP_CONCAT: u8 = 7;
pub(crate) const TEXT_OP_SPLIT: u8 = 8;

/// Runtime list sub-operation tags packed into `jit_rt_list_op`'s `packed_meta` (T6999).
pub(crate) const LIST_OP_LEN: u8 = 0;
pub(crate) const LIST_OP_GET: u8 = 1;

/// Per-cache telemetry for native JIT runtime bridge executions (T6963).
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct RuntimeBridgeStats {
    /// Total runtime operation calls invoked from native JIT regions.
    pub runtime_calls: u64,
    /// Runtime calls that continued natively at `next_pc` without Tier-0 re-entry.
    pub native_continuations: u64,
    /// Runtime calls that re-entered Tier-0 (`BRIDGE_DEOPT_AT_PC` or `BRIDGE_DEOPT_NEXT_PC`).
    pub reentries: u64,
    /// Runtime calls that raised a typed `InterpreterError` (`BRIDGE_ERROR`).
    pub errors: u64,
    /// Runtime calls that resized/relocated a backing buffer and refreshed views.
    pub relocations: u64,
    /// Total backing payload bytes allocated by runtime bridge calls.
    pub allocated_bytes: u64,
}

impl RuntimeBridgeStats {
    #[inline]
    pub fn merge(&mut self, other: Self) {
        self.runtime_calls = self.runtime_calls.saturating_add(other.runtime_calls);
        self.native_continuations = self
            .native_continuations
            .saturating_add(other.native_continuations);
        self.reentries = self.reentries.saturating_add(other.reentries);
        self.errors = self.errors.saturating_add(other.errors);
        self.relocations = self.relocations.saturating_add(other.relocations);
        self.allocated_bytes = self.allocated_bytes.saturating_add(other.allocated_bytes);
    }
}

/// Window-scoped validated read-only `Text` byte-slice cache entry (T6978).
///
/// Only populated from canonical `TextStorage::checked` + `read_extent` (or
/// freshly allocated `TEXT_INLINE` from `trim_checked_with_slice`) inside the
/// current native window. Slot 0 caches the most recent non-literal heap
/// `Text` (invalidated before every `DropTyped` or `ListFill`); Slot 1 caches
/// an immutable `MODULE_LITERAL` heap `Text` whose `validate_release` succeeded
/// (with `const_id != u32::MAX` when loaded via `jit_rt_load_const`).
/// Never outlives a single native window.
///
/// Invariant: `bits == 0` ALWAYS means empty/unpopulated because every valid
/// heap pointer `Value` carries a non-zero NaN-box pointer tag.
#[derive(Clone, Copy)]
#[repr(C)]
pub(crate) struct CachedTextSlice {
    pub bits: u64,
    pub data: *const u8,
    pub len: usize,
    pub const_id: u32,
    pub is_module_literal: u8,
    pub _pad: [u8; 3],
}

impl Default for CachedTextSlice {
    #[inline]
    fn default() -> Self {
        Self {
            bits: 0,
            data: std::ptr::null(),
            len: 0,
            const_id: u32::MAX,
            is_module_literal: 0,
            _pad: [0; 3],
        }
    }
}

/// Window-scoped validated read-only `List` backing cache entry (T6999).
///
/// Populated only from freshly published `Text.split` (`SplitOutput::publish_with_view`)
/// or verified `list_storage::resolve_live_list_view(state, val, false)` inside
/// the current native window. Invalidated before any `ListFill` or `DropTyped(List<Text>)`.
/// Invariant: `bits == 0` ALWAYS means empty/unpopulated because every live
/// heap pointer `Value` carries a non-zero NaN-box pointer tag.
#[derive(Clone, Copy)]
#[repr(C)]
pub(crate) struct CachedListSlice {
    pub bits: u64,
    pub data: *const u64,
    pub len: usize,
}

impl Default for CachedListSlice {
    #[inline]
    fn default() -> Self {
        Self {
            bits: 0,
            data: std::ptr::null(),
            len: 0,
        }
    }
}

/// Fusion mode for a verified [`DirectMethodEntry`] (T6999).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DirectMethodFusion {
    /// Single unfused `MapGet`, `MapInsert`, `MaybeUnwrapOr`, or `MaybeUnwrap`.
    Single,
    /// Fused `RefLocal + SetCallWitness + CallM(Map.insert) + DropTyped(Maybe<Scalar>)`.
    /// Retires `dst_reg` to `Unit` directly; the trailing `DropTyped` is a no-op.
    MapInsertDiscard { dst_reg: u16 },
    /// Fused `SetCallWitness + CallM(Map.get) + [0..=2 scalar default ops] + SetCallWitness + CallM(Maybe.unwrap_or)`.
    /// Retires the dead intermediate `maybe_reg` to `Unit` and returns the unboxed scalar directly.
    MapGetUnwrapOr {
        default_const: Option<i64>,
        default_reg: u16,
        maybe_reg: u16,
    },
}

/// Verified direct stdlib method descriptor attached to a compiled OSR region
/// (T6999). Indexed by `spec_idx` in `jit_rt_direct_method` so all 4 method
/// shapes (`Map.get`, `Map.insert`, `Maybe.unwrap_or`, `Maybe.unwrap`) share
/// the uniform 4-register ABI across AArch64, SysV AMD64, and Win64.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DirectMethodEntry {
    pub kind: map_probe::DirectMethodKind,
    pub fusion: DirectMethodFusion,
    pub val_kind: ScalarSlotKind,
    /// Owning receiver register (`RefLocal.src` for `MapInsert`, `Map.get`
    /// receiver for `MapGet`/`MapGetUnwrapOr`, `CallM.receiver` for others).
    pub recv_reg: u16,
    /// First argument register (`key_reg` for `MapGet`/`MapGetUnwrapOr`/`MapInsert`,
    /// `default_reg` for `MaybeUnwrapOr`, unused `0` for `MaybeUnwrap`).
    pub arg0_reg: u16,
    /// Exact pre-sequence VBC PC (`RefLocal` for `MapInsert`, `SetCallWitness`
    /// for `MapGet`/`MaybeUnwrapOr`/`MaybeUnwrap`) to resume on pre-effect deopt.
    pub resume_pc: u32,
    /// Exact `CallM` VBC PC reported on runtime error.
    pub call_pc: u32,
    /// Number of VBC instructions from `resume_idx` through `call_idx` inclusive.
    pub step_count: u8,
}

/// Live VM bridge state passed as the 7th parameter to `JitEntryFn`.
/// Allocated on the Rust caller's stack for the duration of one native window.
///
/// `out_value` is pinned at byte offset `0`, followed immediately by
/// `text_cache: [CachedTextSlice; 2]`, `list_cache: CachedListSlice`, and
/// `has_slow_guards: u8` at compile-time verified offsets so native AArch64 and
/// x86_64 fast-paths inspect cached verified slices without an `extern "C"`
/// callout when unmetered and free of cancel/timeout/autodiff guards.
#[repr(C)]
pub(crate) struct JitRuntimeContext {
    pub out_value: i64,
    pub text_cache: [CachedTextSlice; 2],
    pub list_cache: CachedListSlice,
    pub has_slow_guards: u8,
    pub local_list_caps: [u64; super::verify::MAX_JIT_VIEWS],
    pub local_list_hdrs: [*mut u64; super::verify::MAX_JIT_VIEWS],
    pub state: *mut InterpreterState,
    pub reg_base: u32,
    pub regs_ptr: *mut i64,
    pub regs_len: usize,
    pub jit_slots: *const super::JitSlot,
    pub jit_slots_len: usize,
    pub direct_methods: *const DirectMethodEntry,
    pub direct_methods_len: usize,
    pub views: *mut JitArrayView,
    pub view_params: *const VerifiedArrayViewParam,
    pub view_count: usize,
    pub max_instructions: u64,
    pub before_global_count: u64,
    pub retired_ptr: *const u64,
    pub metered: bool,
    pub timeout_deadline: Option<Instant>,
    pub pending_error: Option<InterpreterError>,
    pub pending_error_pc: u32,
    pub pending_error_opcode: u8,
    pub stats: RuntimeBridgeStats,
    pub local_list_meta: [LocalListProvenance; super::verify::MAX_JIT_VIEWS],
    pub local_records: [Option<LocalRecordProvenance>; MAX_LOCAL_RECORDS],
    pub last_cloned_array: Option<(*mut u8, *mut u8, usize)>,
    pub map_probe_hint: map_probe::MapProbeHint,
}

pub(crate) const CTX_OFF_SLOT0_BITS: usize = std::mem::offset_of!(JitRuntimeContext, text_cache);
pub(crate) const CTX_OFF_SLOT0_DATA: usize =
    CTX_OFF_SLOT0_BITS + std::mem::offset_of!(CachedTextSlice, data);
pub(crate) const CTX_OFF_SLOT0_LEN: usize =
    CTX_OFF_SLOT0_BITS + std::mem::offset_of!(CachedTextSlice, len);
pub(crate) const CTX_OFF_SLOT1_BITS: usize =
    CTX_OFF_SLOT0_BITS + std::mem::size_of::<CachedTextSlice>();
pub(crate) const CTX_OFF_SLOT1_DATA: usize =
    CTX_OFF_SLOT1_BITS + std::mem::offset_of!(CachedTextSlice, data);
pub(crate) const CTX_OFF_SLOT1_LEN: usize =
    CTX_OFF_SLOT1_BITS + std::mem::offset_of!(CachedTextSlice, len);
pub(crate) const CTX_OFF_SLOT1_CONST_ID: usize =
    CTX_OFF_SLOT1_BITS + std::mem::offset_of!(CachedTextSlice, const_id);
pub(crate) const CTX_OFF_LIST_BITS: usize = std::mem::offset_of!(JitRuntimeContext, list_cache);
pub(crate) const CTX_OFF_LIST_DATA: usize =
    CTX_OFF_LIST_BITS + std::mem::offset_of!(CachedListSlice, data);
pub(crate) const CTX_OFF_LIST_LEN: usize =
    CTX_OFF_LIST_BITS + std::mem::offset_of!(CachedListSlice, len);
pub(crate) const CTX_OFF_HAS_SLOW_GUARDS: usize =
    std::mem::offset_of!(JitRuntimeContext, has_slow_guards);
pub(crate) const CTX_OFF_LOCAL_LIST_CAPS: usize =
    std::mem::offset_of!(JitRuntimeContext, local_list_caps);
pub(crate) const CTX_OFF_LOCAL_LIST_HDRS: usize =
    std::mem::offset_of!(JitRuntimeContext, local_list_hdrs);

const _: () = assert!(std::mem::offset_of!(JitRuntimeContext, out_value) == 0);
const _: () = assert!(std::mem::size_of::<CachedTextSlice>() == 32);
const _: () = assert!(std::mem::size_of::<CachedListSlice>() == 24);
const _: () = assert!(CTX_OFF_SLOT0_BITS % 8 == 0);
const _: () = assert!(CTX_OFF_SLOT1_BITS % 8 == 0);
const _: () = assert!(CTX_OFF_SLOT1_CONST_ID % 4 == 0);
const _: () = assert!(CTX_OFF_LIST_BITS % 8 == 0);
const _: () = assert!(CTX_OFF_LIST_DATA % 8 == 0);
const _: () = assert!(CTX_OFF_LIST_LEN % 8 == 0);
const _: () = assert!(CTX_OFF_LOCAL_LIST_CAPS % 8 == 0);
const _: () = assert!(CTX_OFF_LOCAL_LIST_HDRS % 8 == 0);

impl JitRuntimeContext {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        state: &mut InterpreterState,
        reg_base: u32,
        jit_slots: &[super::JitSlot],
        direct_methods: &[DirectMethodEntry],
        views: &mut [JitArrayView],
        view_params: &[VerifiedArrayViewParam],
        max_instructions: u64,
        before_global_count: u64,
        metered: bool,
        timeout_deadline: Option<Instant>,
    ) -> Self {
        debug_assert_eq!(views.len(), view_params.len());
        let has_slow_guards = u8::from(
            metered
                || timeout_deadline.is_some()
                || state.config.cancel_flag.is_some()
                || state.scalar_recording.is_some()
                || state.hessian_input.is_some()
                || !state.grad_reg_nodes.is_empty(),
        );
        Self {
            out_value: 0,
            text_cache: [CachedTextSlice::default(); 2],
            list_cache: CachedListSlice::default(),
            has_slow_guards,
            local_list_caps: [0; super::verify::MAX_JIT_VIEWS],
            local_list_hdrs: [std::ptr::null_mut(); super::verify::MAX_JIT_VIEWS],
            state: std::ptr::from_mut(state),
            reg_base,
            regs_ptr: std::ptr::null_mut(),
            regs_len: 0,
            jit_slots: if jit_slots.is_empty() {
                std::ptr::null()
            } else {
                jit_slots.as_ptr()
            },
            jit_slots_len: jit_slots.len(),
            direct_methods: if direct_methods.is_empty() {
                std::ptr::null()
            } else {
                direct_methods.as_ptr()
            },
            direct_methods_len: direct_methods.len(),
            views: if views.is_empty() {
                std::ptr::null_mut()
            } else {
                views.as_mut_ptr()
            },
            view_params: if view_params.is_empty() {
                std::ptr::null()
            } else {
                view_params.as_ptr()
            },
            view_count: view_params.len(),
            max_instructions,
            before_global_count,
            retired_ptr: std::ptr::null(),
            metered,
            timeout_deadline,
            pending_error: None,
            pending_error_pc: 0,
            pending_error_opcode: 0,
            stats: RuntimeBridgeStats::default(),
            local_list_meta: [LocalListProvenance::default(); super::verify::MAX_JIT_VIEWS],
            local_records: [None; MAX_LOCAL_RECORDS],
            last_cloned_array: None,
            map_probe_hint: map_probe::MapProbeHint::default(),
        }
    }

    #[inline]
    pub(crate) fn push_local_record(&mut self, rec: LocalRecordProvenance) {
        for slot in &mut self.local_records {
            if slot.is_none() {
                *slot = Some(rec);
                return;
            }
        }
        // Bounded FIFO rotation if all 4 slots are occupied.
        self.local_records.rotate_left(1);
        self.local_records[MAX_LOCAL_RECORDS - 1] = Some(rec);
    }

    #[inline]
    pub(crate) fn find_local_record(&self, addr: usize) -> Option<&LocalRecordProvenance> {
        self.local_records
            .iter()
            .flatten()
            .find(|r| !r.record_ptr.is_null() && r.record_ptr.addr() == addr)
    }

    #[inline]
    pub(crate) fn find_local_record_mut(
        &mut self,
        addr: usize,
    ) -> Option<&mut LocalRecordProvenance> {
        self.local_records
            .iter_mut()
            .flatten()
            .find(|r| !r.record_ptr.is_null() && r.record_ptr.addr() == addr)
    }

    #[inline]
    pub(crate) fn take_local_record(&mut self, addr: usize) -> Option<LocalRecordProvenance> {
        for slot in &mut self.local_records {
            if let Some(rec) = *slot
                && !rec.record_ptr.is_null()
                && rec.record_ptr.addr() == addr
            {
                *slot = None;
                return Some(rec);
            }
        }
        None
    }

    /// Hand off a freshly constructed local record or local fixed scalar array
    /// returned from a whole-function native JIT call to the caller frame's
    /// `Locals` ownership tracker (`Records` / `Returns`), preserving exact
    /// bounded-heap reclamation across loops without tracing GC.
    pub(crate) fn handoff_native_return(&self, state: &mut InterpreterState, result: Value) {
        use crate::interpreter::dispatch_table::handlers::memory_collections::Locals;
        use crate::interpreter::heap::OBJECT_HEADER_SIZE;

        if !result.is_regular_ptr() {
            return;
        }
        let result_addr = result.as_ptr::<u8>().addr();
        if let Some(&rec) = self.find_local_record(result_addr) {
            if let Some(record_obj) = state
                .heap
                .get_object(rec.record_ptr.wrapping_add(OBJECT_HEADER_SIZE))
            {
                let mut field_objs: [Option<(crate::interpreter::heap::Object, crate::interpreter::heap::Object, usize)>;
                    MAX_LOCAL_RECORD_FIELDS] = [const { None }; MAX_LOCAL_RECORD_FIELDS];
                for (dst, entry) in field_objs
                    .iter_mut()
                    .zip(rec.fields.iter().take(rec.field_count))
                {
                    if let Some((owner_ptr, backing_ptr, len)) = *entry
                        && let Some(owner_obj) =
                            state.heap.get_object(owner_ptr.wrapping_add(OBJECT_HEADER_SIZE))
                        && let Some(backing_obj) =
                            state.heap.get_object(backing_ptr.wrapping_add(OBJECT_HEADER_SIZE))
                    {
                        *dst = Some((owner_obj, backing_obj, len));
                    }
                }
                let _ = Locals::handoff_native_returned_record(
                    state,
                    &record_obj,
                    &field_objs[..rec.field_count],
                );
            }
            return;
        }
        for meta in &self.local_list_meta {
            if !meta.owner_ptr.is_null()
                && !meta.backing_ptr.is_null()
                && meta.owner_ptr.addr() == result_addr
            {
                if let Some(owner_obj) = state
                    .heap
                    .get_object(meta.owner_ptr.wrapping_add(OBJECT_HEADER_SIZE))
                    && let Some(backing_obj) = state
                        .heap
                        .get_object(meta.backing_ptr.wrapping_add(OBJECT_HEADER_SIZE))
                {
                    let _ = Locals::handoff_native_returned_array(
                        state,
                        meta.root_reg,
                        meta.after_new_pc,
                        meta.cap,
                        &owner_obj,
                        &backing_obj,
                        result,
                    );
                }
                return;
            }
        }
    }
}

/// Packs `(list_param_reg, val_reg, elem_kind, vbc_pc)` into one 64-bit register
/// argument so `jit_rt_list_fill` fits inside the 4-register ABI on AArch64
/// (`X0..X3`), SysV AMD64 (`RDI..RCX`), and Win64 (`RCX..R9`).
#[inline]
pub(crate) fn pack_list_fill_meta(
    list_param_reg: u16,
    val_reg: u16,
    elem_kind: ScalarSlotKind,
    vbc_pc: u32,
) -> Option<u64> {
    if list_param_reg > u16::from(u8::MAX) || val_reg > u16::from(u8::MAX) {
        return None;
    }
    let elem_tag = match elem_kind {
        ScalarSlotKind::Int => ELEM_KIND_INT,
        ScalarSlotKind::Float => ELEM_KIND_FLOAT,
        ScalarSlotKind::Bool => ELEM_KIND_BOOL,
        ScalarSlotKind::Unit => ELEM_KIND_UNIT,
        _ => return None,
    };
    Some(
        u64::from(list_param_reg as u8)
            | (u64::from(val_reg as u8) << 8)
            | (u64::from(elem_tag) << 16)
            | (u64::from(vbc_pc) << 32),
    )
}

/// Pure-Rust runtime bridge trampoline for `MemExtended::ListFill` (0x3C, VBC 2.166).
///
/// 4-register ABI across all targets:
/// - arg0: `ctx: *mut JitRuntimeContext`
/// - arg1: `packed_meta: u64` (`list_param_reg[0..8] | val_reg[8..16] | elem_tag[16..20] | vbc_pc[32..64]`)
/// - arg2: `elem_raw: i64` (unboxed scalar bits matching `elem_tag`)
/// - arg3: `count_raw: i64` (unboxed `Int` element count)
/// - return: `BRIDGE_OK` (0), `BRIDGE_DEOPT_NEXT_PC` (1), `BRIDGE_ERROR` (2), or `BRIDGE_DEOPT_AT_PC` (3).
pub(crate) unsafe extern "C" fn jit_rt_list_fill(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    elem_raw: i64,
    count_raw: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`
    // created by `execute_live_frame` / `execute_live_osr_loop` for this window.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for the duration of this native window.
    let state = unsafe { &mut *ctx.state };

    // 1. Pre-effect guards: cancellation, timeout, metered budget, autodiff taping.
    if state
        .config
        .cancel_flag
        .as_ref()
        .is_some_and(|flag| flag.load(Ordering::Relaxed))
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    if ctx
        .timeout_deadline
        .is_some_and(|deadline| Instant::now() >= deadline)
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    if ctx.metered {
        let retired_so_far = if ctx.retired_ptr.is_null() {
            0
        } else {
            // SAFETY: `retired_ptr` points to the caller's live `retired: u64`.
            unsafe { *ctx.retired_ptr }
        };
        if ctx
            .before_global_count
            .saturating_add(retired_so_far)
            .saturating_add(1)
            > ctx.max_instructions
        {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
    }
    if state.scalar_recording.is_some()
        || state.hessian_input.is_some()
        || !state.grad_reg_nodes.is_empty()
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }

    // 2. Unpack operands and construct exact tagged Values.
    let list_param_reg = (packed_meta & 0xFF) as u16;
    let val_reg = ((packed_meta >> 8) & 0xFF) as u16;
    let elem_tag = ((packed_meta >> 16) & 0xF) as u8;
    let vbc_pc = (packed_meta >> 32) as u32;

    let elem_val = match elem_tag {
        ELEM_KIND_INT => {
            use crate::value::{MAX_SMALL_INT, MIN_SMALL_INT};

            if (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&elem_raw) {
                Value::from_i64(elem_raw)
            } else {
                // The source may have changed in the native register file.
                // Reuse only the exact live i64, otherwise resume before the
                // fill and let ordinary restoration handle table capacity.
                let old = state.registers.get(ctx.reg_base, Reg(val_reg));
                if old.try_as_u64_bits() != Some(elem_raw as u64) {
                    ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                    return BRIDGE_DEOPT_AT_PC;
                }
                old
            }
        }
        ELEM_KIND_FLOAT => Value::from_f64(f64::from_bits(elem_raw as u64)),
        ELEM_KIND_BOOL => Value::from_bool(elem_raw != 0),
        ELEM_KIND_UNIT => Value::unit(),
        _ => {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
    };
    let list_val = state.registers.get(ctx.reg_base, Reg(list_param_reg));

    // Invalidate window-scoped text and list caches before any heap mutation.
    ctx.text_cache = [CachedTextSlice::default(); 2];
    ctx.list_cache = CachedListSlice::default();

    // 3. Execute the single canonical Rust VBC intrinsic (zero C shim, zero second engine).
    //    Active reverse/Hessian autodiff taping was already rejected pre-effect above.
    match list_storage::fill_scalar_values(state, list_val, elem_val, Some(count_raw)) {
        Err(error) => {
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            ctx.stats.errors = ctx.stats.errors.saturating_add(1);
            ctx.pending_error = Some(error);
            ctx.pending_error_pc = vbc_pc;
            ctx.pending_error_opcode = Opcode::MemExtended as u8;
            BRIDGE_ERROR
        }
        Ok(outcome) => {
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            if outcome.relocated {
                ctx.stats.relocations = ctx.stats.relocations.saturating_add(1);
            }
            ctx.stats.allocated_bytes = ctx
                .stats
                .allocated_bytes
                .saturating_add(outcome.allocated_bytes);

            // 4. Re-validate and refresh ALL live views in place (both relocated
            //    buffers and updated lengths, including any aliased list views).
            let views_ok = if ctx.view_count == 0 {
                true
            } else if ctx.views.is_null() || ctx.view_params.is_null() {
                false
            } else {
                // SAFETY: `view_params` and `views` have `ctx.view_count` live entries
                // pinned on the caller's stack for this native invocation.
                let params = unsafe { std::slice::from_raw_parts(ctx.view_params, ctx.view_count) };
                let views = unsafe { std::slice::from_raw_parts_mut(ctx.views, ctx.view_count) };
                jit_views::resolve_live_view_table(state, ctx.reg_base, params, views)
            };

            if views_ok {
                ctx.stats.native_continuations =
                    ctx.stats.native_continuations.saturating_add(1);
                BRIDGE_OK
            } else {
                ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                BRIDGE_DEOPT_NEXT_PC
            }
        }
    }
}

/// Shared pre-effect guard for all runtime bridge trampolines: verifies
/// cancellation, timeout, metered budget, and active autodiff taping BEFORE
/// any guest mutation, allocation, or handler push.
#[inline(always)]
fn pre_effect_guard(ctx: &mut JitRuntimeContext, state: &InterpreterState) -> bool {
    if ctx.has_slow_guards == 0 {
        return true;
    }
    pre_effect_guard_slow(ctx, state)
}

#[cold]
#[inline(never)]
fn pre_effect_guard_slow(ctx: &mut JitRuntimeContext, state: &InterpreterState) -> bool {
    if state
        .config
        .cancel_flag
        .as_ref()
        .is_some_and(|flag| flag.load(Ordering::Relaxed))
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return false;
    }
    if ctx
        .timeout_deadline
        .is_some_and(|deadline| Instant::now() >= deadline)
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return false;
    }
    if ctx.metered {
        let retired_so_far = if ctx.retired_ptr.is_null() {
            0
        } else {
            // SAFETY: `retired_ptr` points to the caller's live `retired: u64`.
            unsafe { *ctx.retired_ptr }
        };
        if ctx
            .before_global_count
            .saturating_add(retired_so_far)
            .saturating_add(1)
            > ctx.max_instructions
        {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return false;
        }
    }
    if state.scalar_recording.is_some()
        || state.hessian_input.is_some()
        || !state.grad_reg_nodes.is_empty()
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return false;
    }
    true
}

#[inline]
pub(crate) fn pack_pc_meta(tag: u16, vbc_pc: u32) -> u64 {
    u64::from(tag) | (u64::from(vbc_pc) << 32)
}

#[inline]
fn bridge_err(
    ctx: &mut JitRuntimeContext,
    vbc_pc: u32,
    opcode: Opcode,
    error: InterpreterError,
) -> u32 {
    ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
    ctx.stats.errors = ctx.stats.errors.saturating_add(1);
    ctx.pending_error = Some(error);
    ctx.pending_error_pc = vbc_pc;
    ctx.pending_error_opcode = opcode as u8;
    BRIDGE_ERROR
}

/// Pure-Rust runtime bridge trampoline for `LoadK` of heap `Constant::String`
/// literals (`> 6` UTF-8 bytes) via canonical `dispatch_table::load_constant` (T6978).
///
/// Writes the resulting raw 64-bit NaN-boxed `Value` bits to `ctx.out_value`.
pub(crate) unsafe extern "C" fn jit_rt_load_const(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    const_id_raw: i64,
    _unused: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    let vbc_pc = (packed_meta >> 32) as u32;
    state.call_stack.set_pc(vbc_pc);
    let const_id = const_id_raw as u32;
    match crate::interpreter::dispatch_table::load_constant(state, ConstId(const_id)) {
        Ok(val) => {
            // Prime Slot 1 when `val` is a verified immutable `MODULE_LITERAL`
            // so repeated `LoadK`, `HasPrefix`, and `DropTyped` inside hot loops
            // hit native inline fast-paths without re-entering Rust.
            if val.is_regular_ptr()
                && !val.is_nil()
                && let Ok(storage) = text_storage::TextStorage::checked(state, val)
                && storage.read_extent(state).is_ok()
                && storage
                    .object
                    .header()
                    .flags
                    .contains(crate::interpreter::ObjectFlags::MODULE_LITERAL)
                && storage.validate_release(state).is_ok()
            {
                ctx.text_cache[1] = CachedTextSlice {
                    bits: val.to_bits(),
                    data: storage.data,
                    len: storage.len,
                    const_id,
                    is_module_literal: 1,
                    _pad: [0; 3],
                };
            }
            ctx.out_value = val.to_bits() as i64;
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
            BRIDGE_OK
        }
        Err(err) => bridge_err(ctx, vbc_pc, Opcode::LoadK, err),
    }
}

/// Pure-Rust runtime bridge trampoline for checked `TextExtended` operations
/// (`Trim`, `HasPrefix`, `HasSuffix`, `Eq`, `ByteLen`, `IntToText`).
///
/// Delegates directly to canonical `text_storage::*` helpers and writes the
/// resulting 64-bit word (raw `TaggedValue` bits for `Trim` and `IntToText`, `0`/`1` `Bool`
/// for predicates, `i64` length for `ByteLen`) into `ctx.out_value`.
pub(crate) unsafe extern "C" fn jit_rt_text_op(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    arg_a: i64,
    arg_b: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    let op_tag = (packed_meta & 0xFF) as u8;
    let vbc_pc = (packed_meta >> 32) as u32;
    // IntToText consumes an unboxed signed word. Every bit pattern, including
    // one matching a CBGR tag, has already passed the Int slot check.
    let a = Value::from_bits(arg_a as u64);
    if op_tag != TEXT_OP_INT_TO_TEXT && a.is_cbgr_regref() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    if op_tag == TEXT_OP_CONCAT {
        let b = Value::from_bits(arg_b as u64);
        if b.is_cbgr_regref() {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
        // A TaggedValue is not proof of a direct, readable UTF-8 Text.
        // Only the canonical direct path may allocate here. Formatting stays
        // at this PC in Tier 0 with both operands and the destination intact.
        let Some(rendered) = text_storage::try_runtime_concat(state, a, b).transpose() else {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        };
        state.call_stack.set_pc(vbc_pc);
        return match rendered {
            Ok(owner) => {
                ctx.out_value = owner.to_bits() as i64;
                ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
                ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
                BRIDGE_OK
            }
            Err(err) => bridge_err(ctx, vbc_pc, Opcode::Concat, err),
        };
    }
    if matches!(
        op_tag,
        TEXT_OP_HAS_PREFIX | TEXT_OP_HAS_SUFFIX | TEXT_OP_EQ | TEXT_OP_SPLIT
    ) {
        let b = Value::from_bits(arg_b as u64);
        if b.is_cbgr_regref() {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
    }
    if op_tag == TEXT_OP_CLONE {
        // Cached slices confer no authority to copy. Preserve the source and
        // its cache entry, and never publish the fresh owner into a guest
        // register until the native call site has accepted BRIDGE_OK.
        let Some(result) = crate::interpreter::dispatch_table::handlers::try_runtime_clone_text(
            state, a, vbc_pc,
        ) else {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        };
        return match result {
            Ok((value, bytes, inline_slice)) => {
                if let Some((data, len)) = inline_slice {
                    ctx.text_cache[0] = CachedTextSlice {
                        bits: value.to_bits(),
                        data,
                        len,
                        const_id: u32::MAX,
                        is_module_literal: 0,
                        _pad: [0; 3],
                    };
                }
                ctx.out_value = value.to_bits() as i64;
                ctx.stats.allocated_bytes = ctx.stats.allocated_bytes.saturating_add(bytes);
                ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
                ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
                BRIDGE_OK
            }
            Err(err) => bridge_err(ctx, vbc_pc, Opcode::Extended, err),
        };
    }
    state.call_stack.set_pc(vbc_pc);
    let res: Result<i64, InterpreterError> = match op_tag {
        TEXT_OP_TRIM => {
            let mode_val = if (0..=2).contains(&arg_b) {
                Value::from_i64(arg_b)
            } else {
                Value::from_i64(3)
            };
            text_storage::trim_checked_with_slice(state, a, mode_val).map(|(v, slice)| {
                // Prime Slot 0 directly with the newly allocated `TEXT_INLINE`
                // slice so subsequent `HasPrefix`/`HasSuffix`/`Eq`/`ByteLen`
                // skip both heap lookup and `extern "C"` callouts.
                if let Some((data, len)) = slice {
                    ctx.text_cache[0] = CachedTextSlice {
                        bits: v.to_bits(),
                        data,
                        len,
                        const_id: u32::MAX,
                        is_module_literal: 0,
                        _pad: [0; 3],
                    };
                }
                v.to_bits() as i64
            })
        }
        TEXT_OP_HAS_PREFIX => {
            let b = Value::from_bits(arg_b as u64);
            cached_text_test(&mut ctx.text_cache, state, a, b, |x, y| x.starts_with(y))
                .map_or_else(|| text_storage::has_prefix(state, a, b).map(i64::from), Ok)
        }
        TEXT_OP_HAS_SUFFIX => {
            let b = Value::from_bits(arg_b as u64);
            cached_text_test(&mut ctx.text_cache, state, a, b, |x, y| x.ends_with(y))
                .map_or_else(|| text_storage::has_suffix(state, a, b).map(i64::from), Ok)
        }
        TEXT_OP_EQ => {
            let b = Value::from_bits(arg_b as u64);
            if a.is_small_string() && b.is_small_string() {
                // Equal padded payloads have the same length and bytes.
                let different = (a.to_bits() ^ b.to_bits()) & crate::value::PAYLOAD_MASK;
                Ok(i64::from(different == 0))
            } else {
                cached_text_test(&mut ctx.text_cache, state, a, b, |x, y| x == y)
                    .map_or_else(|| text_storage::eq_checked(state, a, b).map(i64::from), Ok)
            }
        }
        TEXT_OP_INT_TO_TEXT => {
            text_storage::decimal_text(state, arg_a).map(|v| v.to_bits() as i64)
        }
        TEXT_OP_BYTE_LEN => {
            if a.is_small_string() {
                Ok(a.as_small_string().len() as i64)
            } else if let Some(ha) = resolve_cached_heap_text(&mut ctx.text_cache, state, a) {
                Ok(ha.len() as i64)
            } else {
                text_storage::extents(state, a).map(|(len, _)| len as i64)
            }
        }
        TEXT_OP_SPLIT => {
            let b = Value::from_bits(arg_b as u64);
            let cached_a = if a.is_regular_ptr() && !a.is_nil() {
                let bits = a.to_bits();
                if bits != 0 && ctx.text_cache[0].bits == bits {
                    Some((ctx.text_cache[0].data, ctx.text_cache[0].len))
                } else if bits != 0 && ctx.text_cache[1].bits == bits {
                    Some((ctx.text_cache[1].data, ctx.text_cache[1].len))
                } else {
                    None
                }
            } else {
                None
            };
            ctx.text_cache[0] = CachedTextSlice::default();
            text_storage::split_checked_with_cached_view(state, a, cached_a, b).map(
                |(list_val, (data, len))| {
                    ctx.list_cache = CachedListSlice {
                        bits: list_val.to_bits(),
                        data,
                        len,
                    };
                    list_val.to_bits() as i64
                },
            )
        }
        _ => {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
    };
    match res {
        Ok(out) => {
            ctx.out_value = out;
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
            BRIDGE_OK
        }
        Err(err) => bridge_err(ctx, vbc_pc, Opcode::TextExtended, err),
    }
}

/// Pure-Rust runtime bridge trampoline for `DropTyped { src, type_ref: Concrete(TypeId::TEXT) }`
/// on heap-pointer / non-trivial `Text` values (inline fast-path handles `SmallString`/`Unit`) (T6978).
///
/// Synchronizes `src` into `state.registers`, delegates to canonical
/// `cbgr::drop_typed_text`, and writes `Value::unit().to_bits()` to `ctx.out_value`.
pub(crate) unsafe extern "C" fn jit_rt_drop_typed_text(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    val_bits: i64,
    _unused: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    let src = Reg((packed_meta & 0xFFFF) as u16);
    let vbc_pc = (packed_meta >> 32) as u32;
    let bits = val_bits as u64;
    // Fast-path for a verified immutable `MODULE_LITERAL` cached in Slot 1
    // during this native window: `validate_release` already succeeded and
    // `destroy_validated` is a guaranteed no-op; retire the slot directly.
    if bits != 0 && ctx.text_cache[1].bits == bits && ctx.text_cache[1].is_module_literal != 0 {
        cbgr::retire_register(&mut state.registers, ctx.reg_base, src);
        ctx.out_value = Value::unit().to_bits() as i64;
        ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
        ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
        return BRIDGE_OK;
    }
    // Clear Slot 0 (mutable/droppable heap Text) before releasing storage.
    ctx.text_cache[0] = CachedTextSlice::default();
    state.call_stack.set_pc(vbc_pc);
    let prev = state.registers.get(ctx.reg_base, src);
    state
        .registers
        .set(ctx.reg_base, src, Value::from_bits(bits));
    match cbgr::drop_typed_text(state, src) {
        Ok(_) => {
            ctx.out_value = Value::unit().to_bits() as i64;
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
            BRIDGE_OK
        }
        Err(err) => {
            state.registers.set(ctx.reg_base, src, prev);
            bridge_err(ctx, vbc_pc, Opcode::Extended, err)
        }
    }
}

/// Pure-Rust runtime bridge trampoline for `Len` and `GetE` on a local
/// `TaggedValue` `List` (e.g. `parts = filename.split("/")`) (T6999).
///
/// Validates live list storage via `list_storage::resolve_live_list_view` (or
/// hits the window-scoped `ctx.list_cache`), returns `len` or `data[idx]` in
/// `ctx.out_value`, and raises exact `IndexOutOfBounds` on OOB `GetE`.
pub(crate) unsafe extern "C" fn jit_rt_list_op(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    list_bits: i64,
    idx_raw: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    let op_tag = (packed_meta & 0xFF) as u8;
    let vbc_pc = (packed_meta >> 32) as u32;
    let bits = list_bits as u64;
    let list_val = Value::from_bits(bits);
    if !list_val.is_regular_ptr() || list_val.is_nil() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let (data, len) = if bits != 0 && ctx.list_cache.bits == bits {
        (ctx.list_cache.data, ctx.list_cache.len)
    } else if let Some((data_ptr, len_u64)) =
        list_storage::resolve_live_list_view(state, list_val, false)
    {
        let data = data_ptr as *const u64;
        let len = len_u64 as usize;
        ctx.list_cache = CachedListSlice { bits, data, len };
        (data, len)
    } else {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    };
    state.call_stack.set_pc(vbc_pc);
    match op_tag {
        LIST_OP_LEN => {
            ctx.out_value = len as i64;
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
            BRIDGE_OK
        }
        LIST_OP_GET => {
            if idx_raw < 0 || (idx_raw as u64) >= (len as u64) {
                return bridge_err(
                    ctx,
                    vbc_pc,
                    Opcode::GetE,
                    InterpreterError::IndexOutOfBounds {
                        index: idx_raw,
                        length: len,
                    },
                );
            }
            // SAFETY: `resolve_live_list_view` / `SplitOutput::publish_with_view`
            // proved `data` holds `len` live Value slots and `0 <= idx_raw < len`.
            let word = unsafe { data.add(idx_raw as usize).read_unaligned() };
            ctx.out_value = word as i64;
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
            BRIDGE_OK
        }
        _ => {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            BRIDGE_DEOPT_AT_PC
        }
    }
}

/// Pure-Rust runtime bridge trampoline for `DropTyped { src, type_ref: List<Text> }`
/// on local `TaggedValue` `List<Text>` values (T6999).
///
/// Delegates to callback-free `cbgr::try_drop_typed_canonical_list_text`
/// (single-pass atomic root drop for canonical `List<Text>`). Returns
/// `BRIDGE_DEOPT_AT_PC` with zero mutations if Tier-0 `Drop` glue is required.
pub(crate) unsafe extern "C" fn jit_rt_drop_typed_list_text(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    val_bits: i64,
    list_type_id_raw: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    let src = Reg((packed_meta & 0xFFFF) as u16);
    let vbc_pc = (packed_meta >> 32) as u32;
    let bits = val_bits as u64;
    let list_type_id = crate::types::TypeId(list_type_id_raw as u32);
    state.call_stack.set_pc(vbc_pc);
    let prev = state.registers.get(ctx.reg_base, src);
    state
        .registers
        .set(ctx.reg_base, src, Value::from_bits(bits));
    match cbgr::try_drop_typed_canonical_list_text(state, src, list_type_id) {
        Ok(Some(_)) => {
            ctx.list_cache = CachedListSlice::default();
            ctx.text_cache[0] = CachedTextSlice::default();
            ctx.out_value = Value::unit().to_bits() as i64;
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
            BRIDGE_OK
        }
        Ok(None) => {
            state.registers.set(ctx.reg_base, src, prev);
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            BRIDGE_DEOPT_AT_PC
        }
        Err(err) => {
            state.registers.set(ctx.reg_base, src, prev);
            bridge_err(ctx, vbc_pc, Opcode::Extended, err)
        }
    }
}

/// Keep each inline operand in its own local for the complete comparison.
/// Nothing escapes this call and no inline address enters the heap cache.
#[inline]
fn cached_text_test(
    cache: &mut [CachedTextSlice; 2],
    state: &InterpreterState,
    left: Value,
    right: Value,
    test: impl FnOnce(&[u8], &[u8]) -> bool,
) -> Option<i64> {
    let a;
    let left = if left.is_small_string() {
        a = left.as_small_string();
        a.as_bytes()
    } else {
        resolve_cached_heap_text(cache, state, left)?
    };
    let b;
    let right = if right.is_small_string() {
        b = right.as_small_string();
        b.as_bytes()
    } else {
        resolve_cached_heap_text(cache, state, right)?
    };
    Some(i64::from(test(left, right)))
}

/// Resolve validated direct heap Text against the window-scoped cache.
/// Slot 0 holds transient Text and Slot 1 holds immutable module literals.
/// References and byte views retain their canonical text_storage checks.
#[inline]
fn resolve_cached_heap_text<'a>(
    cache: &mut [CachedTextSlice; 2],
    state: &'a InterpreterState,
    val: Value,
) -> Option<&'a [u8]> {
    // Reject non-pointer values (notably `+0.0f64` whose raw bits are `0`)
    // BEFORE probing the cache so an unpopulated slot (`bits == 0`) can NEVER
    // alias a numeric/boolean/nil value as an empty `Text`.
    if !val.is_regular_ptr() || val.is_nil() {
        return None;
    }
    let bits = val.to_bits();
    if bits != 0 {
        for slot in cache.iter() {
            if slot.bits == bits {
                if slot.len == 0 {
                    return Some(&[]);
                }
                // SAFETY: `slot` was validated via `TextStorage::checked` + `read_extent`
                // during this native window; Slot 0 is cleared before any drop/mutation
                // and Slot 1 only stores immutable `MODULE_LITERAL` storage.
                return Some(unsafe { std::slice::from_raw_parts(slot.data, slot.len) });
            }
        }
    }
    if let Ok(storage) = text_storage::TextStorage::checked(state, val)
        && storage.read_extent(state).is_ok()
    {
        let is_lit = storage
            .object
            .header()
            .flags
            .contains(crate::interpreter::ObjectFlags::MODULE_LITERAL)
            && storage.validate_release(state).is_ok();
        cache[usize::from(is_lit)] = CachedTextSlice {
            bits,
            data: storage.data,
            len: storage.len,
            const_id: u32::MAX,
            is_module_literal: u8::from(is_lit),
            _pad: [0; 3],
        };
        if storage.len == 0 {
            return Some(&[]);
        }
        // SAFETY: `TextStorage::checked` + `read_extent` proved live `[data..data+len)`.
        return Some(unsafe { std::slice::from_raw_parts(storage.data, storage.len) });
    }
    None
}

/// Pure-Rust runtime bridge trampoline for `TryBegin { handler_offset }` (T6978).
pub(crate) unsafe extern "C" fn jit_rt_try_begin(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    handler_pc: i64,
    _unused: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    let vbc_pc = (packed_meta >> 32) as u32;
    state.call_stack.set_pc(vbc_pc);
    exceptions::push_handler(state, handler_pc as usize);
    ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
    ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
    BRIDGE_OK
}

/// Pure-Rust runtime bridge trampoline for `TryEnd` (T6978).
pub(crate) unsafe extern "C" fn jit_rt_try_end(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    _a: i64,
    _b: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    let vbc_pc = (packed_meta >> 32) as u32;
    state.call_stack.set_pc(vbc_pc);
    match exceptions::handle_try_end(state) {
        Ok(_) => {
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
            BRIDGE_OK
        }
        Err(err) => bridge_err(ctx, vbc_pc, Opcode::TryEnd, err),
    }
}

#[inline]
fn box_small_scalar(raw: i64, kind: ScalarSlotKind) -> Option<Value> {
    use crate::value::{MAX_SMALL_INT, MIN_SMALL_INT};
    match kind {
        ScalarSlotKind::Int => (MIN_SMALL_INT..=MAX_SMALL_INT)
            .contains(&raw)
            .then(|| Value::from_i64(raw)),
        ScalarSlotKind::Float => Some(Value::from_f64(f64::from_bits(raw as u64))),
        ScalarSlotKind::Bool => Some(Value::from_bool(raw != 0)),
        ScalarSlotKind::Unit => Some(Value::unit()),
        _ => None,
    }
}

/// Pure-Rust runtime bridge trampoline for verified direct stdlib methods
/// (`Map.{get,insert}<Text, Scalar>` and `Maybe.{unwrap_or,unwrap}<Scalar>`) (T6999).
///
/// Always delegates to canonical `map_probe::try_direct_*` helpers so all
/// ownership, CBGR, aliasing, layout, and `T7027` implementation checks remain
/// governed by a single source of truth. Any decline returns `BRIDGE_DEOPT_AT_PC`
/// with zero mutations so Tier-0 resumes at `spec.resume_pc` (`RefLocal` or
/// `SetCallWitness`).
pub(crate) unsafe extern "C" fn jit_rt_direct_method(
    ctx_ptr: *mut JitRuntimeContext,
    spec_idx_raw: u64,
    arg0_raw: i64,
    arg1_raw: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null()
        || ctx.metered
        || ctx.direct_methods.is_null()
        || (spec_idx_raw as usize) >= ctx.direct_methods_len
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `spec_idx_raw < ctx.direct_methods_len`.
    let spec = unsafe { *ctx.direct_methods.add(spec_idx_raw as usize) };
    state.call_stack.set_pc(spec.call_pc);
    match spec.kind {
        map_probe::DirectMethodKind::MapGet { map_tid, maybe_tid }
        | map_probe::DirectMethodKind::MapInsert { map_tid, maybe_tid } => {
            use map_probe::{
                DirectMethodKind, MapAccess, try_direct_map_text_scalar,
                try_direct_map_text_scalar_get_unwrap_or,
                try_direct_map_text_scalar_insert_discard,
            };
            let retire_reg = |ctx: &mut JitRuntimeContext, state: &mut InterpreterState, r: u16| {
                cbgr::retire_register(&mut state.registers, ctx.reg_base, Reg(r));
                if !ctx.regs_ptr.is_null() && usize::from(r) < ctx.regs_len {
                    // SAFETY: `r < ctx.regs_len` inside the live native register window.
                    unsafe {
                        *ctx.regs_ptr.add(usize::from(r)) = Value::unit().to_bits() as i64;
                    }
                }
            };
            match spec.fusion {
                DirectMethodFusion::MapInsertDiscard { dst_reg } => {
                    if ctx.regs_ptr.is_null() || usize::from(spec.recv_reg) >= ctx.regs_len {
                        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                        return BRIDGE_DEOPT_AT_PC;
                    }
                    let Some(value) = box_small_scalar(arg1_raw, spec.val_kind) else {
                        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                        return BRIDGE_DEOPT_AT_PC;
                    };
                    // SAFETY: the live register window covers the owner of the mutable receiver.
                    let map_bits = unsafe { *ctx.regs_ptr.add(usize::from(spec.recv_reg)) };
                    let key_freed = match try_direct_map_text_scalar_insert_discard(
                        state,
                        Value::from_bits(map_bits as u64),
                        Value::from_bits(arg0_raw as u64),
                        value,
                        map_tid,
                        Some(&mut ctx.map_probe_hint),
                    ) {
                        Ok(Some(freed)) => freed,
                        Ok(None) => {
                            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                            return BRIDGE_DEOPT_AT_PC;
                        }
                        Err(err) => return bridge_err(ctx, spec.call_pc, Opcode::CallM, err),
                    };
                    if key_freed {
                        retire_reg(ctx, state, spec.arg0_reg);
                        ctx.text_cache[0] = CachedTextSlice::default();
                    }
                    cbgr::retire_register(&mut state.registers, ctx.reg_base, Reg(dst_reg));
                    ctx.out_value = Value::unit().to_bits() as i64;
                    ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
                    ctx.stats.native_continuations =
                        ctx.stats.native_continuations.saturating_add(1);
                    return BRIDGE_OK;
                }
                DirectMethodFusion::MapGetUnwrapOr {
                    default_const,
                    default_reg,
                    maybe_reg,
                } => {
                    let default_raw = if let Some(c) = default_const {
                        c
                    } else if !ctx.regs_ptr.is_null()
                        && usize::from(default_reg) < ctx.regs_len
                    {
                        // SAFETY: `default_reg` was verified live and flushed to `regs_ptr`.
                        unsafe { *ctx.regs_ptr.add(usize::from(default_reg)) }
                    } else {
                        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                        return BRIDGE_DEOPT_AT_PC;
                    };
                    let (unboxed_raw, key_freed) = match try_direct_map_text_scalar_get_unwrap_or(
                        state,
                        Value::from_bits(arg0_raw as u64),
                        Value::from_bits(arg1_raw as u64),
                        default_raw,
                        map_tid,
                        Some(&mut ctx.map_probe_hint),
                        |payload| super::unbox_slot_kind(payload, spec.val_kind),
                    ) {
                        Ok(Some(res)) => res,
                        Ok(None) => {
                            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                            return BRIDGE_DEOPT_AT_PC;
                        }
                        Err(err) => return bridge_err(ctx, spec.call_pc, Opcode::CallM, err),
                    };
                    if key_freed {
                        retire_reg(ctx, state, spec.arg0_reg);
                        ctx.text_cache[0] = CachedTextSlice::default();
                    }
                    retire_reg(ctx, state, maybe_reg);
                    ctx.out_value = unboxed_raw;
                    ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
                    ctx.stats.native_continuations =
                        ctx.stats.native_continuations.saturating_add(1);
                    return BRIDGE_OK;
                }
                DirectMethodFusion::Single => {}
            }
            let (map, key, access) = if matches!(spec.kind, DirectMethodKind::MapInsert { .. }) {
                if ctx.regs_ptr.is_null() || usize::from(spec.recv_reg) >= ctx.regs_len {
                    ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                    return BRIDGE_DEOPT_AT_PC;
                }
                let Some(value) = box_small_scalar(arg1_raw, spec.val_kind) else {
                    ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                    return BRIDGE_DEOPT_AT_PC;
                };
                // SAFETY: the live register window covers the owner of the mutable receiver.
                let bits = unsafe { *ctx.regs_ptr.add(usize::from(spec.recv_reg)) };
                (bits, arg0_raw, MapAccess::Replace(value))
            } else {
                (arg0_raw, arg1_raw, MapAccess::Get)
            };
            let result = try_direct_map_text_scalar(
                state,
                Value::from_bits(map as u64),
                Value::from_bits(key as u64),
                map_tid,
                maybe_tid,
                access,
            );
            let done = match result {
                Ok(Some(done)) => done,
                Ok(None) => {
                    ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                    return BRIDGE_DEOPT_AT_PC;
                }
                Err(err) => return bridge_err(ctx, spec.call_pc, Opcode::CallM, err),
            };
            if done.key_freed {
                retire_reg(ctx, state, spec.arg0_reg);
                ctx.text_cache[0] = CachedTextSlice::default();
            }
            ctx.out_value = done.result.to_bits() as i64;
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
            BRIDGE_OK
        }
        map_probe::DirectMethodKind::MaybeUnwrapOr { maybe_tid }
        | map_probe::DirectMethodKind::MaybeUnwrap { maybe_tid } => {
            let has_default = matches!(
                spec.kind,
                map_probe::DirectMethodKind::MaybeUnwrapOr { .. }
            );
            let maybe_val = Value::from_bits(arg0_raw as u64);
            // The verified default already has the native representation.
            // Project Some through the same checked read used by DropTyped.
            let Some(unboxed_raw) = map_probe::try_direct_maybe_unwrap_scalar(
                state,
                maybe_val,
                has_default.then_some(arg1_raw),
                maybe_tid,
                |payload| super::unbox_slot_kind(payload, spec.val_kind),
            ) else {
                ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                return BRIDGE_DEOPT_AT_PC;
            };
            cbgr::retire_register(&mut state.registers, ctx.reg_base, Reg(spec.recv_reg));
            if !ctx.regs_ptr.is_null() && usize::from(spec.recv_reg) < ctx.regs_len {
                // SAFETY: `spec.recv_reg < ctx.regs_len` inside live native register window.
                unsafe {
                    *ctx.regs_ptr.add(usize::from(spec.recv_reg)) =
                        Value::unit().to_bits() as i64;
                }
            }
            ctx.out_value = unboxed_raw;
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            ctx.stats.native_continuations =
                ctx.stats.native_continuations.saturating_add(1);
            BRIDGE_OK
        }
        map_probe::DirectMethodKind::None | map_probe::DirectMethodKind::ListJoin => {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            BRIDGE_DEOPT_AT_PC
        }
    }
}

/// Pure-Rust runtime bridge trampoline for `DropTyped { src, type_ref: Maybe<Scalar> }` (T6999).
///
/// Validates a live unprojected non-literal canonical `Maybe` variant carrying
/// either `None` or a scalar payload (zero heap storage), frees it directly,
/// and retires `src`. Any non-canonical/projected/unexpected value declines
/// cleanly with `BRIDGE_DEOPT_AT_PC` and zero mutations.
pub(crate) unsafe extern "C" fn jit_rt_drop_typed_maybe_scalar(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    val_bits: i64,
    maybe_tid_raw: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) || state.config.typed_copy_limits.max_work == 0 {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let src = Reg((packed_meta & 0xFFFF) as u16);
    let maybe_tid = TypeId(maybe_tid_raw as u32);
    let maybe_val = Value::from_bits(val_bits as u64);
    if maybe_val.is_unit() {
        cbgr::retire_register(&mut state.registers, ctx.reg_base, src);
        ctx.out_value = Value::unit().to_bits() as i64;
        ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
        ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
        return BRIDGE_OK;
    }
    // A refusal resumes at the drop with the completed call's result live.
    if map_probe::consume_scalar_maybe(state, maybe_val, Some(()), maybe_tid, |_| Some(())).is_none() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    cbgr::retire_register(&mut state.registers, ctx.reg_base, src);
    ctx.out_value = Value::unit().to_bits() as i64;
    ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
    ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
    BRIDGE_OK
}

/// Pure-Rust runtime bridge trampoline for calling a verified native
/// `TaggedValue -> TaggedValue` runtime-bridged callee (e.g. `route(filename)`)
/// directly from an OSR native loop without Tier-0 dispatch (T6999).
///
/// Pushes a lightweight guest frame so the callee's own `DropTyped`/`TryBegin`/
/// `TryEnd` operations stay isolated in `child_reg_base` and `child_depth`, and
/// on any cold callee deopt or runtime error isolates the parent's exception
/// handlers before finishing/unwinding the child in Tier-0 so parent unwind
/// handlers run only after parent native registers are fully materialized.
pub(crate) unsafe extern "C" fn jit_rt_call_native_tagged(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    arg0_bits: i64,
    callee_id_raw: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() || ctx.metered || ctx.jit_slots.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let callee_idx = callee_id_raw as usize;
    if callee_idx >= ctx.jit_slots_len {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed and `ctx.jit_slots` points to
    // the immutable `JitCache::slots` slice alive for the enclosing window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state)
        || state.config.count_instructions
        || state.config.trace_enabled
        || state.config.typed_copy_limits.max_work == 0
        || state.current_exception.is_some()
        || state.has_active_local_borrows()
        || state.cbgr_deref_source.is_some()
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `callee_idx < ctx.jit_slots_len`.
    let jit_slots = unsafe { std::slice::from_raw_parts(ctx.jit_slots, ctx.jit_slots_len) };
    let super::JitSlot::Compiled(entry) = &jit_slots[callee_idx] else {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    };
    if !entry.can_link_bridged_tagged()
        || !super::fits_unmetered(
            state.global_instruction_count,
            entry.max_segment_steps(),
            entry.has_backedge(),
        )
        || !state
            .call_stack
            .can_push_frames(1 + usize::from(entry.nested_frames()))
        || usize::from(entry.frame_reg_count()) + entry.nested_registers() as usize
            > state.registers.frame_room()
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }

    let arg0 = Value::from_bits(arg0_bits as u64);
    if arg0.is_cbgr_regref() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let mut arg0_cached_slice: Option<CachedTextSlice> = None;
    if !arg0.is_small_string() {
        let bits = arg0.to_bits();
        if bits != 0 && ctx.text_cache[0].bits == bits {
            arg0_cached_slice = Some(ctx.text_cache[0]);
        } else if bits != 0 && ctx.text_cache[1].bits == bits {
            arg0_cached_slice = Some(ctx.text_cache[1]);
        } else {
            let Ok(storage) = text_storage::TextStorage::checked(state, arg0) else {
                ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                return BRIDGE_DEOPT_AT_PC;
            };
            if storage.read_extent(state).is_ok() {
                arg0_cached_slice = Some(CachedTextSlice {
                    bits,
                    data: storage.data,
                    len: storage.len,
                    const_id: u32::MAX,
                    is_module_literal: 0,
                    _pad: [0; 3],
                });
            }
        }
    }

    let dst = Reg((packed_meta & 0xFFFF) as u16);
    let call_pc = (packed_meta >> 32) as u32;
    let callee_id = FunctionId(callee_id_raw as u32);
    let parent_depth = state.call_stack.depth();
    let saved_handlers_len = state.exception_handlers.len();
    let guest_width = entry.frame_reg_count();
    let Ok(child_base) = state
        .call_stack
        .push_frame(callee_id, guest_width, call_pc, dst)
    else {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    };
    if state.registers.try_push_frame(guest_width).is_err() {
        let _ = state.call_stack.pop_frame();
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    state.registers.set(child_base, Reg(0), arg0);
    if let Some(frame) = state.call_stack.current_mut() {
        frame.parameter_convention_checked = true;
    }

    let reg_count = usize::from(entry.register_count());
    let mut storage =
        [std::mem::MaybeUninit::<i64>::uninit(); super::verify::MAX_JIT_REGISTERS as usize];
    for slot in &mut storage[..reg_count] {
        slot.write(0);
    }
    // SAFETY: `0..reg_count` were initialized immediately above and
    // `reg_count <= MAX_JIT_REGISTERS` is enforced at verification time.
    let child_regs = unsafe {
        std::slice::from_raw_parts_mut(storage.as_mut_ptr().cast::<i64>(), reg_count)
    };
    child_regs[0] = arg0_bits;
    let fuel: u64 = if state.config.cancel_flag.is_some() || ctx.timeout_deadline.is_some() {
        65_536
    } else {
        super::NATIVE_FUEL
    };
    let mut child_ctx = JitRuntimeContext::new(
        state,
        child_base,
        jit_slots,
        &[],
        &mut [],
        &[],
        ctx.max_instructions,
        state.global_instruction_count,
        false,
        ctx.timeout_deadline,
    );
    // Forward verified read-only slices into the child window so immediate
    // `Text.split` / `HasPrefix` calls on `arg0` skip redundant heap lookups.
    if let Some(slice) = arg0_cached_slice
        && slice.is_module_literal == 0
    {
        child_ctx.text_cache[0] = slice;
    }
    // Preserve verified immutable MODULE_LITERAL slot across the call.
    child_ctx.text_cache[1] = ctx.text_cache[1];

    let mut retired = 0u64;
    let exit = match super::run_counted_window(
        entry.entry_ptr(),
        child_regs,
        super::NativeViews::Refreshable(&mut child_ctx),
        fuel,
        &mut retired,
        #[cfg(feature = "dispatch_samples")]
        &mut 0,
    ) {
        Ok(exit) => exit,
        Err(err) => {
            state.exception_handlers.truncate(saved_handlers_len);
            let _ = state.call_stack.pop_frame();
            state.registers.pop_frame(child_base);
            ctx.text_cache[0] = CachedTextSlice::default();
            ctx.list_cache = CachedListSlice::default();
            ctx.stats.merge(child_ctx.stats);
            return bridge_err(ctx, call_pc, Opcode::Call, err);
        }
    };
    ctx.stats.merge(child_ctx.stats);
    // Invalidate mutable window caches after callee heap activity; keep Slot 1 literal.
    ctx.text_cache[0] = CachedTextSlice::default();
    ctx.list_cache = CachedListSlice::default();

    if exit.status == super::backend::STATUS_NORMAL_RETURN {
        state.global_instruction_count = state
            .global_instruction_count
            .saturating_add(exit.consumed(fuel));
        let _ = state.call_stack.pop_frame();
        state.registers.pop_frame(child_base);
        ctx.out_value = exit.value;
        ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
        ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
        return BRIDGE_OK;
    }

    // Cold path: child deopted or raised a runtime error mid-execution.
    // Materialize the child frame, isolate parent exception handlers so parent
    // unwind only runs AFTER parent registers are materialized, and finish or
    // unwind the child cleanly in Tier-0.
    state.global_instruction_count = state
        .global_instruction_count
        .saturating_add(exit.consumed(fuel));
    if let Err(err) = super::materialize_live_regs(
        state,
        child_base,
        guest_width,
        child_regs,
        entry.slot_kinds_at_pc(exit.vbc_pc),
        &[],
    ) {
        state.exception_handlers.truncate(saved_handlers_len);
        let _ = state.call_stack.pop_frame();
        state.registers.pop_frame(child_base);
        return bridge_err(ctx, call_pc, Opcode::Call, err);
    }

    let child_handlers = state.exception_handlers.split_off(saved_handlers_len);
    let parent_handlers = std::mem::replace(&mut state.exception_handlers, child_handlers);

    let outcome = if exit.status == super::backend::STATUS_RUNTIME_ERROR {
        let err = child_ctx.pending_error.take().unwrap_or_else(|| {
            InterpreterError::InvalidBytecode {
                pc: exit.vbc_pc as usize,
                message: "missing child runtime bridge error".into(),
            }
        });
        let err_pc = child_ctx.pending_error_pc as usize;
        let err_op = child_ctx.pending_error_opcode;
        state.call_stack.set_pc(exit.vbc_pc.saturating_add(1));
        match crate::interpreter::dispatch_table::handle_runtime_bridge_error(
            state,
            parent_depth,
            err_pc,
            err_op,
            err,
        ) {
            Ok(true) => {
                crate::interpreter::dispatch_table::dispatch_loop_table_with_entry_depth(
                    state,
                    parent_depth,
                )
            }
            Ok(false) => Err(InterpreterError::InvalidBytecode {
                pc: err_pc,
                message: "unhandled child runtime bridge error".into(),
            }),
            Err(unhandled) => Err(unhandled),
        }
    } else {
        state.call_stack.set_pc(exit.vbc_pc);
        crate::interpreter::dispatch_table::dispatch_loop_table_with_entry_depth(
            state,
            parent_depth,
        )
    };

    // Unwind any remaining child frames if the error escaped without popping them.
    while state.call_stack.depth() > parent_depth {
        if let Ok(frame) = state.call_stack.pop_frame() {
            state.registers.pop_frame(frame.reg_base);
        } else {
            break;
        }
    }
    state.exception_handlers = parent_handlers;

    match outcome {
        Ok(val) => {
            ctx.out_value = val.to_bits() as i64;
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
            BRIDGE_OK
        }
        Err(err) => bridge_err(ctx, call_pc, Opcode::Call, err),
    }
}

/// Packs `(view_idx, reg, vbc_pc)` into one 64-bit register argument for
/// `jit_rt_new_list` / `jit_rt_drop_scalar_list` (Wave 5C-3B).
#[inline]
pub(crate) const fn pack_local_view_meta(view_idx: u8, reg: u16, vbc_pc: u32) -> u64 {
    (view_idx as u64) | ((reg as u64) << 8) | ((vbc_pc as u64) << 32)
}

/// Packs `(field_idx, kind_tag, vbc_pc)` for `jit_rt_set_record_field`.
#[inline]
pub(crate) const fn pack_record_field_meta(field_idx: u16, kind_tag: u8, vbc_pc: u32) -> u64 {
    (field_idx as u64) | ((kind_tag as u64) << 16) | ((vbc_pc as u64) << 32)
}

#[inline]
pub(crate) const fn record_field_kind_tag(kind: ScalarSlotKind) -> u8 {
    match kind {
        ScalarSlotKind::Int => ELEM_KIND_INT,
        ScalarSlotKind::Float => ELEM_KIND_FLOAT,
        ScalarSlotKind::Bool => ELEM_KIND_BOOL,
        ScalarSlotKind::Unit => ELEM_KIND_UNIT,
        _ => ELEM_KIND_TAGGED,
    }
}

/// Pure-Rust runtime bridge trampoline for `NewList` into a verified
/// `ViewKind::LocalOwned` slot (Wave 5C-3B).
pub(crate) unsafe extern "C" fn jit_rt_new_list(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    capacity_hint: i64,
    next_pc: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() || ctx.views.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    let view_idx = (packed_meta & 0xFF) as usize;
    let dst_reg = ((packed_meta >> 8) & 0xFFFF) as u16;
    let vbc_pc = (packed_meta >> 32) as u32;
    if view_idx >= ctx.view_count || view_idx >= super::verify::MAX_JIT_VIEWS {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let cap: usize = if capacity_hint <= 0 {
        verum_common::layout::DEFAULT_COLLECTION_CAPACITY as usize
    } else {
        capacity_hint as usize
    };
    let mut backing = match state.heap.alloc_array(TypeId::UNIT, cap) {
        Ok(obj) => obj,
        Err(err) => return bridge_err(ctx, vbc_pc, Opcode::NewList, err),
    };
    state.record_allocation();
    let mut list_obj = match state.heap.alloc_list_header(
        0,
        cap,
        Value::from_ptr(backing.as_ptr() as *mut u8),
    ) {
        Ok(obj) => obj,
        Err(err) => {
            // SAFETY: `backing` was just allocated here and never published.
            let _ = unsafe { state.heap.free(backing) };
            return bridge_err(ctx, vbc_pc, Opcode::NewList, err);
        }
    };
    state.record_allocation();
    // SAFETY: both freshly allocated headers belong exclusively to this producer.
    unsafe {
        backing.bind_list_owner(&mut list_obj, &state.heap);
    }
    // SAFETY: `view_idx < ctx.view_count` inside the live view array.
    unsafe {
        *ctx.views.add(view_idx) = JitArrayView {
            data: backing.data_ptr().cast::<u64>(),
            len: 0,
        };
    }
    ctx.local_list_caps[view_idx] = cap as u64;
    ctx.local_list_hdrs[view_idx] = list_obj.data_ptr().cast::<u64>();
    ctx.local_list_meta[view_idx] = LocalListProvenance {
        after_new_pc: next_pc as u32,
        root_reg: Reg(dst_reg),
        owner_ptr: list_obj.as_ptr() as *mut u8,
        backing_ptr: backing.as_ptr() as *mut u8,
        cap,
    };
    ctx.out_value = Value::from_ptr(list_obj.as_ptr() as *mut u8).to_bits() as i64;
    ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
    ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
    ctx.stats.allocated_bytes = ctx
        .stats
        .allocated_bytes
        .saturating_add((cap * std::mem::size_of::<Value>() + 24) as u64);
    BRIDGE_OK
}

/// Pure-Rust slow-path runtime bridge trampoline for `ListPush` on a verified
/// `ViewKind::LocalOwned` slot (handles growth, NaN canonicalization, wide
/// boxed integers, and guarded/metered pushes) (Wave 5C-3B).
pub(crate) unsafe extern "C" fn jit_rt_list_push_grow(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    val_raw: i64,
    elem_tag: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() || ctx.views.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    let view_idx = (packed_meta & 0xFF) as usize;
    let vbc_pc = (packed_meta >> 32) as u32;
    if view_idx >= ctx.view_count || view_idx >= super::verify::MAX_JIT_VIEWS {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let boxed = match elem_tag as u8 {
        ELEM_KIND_FLOAT => Value::from_f64(f64::from_bits(val_raw as u64)),
        ELEM_KIND_INT => match Value::try_from_i64(val_raw) {
            Ok(v) => v,
            Err(err) => return bridge_err(ctx, vbc_pc, Opcode::ListPush, err.into()),
        },
        _ => {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
    };
    let hdr = ctx.local_list_hdrs[view_idx];
    let meta = &mut ctx.local_list_meta[view_idx];
    // SAFETY: `view_idx < ctx.view_count` inside the live view array.
    let view = unsafe { &mut *ctx.views.add(view_idx) };
    if hdr.is_null() || view.data.is_null() || meta.owner_ptr.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let len = view.len as usize;
    let cap = ctx.local_list_caps[view_idx] as usize;
    if len >= cap {
        let new_cap: usize = if cap == 0 {
            verum_common::layout::DEFAULT_COLLECTION_CAPACITY as usize
        } else {
            match cap.checked_mul(2) {
                Some(c) => c,
                None => {
                    return bridge_err(
                        ctx,
                        vbc_pc,
                        Opcode::ListPush,
                        InterpreterError::AllocationTooLarge {
                            requested: usize::MAX,
                            max_allowed: state.config.max_heap_size,
                        },
                    );
                }
            }
        };
        let mut new_backing = match state.heap.alloc_array(TypeId::UNIT, new_cap) {
            Ok(obj) => obj,
            Err(err) => return bridge_err(ctx, vbc_pc, Opcode::ListPush, err),
        };
        state.record_allocation();
        if len > 0 {
            // SAFETY: `view.data` holds `len` live `Value`s and `new_backing` holds `new_cap >= len`.
            unsafe {
                std::ptr::copy_nonoverlapping(
                    view.data.cast::<Value>(),
                    new_backing.data_ptr().cast::<Value>(),
                    len,
                );
            }
        }
        // SAFETY: `hdr` points to the live 3-Value `[len, cap, backing]` list payload.
        unsafe {
            *hdr.add(1) = Value::from_i64(new_cap as i64).to_bits();
            *hdr.add(2) = Value::from_ptr(new_backing.as_ptr() as *mut u8).to_bits();
        }
        let owner_data = meta.owner_ptr.wrapping_add(crate::interpreter::heap::OBJECT_HEADER_SIZE);
        if let Some(mut owner_obj) = state.heap.get_object(owner_data) {
            // SAFETY: both headers belong exclusively to this producer.
            unsafe {
                new_backing.bind_list_owner(&mut owner_obj, &state.heap);
            }
            let old_backing_ptr = meta.backing_ptr;
            if !old_backing_ptr.is_null()
                && !state.heap.has_projections(old_backing_ptr.addr())
                && let Some(old_obj) = state
                    .heap
                    .get_object(old_backing_ptr.wrapping_add(crate::interpreter::heap::OBJECT_HEADER_SIZE))
                && old_obj.issued_to_list(owner_obj.header(), &state.heap)
            {
                // SAFETY: `old_obj` was issued exclusively to `owner_obj`, has
                // zero projections, and `owner_obj` now points to `new_backing`.
                let _ = unsafe { state.heap.free(old_obj) };
            }
        }
        view.data = new_backing.data_ptr().cast::<u64>();
        ctx.local_list_caps[view_idx] = new_cap as u64;
        meta.backing_ptr = new_backing.as_ptr() as *mut u8;
        meta.cap = new_cap;
        ctx.stats.relocations = ctx.stats.relocations.saturating_add(1);
        ctx.stats.allocated_bytes = ctx
            .stats
            .allocated_bytes
            .saturating_add((new_cap * std::mem::size_of::<Value>()) as u64);
    }
    let new_len = len + 1;
    // SAFETY: `len < cap` after optional growth; `hdr` points to the live list header.
    unsafe {
        *view.data.add(len) = boxed.to_bits();
        *hdr = Value::from_i64(new_len as i64).to_bits();
    }
    view.len = new_len as u64;
    ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
    ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
    BRIDGE_OK
}

/// Pure-Rust runtime bridge trampoline for `New` on a verified concrete non-Text
/// record (Wave 5C-3B).
pub(crate) unsafe extern "C" fn jit_rt_new_record(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    type_id_raw: i64,
    field_count_raw: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    let vbc_pc = (packed_meta >> 32) as u32;
    let type_id = TypeId(type_id_raw as u32);
    let field_count = field_count_raw as usize;
    let size = field_count.max(1) * std::mem::size_of::<Value>();
    let obj = match state.heap.alloc_record_fields(type_id, size) {
        Ok(o) => o,
        Err(err) => return bridge_err(ctx, vbc_pc, Opcode::New, err),
    };
    state.record_allocation();
    let ptr = obj.as_ptr() as *mut u8;
    ctx.push_local_record(LocalRecordProvenance::new(type_id, ptr, field_count));
    ctx.out_value = Value::from_ptr(ptr).to_bits() as i64;
    ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
    ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
    ctx.stats.allocated_bytes = ctx.stats.allocated_bytes.saturating_add(size as u64);
    BRIDGE_OK
}

/// Pure-Rust runtime bridge trampoline for `SetF` on a verified `OwnedRecord`
/// (Wave 5C-3B).
pub(crate) unsafe extern "C" fn jit_rt_set_record_field(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    obj_raw: i64,
    val_raw: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    let field_idx = (packed_meta & 0xFFFF) as usize;
    let kind_tag = ((packed_meta >> 16) & 0xFF) as u8;
    let vbc_pc = (packed_meta >> 32) as u32;
    let value = match kind_tag {
        ELEM_KIND_INT => match Value::try_from_i64(val_raw) {
            Ok(v) => v,
            Err(err) => return bridge_err(ctx, vbc_pc, Opcode::SetF, err.into()),
        },
        ELEM_KIND_FLOAT => Value::from_f64(f64::from_bits(val_raw as u64)),
        ELEM_KIND_BOOL => Value::from_bool(val_raw != 0),
        ELEM_KIND_UNIT => Value::unit(),
        ELEM_KIND_TAGGED => Value::from_bits(val_raw as u64),
        _ => {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
    };
    let obj_val = Value::from_bits(obj_raw as u64);
    if !obj_val.is_regular_ptr() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let obj_ptr = obj_val.as_ptr::<u8>();
    let Some(bv) = state.heap.exact_backing(obj_ptr) else {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    };
    let required = (field_idx + 1).saturating_mul(std::mem::size_of::<Value>());
    if bv.payload_size.is_none_or(|sz| sz < required) {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `exact_backing` proved `bv.data` spans at least `(field_idx + 1) * 8` live bytes.
    unsafe {
        bv.data.cast::<Value>().add(field_idx).write(value);
    }
    if kind_tag == ELEM_KIND_TAGGED
        && value.is_regular_ptr()
        && let Some((owner_ptr, backing_ptr, len)) = ctx.last_cloned_array
        && owner_ptr.addr() == value.as_ptr::<u8>().addr()
        && let Some(rec) = ctx.find_local_record_mut(obj_ptr.addr())
        && field_idx < rec.fields.len()
    {
        rec.fields[field_idx] = Some((owner_ptr, backing_ptr, len));
        ctx.last_cloned_array = None;
    }
    ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
    ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
    BRIDGE_OK
}

/// Pure-Rust runtime bridge trampoline for `CloneTyped([Float|Int; N])`
/// with exact `typed_copy_limits` budget and storage parity (Wave 5C-3B).
pub(crate) unsafe extern "C" fn jit_rt_clone_scalar_list(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    src_raw: i64,
    expected_len_raw: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) {
        return BRIDGE_DEOPT_AT_PC;
    }
    let vbc_pc = (packed_meta >> 32) as u32;
    let Ok(expected_len) = usize::try_from(expected_len_raw) else {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    };
    let alloc_bytes = match expected_len
        .checked_mul(std::mem::size_of::<Value>())
        .and_then(|b| b.checked_add(3 * std::mem::size_of::<Value>()))
    {
        Some(b) => b,
        None => {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
    };
    // Exact `copy_typed` work (1 root step for scalar element `CopyNode::Identity`)
    // and byte budget guards. Any refusal falls back cleanly to Tier-0 so
    // `copy_typed` emits the exact diagnostic with zero mutations here.
    if state.config.typed_copy_limits.max_work == 0
        || alloc_bytes > state.config.typed_copy_limits.max_allocation_bytes
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let src_val = Value::from_bits(src_raw as u64);
    let Some((src_data, len)) = list_storage::resolve_live_indexed_view::<false>(
        state,
        src_val,
        list_storage::ViewStorage::Array {
            length: Some(expected_len as u64),
        },
        false,
    ) else {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    };
    if len as usize != expected_len {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let mut new_backing = match state.heap.alloc_array(TypeId::UNIT, expected_len) {
        Ok(obj) => obj,
        Err(err) => return bridge_err(ctx, vbc_pc, Opcode::Extended, err),
    };
    state.record_allocation();
    if expected_len > 0 {
        // SAFETY: `resolve_live_indexed_view` validated `expected_len` live `Value`s at `src_data`.
        unsafe {
            std::ptr::copy_nonoverlapping(
                src_data.cast::<Value>(),
                new_backing.data_ptr().cast::<Value>(),
                expected_len,
            );
        }
    }
    let mut new_list = match state.heap.alloc_list_header(
        expected_len,
        expected_len,
        Value::from_ptr(new_backing.as_ptr() as *mut u8),
    ) {
        Ok(obj) => obj,
        Err(err) => {
            // SAFETY: `new_backing` was just allocated here and never published.
            let _ = unsafe { state.heap.free(new_backing) };
            return bridge_err(ctx, vbc_pc, Opcode::Extended, err);
        }
    };
    state.record_allocation();
    // SAFETY: both freshly allocated headers belong exclusively to this producer.
    unsafe {
        new_backing.bind_list_owner(&mut new_list, &state.heap);
    }
    let owner_ptr = new_list.as_ptr() as *mut u8;
    let backing_ptr = new_backing.as_ptr() as *mut u8;
    ctx.last_cloned_array = Some((owner_ptr, backing_ptr, expected_len));
    ctx.out_value = Value::from_ptr(owner_ptr).to_bits() as i64;
    ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
    ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
    ctx.stats.allocated_bytes = ctx.stats.allocated_bytes.saturating_add(alloc_bytes as u64);
    BRIDGE_OK
}

/// Pure-Rust runtime bridge trampoline for `DropTyped([Float|Int; N])` on a
/// frame-local `ViewKind::LocalOwned` slot (Wave 5C-3B).
///
/// Frees the private backing + header deterministically once all ownership and
/// projection guards pass, and retires `src_reg` to `Unit`. Any zero-budget
/// refusal falls back cleanly to Tier-0 before mutating state.
pub(crate) unsafe extern "C" fn jit_rt_drop_scalar_list(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    src_raw: i64,
    expected_len_raw: i64,
) -> u32 {
    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) || state.config.typed_copy_limits.max_work == 0 {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let view_idx = (packed_meta & 0xFF) as usize;
    let src_reg = ((packed_meta >> 8) & 0xFFFF) as u16;
    let val = Value::from_bits(src_raw as u64);
    if !val.is_unit()
        && val.is_regular_ptr()
        && view_idx < ctx.view_count
        && view_idx < super::verify::MAX_JIT_VIEWS
    {
        let meta = ctx.local_list_meta[view_idx];
        // SAFETY: `view_idx < ctx.view_count` inside the live view array.
        let view_len = unsafe { (*ctx.views.add(view_idx)).len };
        let val_addr = val.as_ptr::<u8>().addr();
        if !meta.owner_ptr.is_null()
            && !meta.backing_ptr.is_null()
            && meta.owner_ptr.addr() == val_addr
            && view_len == expected_len_raw as u64
            && !state.heap.has_projections(meta.owner_ptr.addr())
            && !state.heap.has_projections(meta.backing_ptr.addr())
            && let Some(owner_obj) = state
                .heap
                .get_object(meta.owner_ptr.wrapping_add(crate::interpreter::heap::OBJECT_HEADER_SIZE))
            && let Some(backing_obj) = state
                .heap
                .get_object(meta.backing_ptr.wrapping_add(crate::interpreter::heap::OBJECT_HEADER_SIZE))
            && backing_obj.issued_to_list(owner_obj.header(), &state.heap)
        {
            // SAFETY: both objects belong exclusively to this frame-local list,
            // carry zero projections, and `src_reg` is retired immediately below.
            let _ = unsafe { state.heap.free(backing_obj) };
            let _ = unsafe { state.heap.free(owner_obj) };
            // SAFETY: `view_idx < ctx.view_count`.
            unsafe {
                *ctx.views.add(view_idx) = JitArrayView::default();
            }
            ctx.local_list_caps[view_idx] = 0;
            ctx.local_list_hdrs[view_idx] = std::ptr::null_mut();
            ctx.local_list_meta[view_idx] = LocalListProvenance::default();
        }
    }
    cbgr::retire_register(&mut state.registers, ctx.reg_base, Reg(src_reg));
    if !ctx.regs_ptr.is_null() && usize::from(src_reg) < ctx.regs_len {
        // SAFETY: `src_reg < ctx.regs_len` inside the live native register window.
        unsafe {
            *ctx.regs_ptr.add(usize::from(src_reg)) = Value::unit().to_bits() as i64;
        }
    }
    ctx.out_value = Value::unit().to_bits() as i64;
    ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
    ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
    BRIDGE_OK
}

/// Packs `(dst_reg, owner_view_idx, dst_view_idx, call_pc)` into one 64-bit
/// register argument for `jit_rt_call_native_ref_owner` (Wave 5C-3C).
#[inline]
pub(crate) const fn pack_ref_call_meta(
    dst_reg: u16,
    owner_view_idx: u8,
    dst_view_idx: u8,
    call_pc: u32,
) -> u64 {
    (dst_reg as u64)
        | ((owner_view_idx as u64) << 16)
        | ((dst_view_idx as u64) << 24)
        | ((call_pc as u64) << 32)
}

/// Pure-Rust runtime bridge trampoline for `DropTyped(ConcreteRecord)` on a
/// frame-local `OwnedRecord` tracked in `ctx.local_records` (Wave 5C-3C).
///
/// Deterministically frees the owned record and any privately owned scalar
/// array fields once all ownership, refcount, and projection guards pass, and
/// retires `src_reg` to `Unit`. Any zero-budget refusal falls back to Tier-0.
pub(crate) unsafe extern "C" fn jit_rt_drop_owned_record(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    obj_raw: i64,
    expected_type_id_raw: i64,
) -> u32 {
    use crate::interpreter::heap::OBJECT_HEADER_SIZE;

    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed for this native window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state) || state.config.typed_copy_limits.max_work == 0 {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let src_reg = ((packed_meta >> 8) & 0xFFFF) as u16;
    let expected_type_id = TypeId(expected_type_id_raw as u32);
    let val = Value::from_bits(obj_raw as u64);
    if !val.is_unit()
        && val.is_regular_ptr()
        && let Some(rec) = ctx.take_local_record(val.as_ptr::<u8>().addr())
        && rec.type_id == expected_type_id
        && !state.heap.has_projections(rec.record_ptr.addr())
        && let Some(record_obj) = state
            .heap
            .get_object(rec.record_ptr.wrapping_add(OBJECT_HEADER_SIZE))
        && record_obj.type_id() == expected_type_id
        && record_obj.header().refcount == 1
    {
        let mut field_objs: [Option<(crate::interpreter::heap::Object, crate::interpreter::heap::Object)>;
            MAX_LOCAL_RECORD_FIELDS] = [const { None }; MAX_LOCAL_RECORD_FIELDS];
        let mut all_fields_safe = true;
        for (dst, entry) in field_objs
            .iter_mut()
            .zip(rec.fields.iter().take(rec.field_count))
        {
            if let Some((owner_ptr, backing_ptr, _)) = *entry {
                if !state.heap.has_projections(owner_ptr.addr())
                    && !state.heap.has_projections(backing_ptr.addr())
                    && let Some(owner_obj) = state
                        .heap
                        .get_object(owner_ptr.wrapping_add(OBJECT_HEADER_SIZE))
                    && let Some(backing_obj) = state
                        .heap
                        .get_object(backing_ptr.wrapping_add(OBJECT_HEADER_SIZE))
                    && owner_obj.header().refcount == 1
                    && backing_obj.issued_to_list(owner_obj.header(), &state.heap)
                {
                    *dst = Some((owner_obj, backing_obj));
                } else {
                    all_fields_safe = false;
                    break;
                }
            }
        }
        if all_fields_safe {
            for (owner_obj, backing_obj) in field_objs.into_iter().flatten() {
                // SAFETY: each field `(owner_obj, backing_obj)` was constructed
                // privately for `record_obj`, carries refcount 1 and zero
                // projections, and `record_obj` itself is retired immediately below.
                let _ = unsafe { state.heap.free(backing_obj) };
                let _ = unsafe { state.heap.free(owner_obj) };
            }
            // SAFETY: `record_obj` belongs exclusively to this local owner with
            // zero projections and `src_reg` is retired immediately below.
            let _ = unsafe { state.heap.free(record_obj) };
        }
    }
    cbgr::retire_register(&mut state.registers, ctx.reg_base, Reg(src_reg));
    if !ctx.regs_ptr.is_null() && usize::from(src_reg) < ctx.regs_len {
        // SAFETY: `src_reg < ctx.regs_len` inside the live native register window.
        unsafe {
            *ctx.regs_ptr.add(usize::from(src_reg)) = Value::unit().to_bits() as i64;
        }
    }
    ctx.out_value = Value::unit().to_bits() as i64;
    ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
    ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
    BRIDGE_OK
}

/// Pure-Rust runtime bridge trampoline for an atomic non-escaping
/// `Ref + [Mov] + Call` from a native OSR loop to a compiled whole-function
/// native callee borrowing a frame-local `LocalOwned` array or `OwnedRecord`
/// and returning a scalar, `OwnedRecord`, or `LocalOwned` array (Wave 5C-3C).
///
/// For pure read-only callees (`entry.can_link_read_only()`), builds the
/// callee's view table in O(1) directly from the caller's validated owner and
/// invokes `entry_ptr` with zero heap lookups and zero guest frame push.
/// For allocating callees returning an `OwnedRecord` or fixed scalar array,
/// transfers the child's `LocalRecordProvenance` / `LocalListProvenance`
/// directly into the caller's `JitRuntimeContext`.
pub(crate) unsafe extern "C" fn jit_rt_call_native_ref_owner(
    ctx_ptr: *mut JitRuntimeContext,
    packed_meta: u64,
    owner_raw: i64,
    callee_id_raw: i64,
) -> u32 {
    use super::verify::{MAX_JIT_VIEWS, ViewKind};
    use crate::interpreter::heap::OBJECT_HEADER_SIZE;

    if ctx_ptr.is_null() {
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx_ptr` points to the live stack-allocated `JitRuntimeContext`.
    let ctx = unsafe { &mut *ctx_ptr };
    if ctx.state.is_null() || ctx.jit_slots.is_null() || ctx.metered {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let callee_idx = callee_id_raw as usize;
    if callee_idx >= ctx.jit_slots_len {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ctx.state` is exclusively borrowed and `ctx.jit_slots` points to
    // the immutable `JitCache::slots` slice alive for the enclosing window.
    let state = unsafe { &mut *ctx.state };
    if !pre_effect_guard(ctx, state)
        || state.config.count_instructions
        || state.config.trace_enabled
        || state.config.typed_copy_limits.max_work == 0
        || state.current_exception.is_some()
        || state.has_active_local_borrows()
        || state.cbgr_deref_source.is_some()
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `callee_idx < ctx.jit_slots_len`.
    let jit_slots = unsafe { std::slice::from_raw_parts(ctx.jit_slots, ctx.jit_slots_len) };
    let super::JitSlot::Compiled(entry) = &jit_slots[callee_idx] else {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    };
    let callee_vps = entry.view_params();
    if callee_vps.is_empty()
        || callee_vps.len() > MAX_JIT_VIEWS
        || !super::fits_unmetered(
            state.global_instruction_count,
            entry.max_segment_steps(),
            entry.has_backedge(),
        )
        || !state
            .call_stack
            .can_push_frames(1 + usize::from(entry.nested_frames()))
        || usize::from(entry.frame_reg_count()) + entry.nested_registers() as usize
            > state.registers.frame_room()
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }

    let dst_reg = Reg((packed_meta & 0xFFFF) as u16);
    let owner_view_idx = ((packed_meta >> 16) & 0xFF) as usize;
    let dst_view_idx = ((packed_meta >> 24) & 0xFF) as usize;
    let call_pc = (packed_meta >> 32) as u32;

    // Assemble the callee's validated view table in O(1) directly from the
    // caller's owned `LocalOwned` array or `LocalRecordProvenance`.
    let mut child_views = [JitArrayView::default(); MAX_JIT_VIEWS];
    if owner_view_idx != 0xFF {
        if ctx.views.is_null() || owner_view_idx >= ctx.view_count {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
        // SAFETY: `owner_view_idx < ctx.view_count`.
        let caller_v = unsafe { *ctx.views.add(owner_view_idx) };
        if caller_v.data.is_null() {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
        match callee_vps[0].kind {
            ViewKind::FixedArray { length, .. } if caller_v.len == length => {}
            ViewKind::List { .. } | ViewKind::DynamicArray { .. } => {}
            _ => {
                ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                return BRIDGE_DEOPT_AT_PC;
            }
        }
        if callee_vps[0].writable || callee_vps[0].param_idx != 0 {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
        child_views[0] = caller_v;
        for vp in &callee_vps[1..] {
            if !matches!(vp.kind, ViewKind::LocalOwned { .. }) {
                ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                return BRIDGE_DEOPT_AT_PC;
            }
        }
    } else {
        let owner_val = Value::from_bits(owner_raw as u64);
        if !owner_val.is_regular_ptr() {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
        let Some(&rec) = ctx.find_local_record(owner_val.as_ptr::<u8>().addr()) else {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        };
        let ViewKind::Record {
            type_id,
            field_count,
        } = callee_vps[0].kind
        else {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        };
        if callee_vps[0].writable
            || callee_vps[0].param_idx != 0
            || rec.type_id != type_id
            || rec.field_count != usize::from(field_count)
        {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
        }
        child_views[0] = JitArrayView {
            data: rec.record_ptr.wrapping_add(OBJECT_HEADER_SIZE).cast::<u64>(),
            len: u64::from(field_count),
        };
        for (i, vp) in callee_vps.iter().enumerate().skip(1) {
            match vp.kind {
                ViewKind::RecordFieldArray {
                    owner_view_idx: 0,
                    field_idx,
                    fixed_len,
                    ..
                } if !vp.writable => {
                    let Some((_, backing_ptr, len)) =
                        rec.fields.get(usize::from(field_idx)).copied().flatten()
                    else {
                        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                        return BRIDGE_DEOPT_AT_PC;
                    };
                    if fixed_len.is_some_and(|fl| len as u64 != fl) {
                        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                        return BRIDGE_DEOPT_AT_PC;
                    }
                    child_views[i] = JitArrayView {
                        data: backing_ptr.wrapping_add(OBJECT_HEADER_SIZE).cast::<u64>(),
                        len: len as u64,
                    };
                }
                ViewKind::LocalOwned { .. } => {}
                _ => {
                    ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                    return BRIDGE_DEOPT_AT_PC;
                }
            }
        }
    }

    let reg_count = usize::from(entry.register_count());
    let mut storage =
        [std::mem::MaybeUninit::<i64>::uninit(); super::verify::MAX_JIT_REGISTERS as usize];
    for slot in &mut storage[..reg_count] {
        slot.write(0);
    }
    // SAFETY: `0..reg_count` were initialized immediately above and
    // `reg_count <= MAX_JIT_REGISTERS` is enforced at verification time.
    let child_regs = unsafe {
        std::slice::from_raw_parts_mut(storage.as_mut_ptr().cast::<i64>(), reg_count)
    };
    child_regs[0] = owner_raw;
    let fuel: u64 = if state.config.cancel_flag.is_some() || ctx.timeout_deadline.is_some() {
        65_536
    } else {
        super::NATIVE_FUEL
    };

    // Fast path 1: pure read-only callee (`purity`, `integration`, `coh_e`,
    // `trace`, `is_hermitian`, ...) — zero guest frame push, zero bridge ctx.
    if entry.can_link_read_only() && dst_view_idx == 0xFF {
        let mut retired = 0u64;
        let exit = match super::run_counted_window(
            entry.entry_ptr(),
            child_regs,
            super::NativeViews::Fixed(&mut child_views[..callee_vps.len()]),
            fuel,
            &mut retired,
            #[cfg(feature = "dispatch_samples")]
            &mut 0,
        ) {
            Ok(exit) => exit,
            Err(err) => return bridge_err(ctx, call_pc, Opcode::Call, err),
        };
        if exit.status == super::backend::STATUS_NORMAL_RETURN {
            state.global_instruction_count = state
                .global_instruction_count
                .saturating_add(exit.consumed(fuel));
            ctx.out_value = exit.value;
            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
            ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
            return BRIDGE_OK;
        }
        // Pure read-only callee committed zero mutations: cleanly deopt caller to `ref_pc`.
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }

    // Fast path 2: allocating callee returning `OwnedRecord` or `LocalOwned`
    // array (`from_cholesky`, `sigma`, ...). Push a lightweight guest frame so
    // callee `cbgr::retire_register` calls stay isolated in `child_base`.
    let callee_id = FunctionId(callee_id_raw as u32);
    let parent_depth = state.call_stack.depth();
    let saved_handlers_len = state.exception_handlers.len();
    let guest_width = entry.frame_reg_count();
    let Ok(child_base) = state
        .call_stack
        .push_frame(callee_id, guest_width, call_pc, dst_reg)
    else {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    };
    if state.registers.try_push_frame(guest_width).is_err() {
        let _ = state.call_stack.pop_frame();
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    state
        .registers
        .set(child_base, Reg(0), Value::from_bits(owner_raw as u64));
    if let Some(frame) = state.call_stack.current_mut() {
        frame.parameter_convention_checked = true;
    }

    let mut child_ctx = JitRuntimeContext::new(
        state,
        child_base,
        jit_slots,
        &[],
        &mut child_views[..callee_vps.len()],
        callee_vps,
        ctx.max_instructions,
        state.global_instruction_count,
        false,
        ctx.timeout_deadline,
    );
    child_ctx.regs_ptr = child_regs.as_mut_ptr();
    child_ctx.regs_len = reg_count;

    let mut retired = 0u64;
    let exit = match super::run_counted_window(
        entry.entry_ptr(),
        child_regs,
        super::NativeViews::Refreshable(&mut child_ctx),
        fuel,
        &mut retired,
        #[cfg(feature = "dispatch_samples")]
        &mut 0,
    ) {
        Ok(exit) => exit,
        Err(err) => {
            state.exception_handlers.truncate(saved_handlers_len);
            let _ = state.call_stack.pop_frame();
            state.registers.pop_frame(child_base);
            ctx.stats.merge(child_ctx.stats);
            return bridge_err(ctx, call_pc, Opcode::Call, err);
        }
    };
    ctx.stats.merge(child_ctx.stats);

    if exit.status == super::backend::STATUS_NORMAL_RETURN {
        state.global_instruction_count = state
            .global_instruction_count
            .saturating_add(exit.consumed(fuel));
        let _ = state.call_stack.pop_frame();
        state.registers.pop_frame(child_base);
        let ret_val = Value::from_bits(exit.value as u64);
        if dst_view_idx != 0xFF {
            if ctx.views.is_null()
                || dst_view_idx >= ctx.view_count
                || !ret_val.is_regular_ptr()
            {
                if !ctx.regs_ptr.is_null() && usize::from(dst_reg.0) < ctx.regs_len {
                    // SAFETY: `dst_reg.0 < ctx.regs_len`.
                    unsafe { *ctx.regs_ptr.add(usize::from(dst_reg.0)) = exit.value };
                }
                ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                return BRIDGE_DEOPT_NEXT_PC;
            }
            let ret_addr = ret_val.as_ptr::<u8>().addr();
            let mut transferred = false;
            for j in 0..callee_vps.len() {
                let meta = child_ctx.local_list_meta[j];
                if !meta.owner_ptr.is_null()
                    && !meta.backing_ptr.is_null()
                    && meta.owner_ptr.addr() == ret_addr
                {
                    // SAFETY: `dst_view_idx < ctx.view_count`.
                    unsafe {
                        *ctx.views.add(dst_view_idx) = child_views[j];
                    }
                    ctx.local_list_caps[dst_view_idx] = child_ctx.local_list_caps[j];
                    ctx.local_list_hdrs[dst_view_idx] = child_ctx.local_list_hdrs[j];
                    ctx.local_list_meta[dst_view_idx] = LocalListProvenance {
                        after_new_pc: call_pc,
                        root_reg: dst_reg,
                        owner_ptr: meta.owner_ptr,
                        backing_ptr: meta.backing_ptr,
                        cap: meta.cap,
                    };
                    transferred = true;
                    break;
                }
            }
            if !transferred {
                if !ctx.regs_ptr.is_null() && usize::from(dst_reg.0) < ctx.regs_len {
                    // SAFETY: `dst_reg.0 < ctx.regs_len`.
                    unsafe { *ctx.regs_ptr.add(usize::from(dst_reg.0)) = exit.value };
                }
                ctx.out_value = exit.value;
                ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                return BRIDGE_DEOPT_NEXT_PC;
            }
        } else if ret_val.is_regular_ptr()
            && let Some(rec) = child_ctx.take_local_record(ret_val.as_ptr::<u8>().addr())
        {
            ctx.push_local_record(rec);
        }
        ctx.out_value = exit.value;
        ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
        ctx.stats.native_continuations = ctx.stats.native_continuations.saturating_add(1);
        return BRIDGE_OK;
    }

    // Cold path: pre-effect deopt at callee PC 0 (zero effects committed).
    if exit.status == super::backend::STATUS_DEOPT_TO_TIER0
        && exit.vbc_pc == 0
        && child_ctx.stats.allocated_bytes == 0
    {
        state.exception_handlers.truncate(saved_handlers_len);
        let _ = state.call_stack.pop_frame();
        state.registers.pop_frame(child_base);
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }

    // Cold path: child deopted or raised a runtime error after partial work.
    state.global_instruction_count = state
        .global_instruction_count
        .saturating_add(exit.consumed(fuel));
    if let Err(err) = super::materialize_live_regs(
        state,
        child_base,
        guest_width,
        child_regs,
        entry.slot_kinds_at_pc(exit.vbc_pc),
        &child_views[..callee_vps.len()],
    ) {
        state.exception_handlers.truncate(saved_handlers_len);
        let _ = state.call_stack.pop_frame();
        state.registers.pop_frame(child_base);
        return bridge_err(ctx, call_pc, Opcode::Call, err);
    }

    let child_handlers = state.exception_handlers.split_off(saved_handlers_len);
    let parent_handlers = std::mem::replace(&mut state.exception_handlers, child_handlers);

    let outcome = if exit.status == super::backend::STATUS_RUNTIME_ERROR {
        let err = child_ctx.pending_error.take().unwrap_or_else(|| {
            InterpreterError::InvalidBytecode {
                pc: exit.vbc_pc as usize,
                message: "missing child runtime bridge error".into(),
            }
        });
        let err_pc = child_ctx.pending_error_pc as usize;
        let err_op = child_ctx.pending_error_opcode;
        state.call_stack.set_pc(exit.vbc_pc.saturating_add(1));
        match crate::interpreter::dispatch_table::handle_runtime_bridge_error(
            state,
            parent_depth,
            err_pc,
            err_op,
            err,
        ) {
            Ok(true) => {
                crate::interpreter::dispatch_table::dispatch_loop_table_with_entry_depth(
                    state,
                    parent_depth,
                )
            }
            Ok(false) => Err(InterpreterError::InvalidBytecode {
                pc: err_pc,
                message: "unhandled child runtime bridge error".into(),
            }),
            Err(unhandled) => Err(unhandled),
        }
    } else {
        state.call_stack.set_pc(exit.vbc_pc);
        crate::interpreter::dispatch_table::dispatch_loop_table_with_entry_depth(
            state,
            parent_depth,
        )
    };

    while state.call_stack.depth() > parent_depth {
        if let Ok(frame) = state.call_stack.pop_frame() {
            state.registers.pop_frame(frame.reg_base);
        } else {
            break;
        }
    }
    state.exception_handlers = parent_handlers;

    match outcome {
        Ok(val) => {
            let raw = if entry.returns_tagged_value {
                val.to_bits() as i64
            } else {
                super::unbox_slot_kind(val, entry.return_slot_kind())
                    .unwrap_or(val.to_bits() as i64)
            };
            if !ctx.regs_ptr.is_null() && usize::from(dst_reg.0) < ctx.regs_len {
                // SAFETY: `dst_reg.0 < ctx.regs_len`.
                unsafe { *ctx.regs_ptr.add(usize::from(dst_reg.0)) = raw };
            }
            ctx.out_value = raw;
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            // Deopt cleanly to next_pc so caller resumes with Tier-0-owned result.
            BRIDGE_DEOPT_NEXT_PC
        }
        Err(err) => bridge_err(ctx, call_pc, Opcode::Call, err),
    }
}

#[cfg(test)]
#[path = "../../tests/interpreter/jit_text_clone.rs"]
mod clone_tests;
