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
    cbgr, exceptions, jit_views, list_storage, map_probe, method_dispatch, text_storage,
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

/// Verified direct stdlib method descriptor attached to a compiled OSR region
/// (T6999). Indexed by `spec_idx` in `jit_rt_direct_method` so all 4 method
/// shapes (`Map.get`, `Map.insert`, `Maybe.unwrap_or`, `Maybe.unwrap`) share
/// the uniform 4-register ABI across AArch64, SysV AMD64, and Win64.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DirectMethodEntry {
    pub kind: map_probe::DirectMethodKind,
    pub val_kind: ScalarSlotKind,
    /// For `MapInsert`, this is the owning `Map` register (`RefLocal.src`),
    /// NOT the ephemeral `RefLocal.dst`; for other kinds, it is `CallM.receiver`.
    pub recv_reg: u16,
    /// First argument register (`key_reg` for `MapGet`/`MapInsert`, `default_reg`
    /// for `MaybeUnwrapOr`, unused `0` for `MaybeUnwrap`).
    pub arg0_reg: u16,
    /// Exact pre-sequence VBC PC (`RefLocal` for `MapInsert`, `SetCallWitness`
    /// for `MapGet`/`MaybeUnwrapOr`/`MaybeUnwrap`) to resume on pre-effect deopt.
    pub resume_pc: u32,
    /// Exact `CallM` VBC PC reported on runtime error.
    pub call_pc: u32,
    /// Number of VBC instructions covered by the atomic sequence (2 or 3).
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

const _: () = assert!(std::mem::offset_of!(JitRuntimeContext, out_value) == 0);
const _: () = assert!(std::mem::size_of::<CachedTextSlice>() == 32);
const _: () = assert!(std::mem::size_of::<CachedListSlice>() == 24);
const _: () = assert!(CTX_OFF_SLOT0_BITS % 8 == 0);
const _: () = assert!(CTX_OFF_SLOT1_BITS % 8 == 0);
const _: () = assert!(CTX_OFF_SLOT1_CONST_ID % 4 == 0);
const _: () = assert!(CTX_OFF_LIST_BITS % 8 == 0);
const _: () = assert!(CTX_OFF_LIST_DATA % 8 == 0);
const _: () = assert!(CTX_OFF_LIST_LEN % 8 == 0);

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
            Ok((value, bytes)) => {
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
            ctx.text_cache[0] = CachedTextSlice::default();
            text_storage::split_checked_with_view(state, a, b).map(|(list_val, (data, len))| {
                ctx.list_cache = CachedListSlice {
                    bits: list_val.to_bits(),
                    data,
                    len,
                };
                list_val.to_bits() as i64
            })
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
        map_probe::DirectMethodKind::MapGet { map_tid, maybe_tid } => {
            let map_val = Value::from_bits(arg0_raw as u64);
            let key_val = Value::from_bits(arg1_raw as u64);
            match map_probe::try_direct_map_get_text_scalar(state, map_val, key_val, map_tid) {
                Ok(None) => {
                    ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                    BRIDGE_DEOPT_AT_PC
                }
                Ok(Some((found, key_freed))) => {
                    if key_freed {
                        cbgr::retire_register(&mut state.registers, ctx.reg_base, Reg(spec.arg0_reg));
                        if !ctx.regs_ptr.is_null() && usize::from(spec.arg0_reg) < ctx.regs_len {
                            // SAFETY: `spec.arg0_reg < ctx.regs_len` inside live native register window.
                            unsafe {
                                *ctx.regs_ptr.add(usize::from(spec.arg0_reg)) =
                                    Value::unit().to_bits() as i64;
                            }
                        }
                        ctx.text_cache[0] = CachedTextSlice::default();
                    }
                    let allocated = match found {
                        Some(v) => method_dispatch::alloc_variant_with_payload(
                            state,
                            maybe_tid,
                            verum_common::well_known_types::maybe_success_tag(),
                            v,
                        ),
                        None => method_dispatch::alloc_unit_variant(
                            state,
                            maybe_tid,
                            verum_common::well_known_types::maybe_none_tag(),
                        ),
                    };
                    match allocated {
                        Ok(result) => {
                            ctx.out_value = result.to_bits() as i64;
                            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
                            ctx.stats.native_continuations =
                                ctx.stats.native_continuations.saturating_add(1);
                            BRIDGE_OK
                        }
                        Err(err) => bridge_err(ctx, spec.call_pc, Opcode::CallM, err),
                    }
                }
                Err(err) => bridge_err(ctx, spec.call_pc, Opcode::CallM, err),
            }
        }
        map_probe::DirectMethodKind::MapInsert { map_tid, maybe_tid } => {
            if ctx.regs_ptr.is_null() || usize::from(spec.recv_reg) >= ctx.regs_len {
                ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                return BRIDGE_DEOPT_AT_PC;
            }
            let Some(new_val) = box_small_scalar(arg1_raw, spec.val_kind) else {
                ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                return BRIDGE_DEOPT_AT_PC;
            };
            // SAFETY: `spec.recv_reg < ctx.regs_len` inside live native register window.
            let map_bits = unsafe { *ctx.regs_ptr.add(usize::from(spec.recv_reg)) } as u64;
            let map_val = Value::from_bits(map_bits);
            let key_val = Value::from_bits(arg0_raw as u64);
            match map_probe::try_direct_map_insert_text_scalar_hit(
                state, map_val, key_val, new_val, map_tid,
            ) {
                Ok(None) => {
                    ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                    BRIDGE_DEOPT_AT_PC
                }
                Ok(Some((old_val, key_freed))) => {
                    if key_freed {
                        cbgr::retire_register(&mut state.registers, ctx.reg_base, Reg(spec.arg0_reg));
                        if usize::from(spec.arg0_reg) < ctx.regs_len {
                            // SAFETY: `spec.arg0_reg < ctx.regs_len` inside live native register window.
                            unsafe {
                                *ctx.regs_ptr.add(usize::from(spec.arg0_reg)) =
                                    Value::unit().to_bits() as i64;
                            }
                        }
                        ctx.text_cache[0] = CachedTextSlice::default();
                    }
                    match method_dispatch::alloc_variant_with_payload(
                        state,
                        maybe_tid,
                        verum_common::well_known_types::maybe_success_tag(),
                        old_val,
                    ) {
                        Ok(result) => {
                            ctx.out_value = result.to_bits() as i64;
                            ctx.stats.runtime_calls = ctx.stats.runtime_calls.saturating_add(1);
                            ctx.stats.native_continuations =
                                ctx.stats.native_continuations.saturating_add(1);
                            BRIDGE_OK
                        }
                        Err(err) => bridge_err(ctx, spec.call_pc, Opcode::CallM, err),
                    }
                }
                Err(err) => bridge_err(ctx, spec.call_pc, Opcode::CallM, err),
            }
        }
        map_probe::DirectMethodKind::MaybeUnwrapOr { maybe_tid }
        | map_probe::DirectMethodKind::MaybeUnwrap { maybe_tid } => {
            let has_default = matches!(
                spec.kind,
                map_probe::DirectMethodKind::MaybeUnwrapOr { .. }
            );
            let maybe_val = Value::from_bits(arg0_raw as u64);
            // Pre-validate that any `Some` payload unboxes cleanly into
            // `spec.val_kind` BEFORE freeing the `Maybe` variant so a mismatched
            // runtime payload always deopts cleanly with zero mutations.
            let pre_unboxed = if maybe_val.is_regular_ptr()
                && !maybe_val.is_nil()
                && state.heap.contains(maybe_val.as_ptr())
            {
                let ptr = maybe_val
                    .as_ptr::<crate::interpreter::ObjectHeader>();
                // SAFETY: `state.heap.contains(ptr)` proved a live managed header.
                let header = unsafe { &*ptr };
                if header.is_valid()
                    && header
                        .flags
                        .contains(crate::interpreter::ObjectFlags::VARIANT)
                    && header.size >= 8
                {
                    // SAFETY: `header.size >= 8` covers `[tag, field_count]`.
                    let payload_base = unsafe {
                        maybe_val
                            .as_ptr::<u8>()
                            .add(crate::interpreter::OBJECT_HEADER_SIZE)
                    };
                    let tag = unsafe { payload_base.cast::<u32>().read() };
                    let field_count = unsafe { payload_base.add(4).cast::<u32>().read() };
                    let some_tag = verum_common::well_known_types::maybe_success_tag();
                    let none_tag = verum_common::well_known_types::maybe_none_tag();
                    if tag == some_tag
                        && field_count == 1
                        && header.size as usize == 8 + std::mem::size_of::<Value>()
                    {
                        // SAFETY: `header.size == 16` covers single payload Value at +8.
                        let payload = unsafe { payload_base.add(8).cast::<Value>().read() };
                        super::unbox_slot_kind(payload, spec.val_kind)
                    } else if tag == none_tag && field_count == 0 && header.size == 8 && has_default
                    {
                        Some(arg1_raw)
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            };
            let Some(unboxed_raw) = pre_unboxed else {
                ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                return BRIDGE_DEOPT_AT_PC;
            };
            let default_opt = has_default.then_some(Value::unit());
            match map_probe::try_direct_maybe_unwrap_scalar(
                state,
                maybe_val,
                default_opt,
                maybe_tid,
            ) {
                Ok(None) => {
                    ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
                    BRIDGE_DEOPT_AT_PC
                }
                Ok(Some(_)) => {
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
                Err(err) => bridge_err(ctx, spec.call_pc, Opcode::CallM, err),
            }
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
    if !maybe_val.is_regular_ptr()
        || maybe_val.is_nil()
        || !state.heap.contains(maybe_val.as_ptr())
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let ptr = maybe_val.as_ptr::<crate::interpreter::ObjectHeader>();
    let addr = ptr as usize;
    if (!state.cbgr_mutable_ptrs.is_empty() && state.cbgr_mutable_ptrs.contains(&addr))
        || state.heap.has_projections(addr)
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `state.heap.contains(ptr)` proved a live managed allocation.
    let header = unsafe { &*ptr };
    if !header.is_valid()
        || header.generation == 0
        || !header
            .flags
            .contains(crate::interpreter::ObjectFlags::VARIANT)
        || header
            .flags
            .contains(crate::interpreter::ObjectFlags::MODULE_LITERAL)
        || header.size < 8
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `header.size >= 8` covers `[tag, field_count]`.
    let payload_base = unsafe {
        maybe_val
            .as_ptr::<u8>()
            .add(crate::interpreter::OBJECT_HEADER_SIZE)
    };
    let tag = unsafe { payload_base.cast::<u32>().read() };
    let field_count = unsafe { payload_base.add(4).cast::<u32>().read() };
    if header.type_id != TypeId::MAYBE
        && header.type_id != maybe_tid
        && header.type_id.0 != 0x8000u32.saturating_add(tag)
    {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    let some_tag = verum_common::well_known_types::maybe_success_tag();
    let none_tag = verum_common::well_known_types::maybe_none_tag();
    let valid_shape = if tag == some_tag
        && field_count == 1
        && header.size as usize == 8 + std::mem::size_of::<Value>()
    {
        // SAFETY: `header.size == 16` covers single payload Value at +8.
        let payload = unsafe { payload_base.add(8).cast::<Value>().read() };
        payload.is_int() || payload.is_float() || payload.is_bool() || payload.is_unit()
    } else {
        tag == none_tag && field_count == 0 && header.size == 8
    };
    if !valid_shape {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    }
    // SAFETY: `ptr` is a live, unprojected, non-literal managed variant
    // holding only scalar or unit payload.
    let Some(obj) = (unsafe { crate::interpreter::Object::from_raw(ptr) }) else {
        ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
        return BRIDGE_DEOPT_AT_PC;
    };
    unsafe { state.heap.free(obj) };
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
    if !arg0.is_small_string() {
        let bits = arg0.to_bits();
        let cached = bits != 0
            && (ctx.text_cache[0].bits == bits || ctx.text_cache[1].bits == bits);
        if !cached && text_storage::TextStorage::checked(state, arg0).is_err() {
            ctx.stats.reentries = ctx.stats.reentries.saturating_add(1);
            return BRIDGE_DEOPT_AT_PC;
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
    let mut storage = [0i64; super::verify::MAX_JIT_REGISTERS as usize];
    let child_regs = &mut storage[..reg_count];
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

#[cfg(test)]
#[path = "../../tests/interpreter/jit_text_clone.rs"]
mod clone_tests;
