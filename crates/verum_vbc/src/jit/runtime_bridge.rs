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
    cbgr, exceptions, jit_views, list_storage, text_storage,
};
use crate::module::ConstId;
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
    pub(crate) fn new(
        state: &mut InterpreterState,
        reg_base: u32,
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
            let mut sa = [0u8; 6];
            let mut sb = [0u8; 6];
            if let (Some(ha), Some(pb)) = (
                resolve_cached_text_bytes(&mut ctx.text_cache, state, a, &mut sa),
                resolve_cached_text_bytes(&mut ctx.text_cache, state, b, &mut sb),
            ) {
                Ok(i64::from(ha.starts_with(pb)))
            } else {
                text_storage::has_prefix(state, a, b).map(i64::from)
            }
        }
        TEXT_OP_HAS_SUFFIX => {
            let b = Value::from_bits(arg_b as u64);
            let mut sa = [0u8; 6];
            let mut sb = [0u8; 6];
            if let (Some(ha), Some(sb_bytes)) = (
                resolve_cached_text_bytes(&mut ctx.text_cache, state, a, &mut sa),
                resolve_cached_text_bytes(&mut ctx.text_cache, state, b, &mut sb),
            ) {
                Ok(i64::from(ha.ends_with(sb_bytes)))
            } else {
                text_storage::has_suffix(state, a, b).map(i64::from)
            }
        }
        TEXT_OP_EQ => {
            let b = Value::from_bits(arg_b as u64);
            let mut sa = [0u8; 6];
            let mut sb = [0u8; 6];
            if let (Some(ha), Some(hb)) = (
                resolve_cached_text_bytes(&mut ctx.text_cache, state, a, &mut sa),
                resolve_cached_text_bytes(&mut ctx.text_cache, state, b, &mut sb),
            ) {
                Ok(i64::from(ha == hb))
            } else {
                text_storage::eq_checked(state, a, b).map(i64::from)
            }
        }
        TEXT_OP_INT_TO_TEXT => {
            text_storage::decimal_text(state, arg_a).map(|v| v.to_bits() as i64)
        }
        TEXT_OP_BYTE_LEN => {
            let mut sa = [0u8; 6];
            if let Some(ha) = resolve_cached_text_bytes(&mut ctx.text_cache, state, a, &mut sa) {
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

/// Resolve a `SmallString` or validated direct heap `Text` against the
/// window-scoped 2-slot cache (`Slot 0` = transient heap Text, `Slot 1` =
/// immutable `MODULE_LITERAL`). Returns `None` for references, byte slices,
/// or invalid values so callers fall through to canonical `text_storage::*`.
#[inline]
fn resolve_cached_text_bytes<'a>(
    cache: &mut [CachedTextSlice; 2],
    state: &'a InterpreterState,
    val: Value,
    small_buf: &'a mut [u8; 6],
) -> Option<&'a [u8]> {
    if val.is_small_string() {
        let ss = val.as_small_string();
        let len = ss.len();
        small_buf[..len].copy_from_slice(ss.as_bytes());
        return Some(&small_buf[..len]);
    }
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

#[cfg(test)]
#[path = "../../tests/interpreter/jit_text_clone.rs"]
mod clone_tests;
