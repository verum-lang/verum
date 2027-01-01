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
use crate::interpreter::dispatch_table::handlers::{jit_views, list_storage};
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

/// Live VM bridge state passed as the 7th parameter to `JitEntryFn`.
/// Allocated on the Rust caller's stack for the duration of one native window.
#[repr(C)]
pub(crate) struct JitRuntimeContext {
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
        Self {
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
