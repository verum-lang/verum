//! Function table dispatch for VBC interpreter.
//!
//! The opcode indexes a static function pointer table in constant time.
//! Total cost also includes getting the current frame and its operand window,
//! polling, executing the handler and processing its control-flow result.
//! One physical dispatch can charge many logical instructions through a
//! register region. Measure these separately. See the execution cost guide
//! in `docs/architecture/vbc-execution-costs.md` and the `dispatch_samples`
//! and `heap_census` feature gates.
//!
//! # Architecture
//!
//! ```text
//! opcode byte → DISPATCH_TABLE[opcode] → handler function → DispatchResult
//! ```
//!
//! Interpreter dispatch optimization: pre-computed function pointer table indexed by opcode
//! byte (0x00-0xFF). Each handler reads operands from the bytecode stream, executes the
//! operation, and returns a DispatchResult. Scalar runs share the underlying operations with the table.
//! Sub-opcodes (for extended instructions like ArithExtended 0xBD,
//! TensorExtended 0xFE, etc.) use a secondary dispatch within the handler.

use crate::instruction::Reg;
use crate::module::{ConstId, Constant, FunctionId};
use crate::types::TypeId;
use crate::value::Value;

use super::error::{InterpreterError, InterpreterResult};
use super::state::{InterpreterState, TaskId};

// `pub(crate)` so sibling modules outside `dispatch_table::` (e.g.
// `interpreter::io_engine`) can reach into specific handlers like
// `handlers::net_runtime` for cross-module reactor dispatch.
// Pre-fix this was bare `mod handlers;` — a parallel-agent commit
// added a cross-module `super::dispatch_table::handlers::net_runtime`
// reference (io_engine.rs:679 — `async_accept` reactor dispatch)
// without elevating the visibility, breaking the build (E0603).
pub(crate) mod handlers;
mod osr_construction;
pub mod return_channel;
#[cfg(feature = "dispatch_samples")]
pub mod samples;

// ============================================================================
// Extracted Handler Imports
// ============================================================================

use handlers::bitwise::{
    handle_addg, handle_band, handle_band_narrow, handle_bnot, handle_bnot_narrow, handle_bor,
    handle_bor_narrow, handle_bxor, handle_bxor_narrow, handle_divg, handle_mulg, handle_shl,
    handle_shl_narrow, handle_shr, handle_shr_narrow, handle_subg, handle_ushr,
    handle_ushr_narrow,
};
use handlers::comparison::{
    handle_cmp_extended, handle_cmpg, handle_eqf, handle_eqf_narrow, handle_eqg, handle_eqi,
    handle_eqi_narrow, handle_eqref, handle_gef, handle_gef_narrow, handle_gei, handle_gei_narrow,
    handle_gtf, handle_gtf_narrow, handle_gti, handle_gti_narrow, handle_lef, handle_lef_narrow,
    handle_lei, handle_lei_narrow, handle_ltf, handle_ltf_narrow, handle_lti, handle_lti_narrow,
    handle_nef, handle_nef_narrow, handle_nei, handle_nei_narrow,
};
use handlers::control_flow::{
    handle_jump, handle_jump_eq, handle_jump_eq_narrow, handle_jump_ge, handle_jump_ge_narrow,
    handle_jump_gt, handle_jump_gt_narrow, handle_jump_if, handle_jump_if_narrow,
    handle_jump_if_not, handle_jump_if_not_narrow, handle_jump_le, handle_jump_le_narrow,
    handle_jump_lt, handle_jump_lt_narrow, handle_jump_narrow, handle_jump_ne,
    handle_jump_ne_narrow, handle_land, handle_land_narrow, handle_lnot, handle_lnot_narrow,
    handle_lor, handle_lor_narrow, handle_lxor, handle_lxor_narrow, handle_return,
    handle_return_unit,
};
use handlers::data_movement::{
    handle_cvt_bi, handle_cvt_bi_narrow, handle_cvt_ci, handle_cvt_ci_narrow, handle_cvt_fi,
    handle_cvt_fi_narrow, handle_cvt_ic, handle_cvt_ic_narrow, handle_cvt_if,
    handle_cvt_if_narrow, handle_cvt_tof, handle_cvt_toi, handle_load_false,
    handle_load_false_narrow, handle_load_nil, handle_load_nil_narrow, handle_load_smalli,
    handle_load_smalli_narrow, handle_load_true, handle_load_true_narrow, handle_load_unit,
    handle_load_unit_narrow, handle_loadf, handle_loadf_narrow, handle_loadi, handle_loadi_narrow,
    handle_loadk, handle_loadt, handle_mov, handle_mov_narrow, handle_nop, handle_nop_narrow,
};
use handlers::debug::{
    handle_assert, handle_debug_print, handle_ensures, handle_guard, handle_invariant,
    handle_panic, handle_requires, handle_spec, handle_unreachable,
};
use handlers::float_arith::{
    handle_absf, handle_absf_narrow, handle_addf, handle_addf_narrow, handle_divf,
    handle_divf_narrow, handle_modf, handle_modf_narrow, handle_mulf, handle_mulf_narrow,
    handle_negf, handle_negf_narrow, handle_powf, handle_subf, handle_subf_narrow,
};
use handlers::integer_arith::{
    handle_absi, handle_absi_narrow, handle_addi, handle_addi_narrow, handle_dec,
    handle_dec_narrow, handle_divi, handle_divi_narrow, handle_inc, handle_inc_narrow,
    handle_modi, handle_modi_narrow, handle_muli, handle_muli_narrow, handle_negi,
    handle_negi_narrow, handle_powi, handle_subi, handle_subi_narrow, handle_udivi, handle_umodi,
};

// Re-export format_value_for_print so it's accessible to handler modules via super::super::
pub(crate) use handlers::debug::format_value_for_print;

// Re-export value_hash and value_eq from memory_collections for method_dispatch
pub(crate) use handlers::memory_collections::{value_eq, value_hash};

use handlers::cbgr::{
    handle_cbgr_extended, handle_chk_ref, handle_deref, handle_deref_mut, handle_drop_ref,
    handle_ref_checked, handle_ref_create, handle_ref_mut, handle_ref_unsafe,
};
use handlers::exceptions::{handle_get_exception, handle_throw, handle_try_begin, handle_try_end};
use handlers::generators::{
    handle_generator_create, handle_generator_has_next, handle_generator_next,
    handle_generator_yield,
};
use handlers::iterators::{handle_iter_new, handle_iter_next, handle_new_range};
use handlers::memory_collections::{
    handle_array_len, handle_clone, handle_get_field, handle_get_index, handle_list_pop,
    handle_list_push, handle_map_contains, handle_map_get, handle_map_set, handle_new,
    handle_new_array, handle_new_channel, handle_new_deque, handle_new_generic, handle_new_list,
    handle_new_map, handle_new_set, handle_pop, handle_push, handle_set_contains, handle_set_field,
    handle_set_index, handle_set_insert, handle_set_remove,
};
use handlers::pattern_matching::{
    handle_align_of, handle_as_var, handle_get_tag, handle_get_variant_data,
    handle_get_variant_data_ref, handle_make_pi, handle_make_sigma, handle_make_variant,
    handle_is_type, handle_make_witness, handle_match_guard, handle_match_tag, handle_pack,
    handle_set_variant_data, handle_size_of, handle_specialize, handle_switch, handle_type_of,
    handle_unpack,
};
use handlers::string_ops::{handle_char_to_str, handle_concat, handle_to_string};

// Call operations
use handlers::calls::{
    handle_call, handle_call_closure, handle_call_generic,
    handle_call_indirect, handle_call_virtual, handle_new_closure, handle_tail_call_op,
};

// Method dispatch
use handlers::method_dispatch::handle_call_method;

// Async + Nursery operations
use handlers::async_nursery::{
    handle_async_next, handle_async_yield, handle_await, handle_future_get,
    handle_future_ready, handle_join,
    handle_nursery_await, handle_nursery_cancel, handle_nursery_config, handle_nursery_error,
    handle_nursery_init, handle_nursery_spawn, handle_select, handle_spawn,
};

// Context + Capability operations
use handlers::context::{
    handle_attenuate, handle_ctx_get, handle_ctx_pop, handle_ctx_pop_named, handle_ctx_provide, handle_ctx_push,
    handle_has_capability, handle_require_capability,
};

// Meta operations
use handlers::meta::{
    handle_meta_eval, handle_meta_quote, handle_meta_reflect, handle_meta_splice,
};

// System operations
use handlers::system::{
    handle_atomic_cas, handle_atomic_fence, handle_atomic_load, handle_atomic_store,
    handle_grad_accumulate, handle_grad_begin, handle_grad_checkpoint, handle_grad_end,
    handle_grad_stop, handle_io_poll, handle_io_submit, handle_mmap, handle_munmap, handle_syscall,
    handle_tls_get, handle_tls_set,
};

// Extended opcode handlers
use handlers::arith_extended::handle_arith_extended;
use handlers::char_extended::handle_char_extended;
use handlers::ffi_extended::handle_ffi_extended;
use handlers::mach_extended::handle_mach_extended;
use handlers::sync_extended::handle_sync_extended;
use handlers::sys_extended::handle_sys_extended;
use handlers::time_extended::handle_time_extended;
use handlers::log_extended::handle_log_extended;
use handlers::mem_extended::handle_mem_extended;
use handlers::math_extended::handle_math_extended;
use handlers::simd_extended::handle_simd_extended;
use handlers::text_extended::handle_text_extended;

// Tensor operations
use handlers::cubical::handle_cubical_extended;
use handlers::extended::handle_extended;
use handlers::gpu::{handle_gpu_alloc, handle_gpu_extended, handle_gpu_memcpy, handle_gpu_sync};
use handlers::ml_extended::handle_ml_extended;
use handlers::tensor_extended::handle_tensor_extended;

// ============================================================================
// Dispatch Result
// ============================================================================

/// Result of executing a single instruction handler.
///
/// This enum allows handlers to communicate control flow decisions back to
/// the dispatch loop without using exceptions or early returns.
#[derive(Debug)]
pub enum DispatchResult {
    /// Continue to next instruction (most common case).
    Continue,
    /// Return from current function with a value.
    /// The dispatch loop should handle the return and potentially continue.
    Return(Value),
    /// Final return - exit the dispatch loop with this value.
    FinalReturn(Value),
    /// Yield from generator (suspend execution).
    Yield(Value),
    /// Propagate an existing exception without reporting a new instruction fault.
    Rethrow,
}

pub(super) mod task_turn;
use task_turn::wait_for_task;

/// Handler function type for opcode dispatch (legacy 80B test/reference surface).
#[cfg_attr(not(test), allow(dead_code))]
pub type Handler = fn(&mut InterpreterState) -> InterpreterResult<DispatchResult>;

/// Narrow 1-byte handler function type for hot opcode dispatch (T6604).
///
/// Avoids returning the 80-byte `Result<DispatchResult, InterpreterError>`
/// across every indirect opcode call; rare `ControlFlow` / `Fault` payloads
/// travel via `state.dispatch_return`.
pub type NarrowHandler = fn(&mut InterpreterState) -> return_channel::DispatchStatus;

/// Populate both `DISPATCH_TABLE` (legacy 80B test/reference surface) and
/// `NARROW_DISPATCH_TABLE` (live 1B hot dispatch table) from ONE opcode roster
/// so the two tables can never drift out of sync.
///
/// Entries with `| narrow $direct` install a native 1-byte [`NarrowHandler`]
/// directly into `NARROW_DISPATCH_TABLE` with zero `Result` wrapper thunk.
macro_rules! narrow_entry {
    ($legacy:path, $direct:path) => {
        $direct
    };
    ($legacy:path) => {{
        fn thunk(state: &mut InterpreterState) -> return_channel::DispatchStatus {
            match $legacy(state) {
                Ok(DispatchResult::Continue) => return_channel::DispatchStatus::Continue,
                other => state.dispatch_return.record_non_continue(other),
            }
        }
        thunk
    }};
}

macro_rules! define_dispatch_tables {
    ( $( $code:literal => $handler:path $( | narrow $direct:path )? ),* $(,)? ) => {
        /// Static dispatch table mapping opcode bytes to legacy handler functions.
        #[cfg_attr(not(test), allow(dead_code))]
        pub static DISPATCH_TABLE: [Handler; 256] = {
            let mut table: [Handler; 256] = [handle_not_implemented; 256];
            $(
                table[$code] = $handler;
            )*
            table
        };

        /// Live 1-byte return-channel dispatch table used by `dispatch_loop_table`
        /// and `dispatch_loop_debug` (T6604).
        pub static NARROW_DISPATCH_TABLE: [NarrowHandler; 256] = {
            fn narrow_not_implemented(state: &mut InterpreterState) -> return_channel::DispatchStatus {
                let outcome = handle_not_implemented(state);
                state.dispatch_return.record_non_continue(outcome)
            }
            let mut table: [NarrowHandler; 256] = [narrow_not_implemented; 256];
            $(
                table[$code] = narrow_entry!($handler $(, $direct)?);
            )*
            table
        };
    };
}

define_dispatch_tables! {
    // Data Movement (0x00-0x0F)
    0x00 => handle_mov | narrow handle_mov_narrow,
    0x01 => handle_loadk,
    0x02 => handle_loadi | narrow handle_loadi_narrow,
    0x03 => handle_loadf | narrow handle_loadf_narrow,
    0x04 => handle_load_true | narrow handle_load_true_narrow,
    0x05 => handle_load_false | narrow handle_load_false_narrow,
    0x06 => handle_load_unit | narrow handle_load_unit_narrow,
    0x07 => handle_loadt,
    0x08 => handle_load_smalli | narrow handle_load_smalli_narrow,
    0x09 => handle_load_nil | narrow handle_load_nil_narrow,
    0x0A => handle_nop | narrow handle_nop_narrow,
    0x0B => handle_cvt_if | narrow handle_cvt_if_narrow,
    0x0C => handle_cvt_fi | narrow handle_cvt_fi_narrow,
    0x0D => handle_cvt_ic | narrow handle_cvt_ic_narrow,
    0x0E => handle_cvt_ci | narrow handle_cvt_ci_narrow,
    0x0F => handle_cvt_bi | narrow handle_cvt_bi_narrow,

    // Integer Arithmetic (0x10-0x1F)
    0x10 => handle_addi | narrow handle_addi_narrow,
    0x11 => handle_subi | narrow handle_subi_narrow,
    0x12 => handle_muli | narrow handle_muli_narrow,
    0x13 => handle_divi | narrow handle_divi_narrow,
    0x14 => handle_modi | narrow handle_modi_narrow,
    0x15 => handle_negi | narrow handle_negi_narrow,
    0x16 => handle_absi | narrow handle_absi_narrow,
    0x17 => handle_powi,
    0x18 => handle_inc | narrow handle_inc_narrow,
    0x19 => handle_dec | narrow handle_dec_narrow,
    0x1A => handle_cvt_toi,
    0x1B => handle_udivi,
    0x1C => handle_umodi,
    0x1F => handle_extended,

    // Float Arithmetic + Math/SIMD/Char Extended (0x20-0x2B)
    0x20 => handle_addf | narrow handle_addf_narrow,
    0x21 => handle_subf | narrow handle_subf_narrow,
    0x22 => handle_mulf | narrow handle_mulf_narrow,
    0x23 => handle_divf | narrow handle_divf_narrow,
    0x24 => handle_modf | narrow handle_modf_narrow,
    0x25 => handle_negf | narrow handle_negf_narrow,
    0x26 => handle_absf | narrow handle_absf_narrow,
    0x27 => handle_powf,
    0x28 => handle_cvt_tof,
    0x29 => handle_math_extended,
    0x2A => handle_simd_extended,
    0x2B => handle_char_extended,

    // Bitwise + Generic Arithmetic (0x30-0x3B)
    0x30 => handle_band | narrow handle_band_narrow,
    0x31 => handle_bor | narrow handle_bor_narrow,
    0x32 => handle_bxor | narrow handle_bxor_narrow,
    0x33 => handle_bnot | narrow handle_bnot_narrow,
    0x34 => handle_shl | narrow handle_shl_narrow,
    0x35 => handle_shr | narrow handle_shr_narrow,
    0x36 => handle_ushr | narrow handle_ushr_narrow,
    0x38 => handle_addg,
    0x39 => handle_subg,
    0x3A => handle_mulg,
    0x3B => handle_divg,

    // Comparison (0x40-0x4F)
    0x40 => handle_eqi | narrow handle_eqi_narrow,
    0x41 => handle_nei | narrow handle_nei_narrow,
    0x42 => handle_lti | narrow handle_lti_narrow,
    0x43 => handle_lei | narrow handle_lei_narrow,
    0x44 => handle_gti | narrow handle_gti_narrow,
    0x45 => handle_gei | narrow handle_gei_narrow,
    0x46 => handle_eqf | narrow handle_eqf_narrow,
    0x47 => handle_nef | narrow handle_nef_narrow,
    0x48 => handle_ltf | narrow handle_ltf_narrow,
    0x49 => handle_lef | narrow handle_lef_narrow,
    0x4A => handle_gtf | narrow handle_gtf_narrow,
    0x4B => handle_gef | narrow handle_gef_narrow,
    0x4C => handle_eqg,
    0x4D => handle_cmpg,
    0x4E => handle_eqref,
    0x4F => handle_cmp_extended,

    // Control Flow (0x50-0x5F)
    0x50 => handle_jump | narrow handle_jump_narrow,
    0x51 => handle_jump_if | narrow handle_jump_if_narrow,
    0x52 => handle_jump_if_not | narrow handle_jump_if_not_narrow,
    0x53 => handle_jump_eq | narrow handle_jump_eq_narrow,
    0x54 => handle_jump_ne | narrow handle_jump_ne_narrow,
    0x55 => handle_jump_lt | narrow handle_jump_lt_narrow,
    0x56 => handle_jump_le | narrow handle_jump_le_narrow,
    0x57 => handle_jump_gt | narrow handle_jump_gt_narrow,
    0x58 => handle_jump_ge | narrow handle_jump_ge_narrow,
    0x59 => handle_return,
    0x5A => handle_return_unit,
    0x5B => handle_call,
    0x5C => handle_tail_call_op,
    0x5D => handle_call_method,
    0x5E => handle_call_closure,
    0x5F => handle_call_indirect,

    // Memory + Collections (0x60-0x6F)
    0x60 => handle_new,
    0x61 => handle_new_generic,
    0x62 => handle_get_field,
    0x63 => handle_set_field,
    0x64 => handle_get_index,
    0x65 => handle_set_index,
    0x66 => handle_array_len,
    0x67 => handle_new_array,
    0x68 => handle_new_list,
    0x69 => handle_list_push,
    0x6A => handle_list_pop,
    0x6B => handle_new_map,
    0x6C => handle_map_get,
    0x6D => handle_map_set,
    0x6E => handle_map_contains,
    0x6F => handle_clone,

    // CBGR + TextExtended (0x70-0x7D)
    0x70 => handle_ref_create,
    0x71 => handle_ref_mut,
    0x72 => handle_deref,
    0x73 => handle_deref_mut,
    0x74 => handle_chk_ref,
    0x75 => handle_ref_checked::<false>,
    0x76 => handle_ref_unsafe::<false>,
    0x77 => handle_drop_ref,
    0x78 => handle_cbgr_extended,
    0x79 => handle_text_extended,
    0x7A => handle_ref_mut,
    0x7B => handle_ref_mut,
    0x7C => handle_ref_checked::<true>,
    0x7D => handle_ref_unsafe::<true>,

    // Generic + Variant (0x80-0x8F)
    0x80 => handle_call_generic,
    0x81 => handle_call_virtual,
    0x83 => handle_size_of,
    0x84 => handle_align_of,
    0x85 => handle_specialize,
    0x86 => handle_make_variant,
    0x87 => handle_set_variant_data,
    0x88 => handle_get_variant_data,
    0x89 => handle_get_tag,
    0x8A => handle_new_closure,
    0x8B => handle_get_variant_data_ref,
    0x8C => handle_type_of,
    0x8D => handle_make_pi,
    0x8E => handle_make_sigma,
    0x8F => handle_make_witness,

    // Pattern Matching + Logic (0x90-0x9A)
    0x90 => handle_match_tag,
    0x91 => handle_as_var,
    0x92 => handle_unpack,
    0x93 => handle_pack,
    0x94 => handle_switch,
    0x95 => handle_match_guard,
    0x96 => handle_land | narrow handle_land_narrow,
    0x97 => handle_lor | narrow handle_lor_narrow,
    0x98 => handle_lxor | narrow handle_lxor_narrow,
    0x99 => handle_lnot | narrow handle_lnot_narrow,
    0x9A => handle_is_type,

    // Async + Nursery (0xA0-0xAE)
    0xA0 => handle_spawn,
    0xA1 => handle_await,
    0xA2 => handle_generator_yield,
    0xA3 => handle_select,
    0xA4 => handle_join,
    0xA5 => handle_future_ready,
    0xA6 => handle_future_get,
    0xA7 => handle_async_next,
    0xA8 => handle_nursery_init,
    0xA9 => handle_nursery_spawn,
    0xAA => handle_nursery_await,
    0xAB => handle_nursery_cancel,
    0xAC => handle_nursery_config,
    0xAD => handle_nursery_error,
    0xAE => handle_async_yield,

    // Context + Meta + Extended (0xB0-0xBF)
    0xB0 => handle_ctx_get,
    0xB1 => handle_ctx_provide,
    0xB2 => handle_ctx_pop,
    0xB3 => handle_ctx_push,
    0xB4 => handle_ctx_pop_named,
    0xB5 => handle_attenuate,
    0xB6 => handle_has_capability,
    0xB7 => handle_require_capability,
    0xB8 => handle_meta_eval,
    0xB9 => handle_meta_quote,
    0xBA => handle_meta_splice,
    0xBB => handle_meta_reflect,
    0xBC => handle_ffi_extended,
    0xBD => handle_arith_extended,
    0xBE => handle_log_extended,
    0xBF => handle_mem_extended,

    // Iterator + Generator + String + Set (0xC0-0xCF)
    0xC0 => handle_iter_new,
    0xC1 => handle_iter_next,
    0xC2 => handle_generator_create,
    0xC3 => handle_generator_next,
    0xC4 => handle_generator_has_next,
    0xC5 => handle_to_string,
    0xC6 => handle_concat,
    0xC7 => handle_new_set,
    0xC8 => handle_set_insert,
    0xC9 => handle_set_contains,
    0xCA => handle_set_remove,
    0xCB => handle_char_to_str,
    0xCC => handle_new_range,
    0xCD => handle_new_deque,
    0xCE => handle_push,
    0xCF => handle_pop,

    // Exception + Debug + Verify (0xD0-0xDE)
    0xD0 => handle_throw,
    0xD1 => handle_try_begin,
    0xD2 => handle_try_end,
    0xD3 => handle_get_exception,
    0xD4 => handle_spec,
    0xD5 => handle_guard,
    0xD6 => handle_assert,
    0xD7 => handle_panic,
    0xD8 => handle_unreachable,
    0xD9 => handle_debug_print,
    0xDA => handle_requires,
    0xDB => handle_ensures,
    0xDC => handle_invariant,
    0xDD => handle_new_channel,
    0xDE => handle_cubical_extended,

    // System (V-LLSI) + Autodiff (0xE0-0xEF)
    0xE0 => handle_syscall,
    0xE1 => handle_mmap,
    0xE2 => handle_munmap,
    0xE3 => handle_atomic_load,
    0xE4 => handle_atomic_store,
    0xE5 => handle_atomic_cas,
    0xE6 => handle_atomic_fence,
    0xE7 => handle_io_submit,
    0xE8 => handle_io_poll,
    0xE9 => handle_tls_get,
    0xEA => handle_tls_set,
    0xEB => handle_grad_begin,
    0xEC => handle_grad_end,
    0xED => handle_grad_checkpoint,
    0xEE => handle_grad_accumulate,
    0xEF => handle_grad_stop,

    // Family gateways + GPU + Tensor + ML (0xF0-0xFD)
    0xF0 => handle_time_extended,
    0xF1 => handle_sys_extended,
    0xF2 => handle_mach_extended,
    0xF3 => handle_sync_extended,
    0xF8 => handle_gpu_extended,
    0xF9 => handle_gpu_sync,
    0xFA => handle_gpu_memcpy,
    0xFB => handle_gpu_alloc,
    0xFC => handle_tensor_extended,
    0xFD => handle_ml_extended,
}

// ============================================================================
// Shared Utility Functions
// ============================================================================
//

// These functions are used by multiple handler modules and remain here as
// the single source of truth. Handler modules access them via super::super::.

/// Process a function return: pop frame, record stats, handle awaited tasks.
///
/// This is the core return-handling logic used by Ret/RetV handlers and
/// by the dispatch loop for implicit returns at end of function.
///
/// # Task #18 — escaping-ref stabilisation
///
/// `pop_frame` (called below) bumps the slot-generation of every
/// register in the callee's frame.  If the returned `Value` is a CBGR
/// register-slot ref whose encoded `abs_index` points INTO the callee's
/// frame, the caller would hold a ref with the pre-bump generation and
/// trip `CBGR use-after-free detected` on the next deref.  Worse, the
/// next `push_frame` reinitialises the slot to `Value::unit()`, so even
/// a no-check variant would deref garbage.
///
/// The fix: before pop_frame, detect this escape pattern and materialise
/// the referenced value into a heap-allocated `Box<UnsafeCell<Value>>`
/// cell stored on `state.escape_cells`.  Replace the returned `Value`
/// with a `ThinRef` pointing at the cell's interior.  The caller's
/// subsequent `*t` deref reads the byte-identical value through the
/// ThinRef machinery (`handle_deref` already routes ThinRef payloads
/// before falling through to register-slot CBGR validation), and the
/// slot's now-stale generation is never consulted.
///
/// **String literals are not a special case** — `&"hello"` puts a
/// SmallStr NaN-box into the freshly-`alloc_fresh`'d slot, then `Ref`
/// encodes a CBGR register ref to that slot.  The stabilisation here
/// copies the SmallStr Value into the cell verbatim; deref through the
/// ThinRef yields the same Value the caller would have read from the
/// register.  No generation tracking ever fires on string literals
/// after this materialisation, matching the task-#18 directive that
/// "string literals should bypass generation tracking entirely".
pub(crate) fn do_return(
    state: &mut InterpreterState,
    mut value: Value,
) -> InterpreterResult<DispatchResult> {
    super::autodiff_record::check_recording_return(state)?;
    if let Some(super::state::PendingException::RuntimePanic(owner)) = &state.current_exception
        && owner.handler_depth >= state.call_stack.depth()
    {
        handlers::exceptions::discard_unread_panic(state)?;
    }
    // If returning from a generator function, mark it as Completed
    if let Some(gen_id) = state.current_generator.take() {
        state.generators.complete(gen_id, Some(value));
    }

    // Task #18 — stabilise CBGR register-slot refs that point INTO the
    // current frame BEFORE the frame is popped.  Done in-place so the
    // value flowing back to the caller is already detached from the
    // register file.
    if handlers::cbgr_helpers::is_cbgr_ref(&value) {
        let (abs_index, generation) = handlers::cbgr_helpers::decode_cbgr_ref(value);
        let frame_base = state.reg_base();
        if state.registers.belongs_to_current_frame(abs_index, frame_base) {
            // A tail transfer can reuse the same physical slot. Check the
            // issuing generation before promoting its contents to a cell.
            handlers::cbgr_helpers::validate_cbgr_generation(state, abs_index, generation)?;
            // The cell can keep a private array alive beyond the return.
            state.transient.local_lists.interrupt();
            // Read the referenced Value while the slot is still live.
            let inner = state.registers.get_absolute(abs_index);
            super::autodiff_record::note_reference_escape(state, abs_index, inner);
            // Allocate a process-lifetime cell.  Box gives a stable
            // address (Vec growth doesn't move the Box's contents) and
            // 8-byte alignment for the NaN-boxed Value payload.
            let cell: Box<std::cell::UnsafeCell<Value>> =
                Box::new(std::cell::UnsafeCell::new(inner));
            let ptr = cell.get() as *mut u8;
            state.escape_cells.push(cell);
            // Re-encode the return value as a ThinRef pointing at the
            // cell's interior.  generation=0/epoch_caps=0 — ChkRef
            // falls through unchecked for ThinRef shapes (see
            // `handle_chk_ref`); deref reads the Value at the pointer
            // (see `handle_deref`'s `ref_val.is_thin_ref()` arm).
            let thin = crate::value::ThinRef::new(
                ptr,
                0,
                state.heap.current_epoch(),
                crate::value::Capabilities::READ_ONLY,
            );
            value = Value::from_thin_ref(thin);
        }
    }

    // Pop current frame
    // T0317 leg 1: context entries provided AT this frame's depth end with
    // the frame. Flat-slot sets (ctx_set) and any opcode provide whose
    // CtxEnd an early return skipped would otherwise leak into the caller
    // — end_scope was previously test-only, so the slot path could never
    // shadow safely. Depth is read BEFORE the pop (entries were recorded
    // with the departing frame's depth).
    let departing_depth = state.call_stack.depth();
    if state.transient.local_lists.departing(departing_depth) {
        handlers::memory_collections::Locals::finish(state, value);
    }
    if departing_depth == 2 && state.transient.local_lists.has_value_handoff() {
        handlers::memory_collections::Locals::finish_value(state, value);
    }
    let frame = match state.call_stack.pop_frame() {
        Ok(f) => f,
        Err(_) => {
            // Stack underflow - this is the final return from main
            return Ok(DispatchResult::FinalReturn(value));
        }
    };
    handlers::exceptions::leave_frame(state, departing_depth);
    state.context_stack.end_scope(departing_depth);

    // Pop registers
    state.registers.pop_frame(frame.reg_base);

    // Record return in stats
    state.record_return();

    // Check if we're returning from an awaited task and mark it as Completed
    if let Some(task_id) = state.awaiting_task.take() {
        state.tasks.complete(task_id, value);
    }

    // A new host entry has no return slot or resume PC in a prior frame.
    // Keep any deliberate writes through guest references to that frame.
    if state.call_stack.is_empty() || frame.return_reg == HOST_RESULT {
        return Ok(DispatchResult::FinalReturn(value));
    }

    // Store return value in caller's register
    let caller_base = frame.caller_base;
    state.registers.set(caller_base, frame.return_reg, value);
    // Autodiff tape: only FLOAT returns carry a gradient, and `as_f64()`
    // debug_asserts on a non-float value. Record the return only when
    // gradient recording is active AND the value is a float. Previously
    // `value.as_f64().to_bits()` was computed EAGERLY on every return —
    // `restore_return` internally no-ops when `!grad_recording`, but the
    // argument was still evaluated, so any non-float return crashed debug
    // builds (`Expected float, got …`) and fed garbage bits to the tape
    // for non-float returns under recording in release.
    if state.grad_recording && value.is_float() {
        super::autodiff_record::restore_return(
            state,
            caller_base,
            frame.return_reg,
            value.as_f64().to_bits(),
        );
    }

    // Restore caller's PC
    state.set_pc(frame.return_pc);

    // Continue execution in caller
    Ok(DispatchResult::Continue)
}

/// Raw IEEE input has to round-trip through a register without changing its fraction.
fn exact_f64(bits: u64, operation: &'static str) -> InterpreterResult<Value> {
    Value::try_from_f64_bits(bits).ok_or_else(|| InterpreterError::UnsupportedRuntimeOperation {
        operation: operation.into(),
        reason: format!("binary64 quiet NaN 0x{bits:016x} exceeds the VM register's payload").into(),
    })
}

/// A boxed word indexes the executing thread's value table. Require the
/// exact payload before sharing its immutable handle across literal reads.
#[inline]
fn matches_integer_literal(value: Value, constant: &Constant) -> bool {
    matches!(constant, Constant::Int(n) if value.try_as_u64_bits() == Some(*n as u64))
}

#[cfg(test)]
#[path = "../../../tests/interpreter/integer_literals.rs"]
mod integer_literals;

#[cfg(test)]
#[path = "../../../tests/interpreter/region_check.rs"]
mod region_check;

/// Load a constant from the constant pool and produce a Value.
pub(crate) fn load_constant(
    state: &mut InterpreterState,
    const_id: ConstId,
) -> InterpreterResult<Value> {
    let index = const_id.0 as usize;
    if let Some(Some(value)) = state.literal_cache.get(index)
        && (!value.is_boxed_int()
            || state.module.get_constant(const_id).is_some_and(|c| matches_integer_literal(*value, c)))
    {
        return Ok(*value);
    }
    let constant = state.module.get_constant(const_id).ok_or_else(|| {
        InterpreterError::InvalidBytecode {
            pc: state.pc() as usize,
            message: format!("Invalid constant id: {:?}", const_id),
        }
    })?;
    let literal = match constant {
        Constant::Int(i) => {
            let word = Value::try_from_i64(*i)?;
            if word.is_inline_int() {
                return Ok(word);
            }
            word
        }
        Constant::Int128 { raw, signed } => return Ok(Value::try_from_i128_raw_signed(*raw, *signed)?),
        Constant::Float(f) => return exact_f64(f.to_bits(), "LoadConst"),
        Constant::String(id) => {
            let text = state.module.get_string(*id).ok_or_else(|| {
                InterpreterError::InvalidBytecode {
                    pc: state.pc() as usize,
                    message: format!("Invalid string id: {id:?}"),
                }
            })?;
            if let Some(small) = Value::from_small_string(text) {
                small
            } else {
                let obj = state.heap.alloc_text(text.as_bytes())?;
                // SAFETY: this exact allocation is retained by literal_cache.
                // A local binding can borrow it but cannot retire its storage.
                unsafe { (*obj.as_ptr()).flags.insert(super::heap::ObjectFlags::MODULE_LITERAL); }
                state.register_text_literal(const_id, &obj);
                state.record_allocation();
                Value::from_ptr(obj.as_ptr())
            }
        }
        Constant::Bytes(bytes) => {
            let obj = state.heap.alloc_byte_literal(bytes)?;
            state.record_allocation();
            Value::from_ptr(obj.as_ptr())
        }
        Constant::Type(type_ref) => return match type_ref {
            crate::types::TypeRef::Concrete(type_id) => Ok(Value::from_type(*type_id)),
            _ => Ok(Value::nil()),
        },
        Constant::Function(func_id) => return Ok(Value::from_function(*func_id)),
        Constant::Protocol(_) => return Ok(Value::nil()),
        Constant::Array(element_ids) => {
            let count = element_ids.len();
            let elem_ids: Vec<ConstId> = element_ids.clone();
            let mut elements = Vec::with_capacity(count);
            for elem_id in elem_ids.iter() {
                let elem_val = load_constant(state, *elem_id)?;
                elements.push(elem_val);
            }
            let header_size = 3 * std::mem::size_of::<i64>();
            let obj = state.heap.alloc(TypeId::LIST, header_size)?;
            state.record_allocation();
            // SAFETY: obj was allocated with header_size bytes of data space. We write
            // the list header (len, cap, backing_ptr) as three i64 values.
            let data_ptr = unsafe {
                (obj.as_ptr() as *mut u8).add(super::heap::OBJECT_HEADER_SIZE) as *mut i64
            };
            let backing_layout =
                std::alloc::Layout::from_size_align(count.max(1) * std::mem::size_of::<Value>(), 8)
                    .map_err(|_| InterpreterError::Panic {
                        message: "array constant layout overflow".into(),
                    })?;
            // SAFETY: Layout was validated above via from_size_align.
            let backing_ptr = unsafe { std::alloc::alloc_zeroed(backing_layout) };
            if backing_ptr.is_null() && count > 0 {
                return Err(InterpreterError::Panic {
                    message: "array constant allocation failed".into(),
                });
            }
            let value_ptr = backing_ptr as *mut Value;
            for (i, val) in elements.iter().enumerate() {
                // SAFETY: backing buffer has space for `count` Values, and i < count.
                unsafe { *value_ptr.add(i) = *val };
            }
            // SAFETY: data_ptr points to the list header with room for 3 i64 values.
            unsafe {
                *data_ptr = count as i64;
                *data_ptr.add(1) = count as i64;
                *data_ptr.add(2) = backing_ptr as i64;
            }
            return Ok(Value::from_ptr(obj.as_ptr()));
        }
    };
    if state.literal_cache.len() <= index {
        state.literal_cache.resize(index + 1, None);
    }
    state.literal_cache[index] = Some(literal);
    Ok(literal)
}

/// Outcome of a synchronous nested invocation when the caller needs to
/// distinguish an explicit thrown value from a runtime panic.
pub(super) enum SyncFrameOutcome {
    Returned(Value),
    Thrown(Value),
}

enum DispatchExit {
    Returned(Value),
    UnhandledThrow(Value),
}

/// Nested frames can suspend an ancestor's receipts or establish their
/// own destructor scope, never both. Interrupted entries retain only
/// the exception policy of the call.
#[derive(Clone, Copy, PartialEq, Eq)]
enum DispatchBoundary {
    Host,
    Ordinary,
    SuspendedHost,
    Synchronous,
    Destructor,
    ProtectedThrow,
}

impl DispatchBoundary {
    fn preserves_throw(self) -> bool {
        matches!(self, Self::Destructor | Self::ProtectedThrow)
    }

    fn without_receipts(self) -> Self {
        if self.preserves_throw() { Self::ProtectedThrow } else { Self::Ordinary }
    }
}

/// A synchronous invocation owns only the frames/scopes it creates. Caller
/// exception handlers stay outside this boundary: a nested Throw/Panic returns
/// to the embedding operation before caller bytecode can handle it.
fn run_sync_frame(
    state: &mut InterpreterState,
    function: FunctionId,
    register_count: u16,
    initialize: impl FnOnce(&mut InterpreterState, u32),
) -> InterpreterResult<Value> {
    match run_sync_frame_outcome(state, function, register_count, DispatchBoundary::Synchronous, initialize)? {
        SyncFrameOutcome::Returned(value) => Ok(value),
        SyncFrameOutcome::Thrown(value) => {
            Err(handlers::exceptions::unhandled_throw_error(state, value))
        }
    }
}

// A wire register has at most fifteen payload bits (decode_reg). This
// private destination survives tail transfer and introduces no VM-wide
// return mode that a nested callback or a suspended turn could inherit.
pub(super) const HOST_RESULT: Reg = Reg(u16::MAX);

#[cold]
pub(super) fn run_suspended_host(
    state: &mut InterpreterState,
    function: FunctionId,
    register_count: u16,
    initialize: impl FnOnce(&mut InterpreterState, u32),
) -> InterpreterResult<Value> {
    match run_sync_frame_outcome(state, function, register_count, DispatchBoundary::SuspendedHost, initialize)? {
        SyncFrameOutcome::Returned(value) => Ok(value),
        SyncFrameOutcome::Thrown(value) => Err(handlers::exceptions::unhandled_throw_error(state, value)),
    }
}

fn run_sync_frame_outcome(
    state: &mut InterpreterState,
    function: FunctionId,
    register_count: u16,
    boundary: DispatchBoundary,
    initialize: impl FnOnce(&mut InterpreterState, u32),
) -> InterpreterResult<SyncFrameOutcome> {
    let depth = state.call_stack.depth();
    let reg_top = state.registers.top();
    let caller_base = state.reg_base();
    let return_pc = state.pc();
    let host = boundary == DispatchBoundary::SuspendedHost;
    let target = if host { HOST_RESULT } else { Reg(0) };
    let saved_r0 = (!host).then(|| state.registers.get(caller_base, Reg(0)));
    let handlers = std::mem::take(&mut state.exception_handlers);
    let exception = state.current_exception.take();
    let pending_call = super::state::SuspendedCall::take(state);
    let result = (|| -> InterpreterResult<SyncFrameOutcome> {
        let base = state.call_stack.push_frame(function, register_count, return_pc, target)?;
        if !host {
            state.tasks.observe_task_entry(&state.module, function);
        }
        state.registers.try_push_frame(register_count)
            .map_err(|new_top| InterpreterError::StackOverflow {
                depth: new_top, max_depth: crate::interpreter::registers::MAX_SIZE,
            })?;
        initialize(state, base);
        state.set_pc(0);
        let boundary = if exception.is_some() || !pending_call.is_empty() {
            boundary.without_receipts()
        } else {
            boundary
        };
        match dispatch_loop_outcome(state, depth, boundary)? {
            DispatchExit::Returned(value) => Ok(SyncFrameOutcome::Returned(value)),
            DispatchExit::UnhandledThrow(value) => Ok(SyncFrameOutcome::Thrown(value)),
        }
    })();
    if !matches!(result, Ok(SyncFrameOutcome::Returned(_))) {
        while state.call_stack.depth() > depth {
            let departing_depth = state.call_stack.depth();
            // Depth was checked; popping also removes this frame's witnesses.
            let frame = state.call_stack.pop_frame().expect("live synchronous callee frame");
            state.context_stack.end_scope(departing_depth);
            state.registers.pop_frame(frame.reg_base);
        }
        if state.registers.top() > reg_top {
            state.registers.pop_frame(reg_top as u32);
        }
        state.context_stack.end_scope(depth + 1);
    }
    // This host call replaces the inner exception slot even on an early
    // dispatch exit. Retire any remaining private packet before restoring it.
    let cleanup = handlers::exceptions::discard_unread_panic(state);
    state.exception_handlers = handlers;
    state.current_exception = exception;
    pending_call.restore(state);
    if let Some(saved_r0) = saved_r0 && state.call_stack.depth() == depth {
        // do_return uses r0 as the return destination; this API returns Value
        // directly and must preserve the caller's actual r0 on either path.
        state.registers.set(caller_base, Reg(0), saved_r0);
    }
    cleanup?;
    result
}

/// Resolve a function reference or a live closure before reading its captures.
pub(crate) fn synchronous_callable(state: &InterpreterState, value: Value) -> InterpreterResult<(FunctionId, usize)> {
    if value.is_func_ref() { return Ok((value.as_func_id(), 0)); }
    if !value.is_ptr() || value.is_nil() || !state.heap.contains(value.as_ptr()) {
        return Err(InterpreterError::TypeMismatch {
            expected: "live closure", got: "non-closure value", operation: "call_closure_sync",
        });
    }
    // SAFETY: exact allocation membership precedes every header read.
    let header = unsafe { &*value.as_ptr::<super::heap::ObjectHeader>() };
    if header.type_id != crate::types::TypeId(0xC000) || header.size < 8 || !header.is_valid() {
        return Err(InterpreterError::TypeMismatch {
            expected: "live closure", got: "non-closure object", operation: "call_closure_sync",
        });
    }
    // SAFETY: the closure tag and allocation size establish the two-word header.
    let (function, count) = unsafe { super::heap::closure_header(value.as_ptr()) };
    Ok((FunctionId(function), count as usize))
}

/// The descriptor counts a hidden environment parameter. The VM materializes
/// its captures in the prefix instead, even when that prefix is empty.
fn check_closure_frame(
    function: &crate::module::FunctionDescriptor,
    captures: usize,
    supplied: usize,
) -> InterpreterResult<()> {
    function.validate_closure_environment(captures)
        .map_err(|message| InterpreterError::InvalidOperand { message: message.into_string() })?;
    if function.callable_parameter_count() != Some(supplied) {
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "CallClosure argument count mismatch for {:?}: {} declared parameters, environment slot {}, {supplied} supplied",
                function.id, function.params.len(), function.closure_capture_count.is_some()
            ),
        });
    }
    if captures.saturating_add(supplied) > usize::from(function.register_count) {
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "CallClosure frame for {:?} has {} registers for {captures} captures and {supplied} arguments",
                function.id, function.register_count
            ),
        });
    }
    Ok(())
}

/// Call a closure synchronously, returning its result.
/// Sets up a call frame for the closure and runs a nested dispatch loop.
pub(crate) fn call_closure_sync(
    state: &mut InterpreterState,
    closure_val: Value,
    args: &[Value],
) -> InterpreterResult<Value> {
    let (func_id, capture_count) = synchronous_callable(state, closure_val)?;
    let func = state
        .module
        .get_function(func_id)
        .ok_or(InterpreterError::FunctionNotFound(func_id))?;
    check_closure_frame(func, capture_count, args.len())?;
    let reg_count = func.register_count;
    let witnesses = state.closure_generic_witnesses(closure_val, func_id)?;
    if closure_val.is_func_ref() {
        return call_function_sync(state, func_id, args);
    }
    let base_ptr = closure_val.as_ptr::<u8>();
    run_sync_frame(state, func_id, reg_count, |state, base| {
        if !witnesses.is_empty() { state.call_stack.set_generic_witnesses(witnesses); }
        // The common callable validator checked the capture prefix bounds.
        unsafe {
            for i in 0..capture_count {
                let value = std::ptr::read(super::heap::closure_captures_ptr(base_ptr, i));
                state.registers.set(base, Reg(i as u16), value);
            }
        }
        for (i, value) in args.iter().enumerate() {
            state.registers.set(base, Reg((capture_count + i) as u16), *value);
        }
    })
}

/// Execute a function by FunctionId synchronously, returning its result.
///
/// Core primitive for nested execution: spawned async tasks
/// (`execute_pending_task`), method-dispatch trampolines (e.g. the
/// `Result.map(|x| f(x))` path), and the cubical-stack
/// `transp` evaluator all funnel through this helper. Uses
/// `try_push_frame` to surface register-file overflow as a typed
/// `StackOverflow` error instead of panicking — adversarial bytecode
/// with deep recursion gets a clean error path. The historical
/// duplicate at `handlers/method_dispatch.rs::call_function_sync`
/// used the panic-on-overflow `push_frame` and was deleted in tandem
/// with the consolidation of `call_closure_sync` / `alloc_list_from_values`
/// / array helpers (commit 4fcff3b7c).
pub(crate) fn call_function_sync(
    state: &mut InterpreterState,
    func_id: FunctionId,
    args: &[Value],
) -> InterpreterResult<Value> {
    call_function_sync_with_witnesses(state, func_id, args, None)
}

/// Nested execution with the caller's already-resolved declaration witnesses.
pub(crate) fn call_function_sync_with_witnesses(
    state: &mut InterpreterState,
    func_id: FunctionId,
    args: &[Value],
    witnesses: Option<super::WitnessTable>,
) -> InterpreterResult<Value> {
    enter_function_sync(state, func_id, args, witnesses, false)
}

/// Nested execution for synchronous typed destructors that preserves any
/// explicit thrown `Value` separately from runtime panics.
pub(super) fn call_function_sync_preserving_throw(
    state: &mut InterpreterState,
    func_id: FunctionId,
    args: &[Value],
    witnesses: &std::sync::Arc<[crate::types::TypeRef]>,
    normal_glue: bool,
) -> InterpreterResult<SyncFrameOutcome> {
    let func = state
        .module
        .get_function(func_id)
        .ok_or(InterpreterError::FunctionNotFound(func_id))?;

    let reg_count = func.register_count;
    let boundary = if normal_glue {
        DispatchBoundary::Destructor
    } else {
        DispatchBoundary::ProtectedThrow
    };
    run_sync_frame_outcome(state, func_id, reg_count, boundary, |state, base| {
        for (i, value) in args.iter().enumerate() {
            state.registers.set(base, Reg(i as u16), *value);
        }
        if !witnesses.is_empty() {
            state.call_stack.attach_witnesses(super::stack::WitnessTable::Shared(
                std::sync::Arc::clone(witnesses),
            ));
        }
    })
}

fn enter_function_sync(
    state: &mut InterpreterState, func_id: FunctionId, args: &[Value],
    witnesses: Option<super::WitnessTable>, spawn_parameters_checked: bool,
) -> InterpreterResult<Value> {
    let func = state
        .module
        .get_function(func_id)
        .ok_or(InterpreterError::FunctionNotFound(func_id))?;

    let reg_count = func.register_count;

    run_sync_frame(state, func_id, reg_count, |state, base| {
        if spawn_parameters_checked {
            // The argument handoff belonged to the spawning frame. A different task may await it.
            state.call_stack.current_mut().expect("new task frame").parameter_convention_checked = true;
        }
        for (i, value) in args.iter().enumerate() {
            state.registers.set(base, Reg(i as u16), *value);
        }
        if let Some(witnesses) = witnesses { state.call_stack.attach_witnesses(witnesses); }
    })
}

/// Drive the ready queue until the selected task has an outcome.
pub(crate) fn execute_pending_task(state: &mut InterpreterState, id: TaskId) -> InterpreterResult<()> {
    wait_for_task(state, id).map(|_| ())
}

/// Materialize resolved values in the managed, value-slot List representation.
pub(crate) fn alloc_list_from_values(
    state: &mut InterpreterState,
    values: impl AsRef<[Value]>,
) -> InterpreterResult<Value> {
    let values = values.as_ref();
    let capacity = values.len().max(1);
    let owner = state.heap.alloc(TypeId::LIST, 3 * std::mem::size_of::<Value>())?;
    state.record_allocation();
    let backing = match state.heap.alloc_array(TypeId::LIST, capacity) {
        Ok(backing) => backing,
        Err(error) => {
            // SAFETY: the unpublished owner belongs to this heap and has no initialized fields.
            unsafe { state.heap.free(owner) };
            return Err(error);
        }
    };
    state.record_allocation();
    // SAFETY: both objects are fresh and Value-aligned. The backing holds at
    // least values.len() slots, and the owner was allocated with three slots.
    unsafe {
        std::ptr::copy_nonoverlapping(values.as_ptr(), backing.data_ptr().cast::<Value>(), values.len());
        owner.data_ptr().cast::<[Value; 3]>().write([
            Value::from_i64(values.len() as i64),
            Value::from_i64(capacity as i64),
            Value::from_ptr(backing.as_ptr().cast::<u8>()),
        ]);
    }
    Ok(Value::from_ptr(owner.as_ptr().cast::<u8>()))
}

// ============================================================================
// Tensor Value Boundary (T0202 TENSOR-HANDLE-OBJECT-1)
// ============================================================================

// The inline-payload contract of `alloc_tensor_value` requires the heap's
// data region to satisfy the handle's alignment.
const _: () = assert!(
    std::mem::align_of::<super::tensor::TensorHandle>()
        <= verum_common::layout::MIN_HEAP_ALIGNMENT
);

/// THE tensor Value-boundary constructor (T0202).
///
/// Every interpreter handler that hands a `TensorHandle` to VBC code
/// goes through here: the handle is moved INLINE into a
/// `TypeId::TENSOR` heap object (`[ObjectHeader | TensorHandle]`), so
/// (a) display renders it honestly instead of reading raw Box bytes as
/// a fake header (the T0176 'Release'/'Relaxed' garbage names),
/// (b) `DropRef` on the owning binding reclaims the payload via
/// `tensor::take_and_drop_payload` — tensor data no longer leaks, and
/// (c) CBGR sees a real generation-tracked object.
///
/// Raw `Box::into_raw` at this boundary is FORBIDDEN — that was the
/// pre-T0202 leak class (126 unreclaimed boxes in tensor_extended.rs
/// alone, each stranding its `TensorData` for the process lifetime).
pub(crate) fn alloc_tensor_value(
    state: &mut InterpreterState,
    mut handle: super::tensor::TensorHandle,
) -> InterpreterResult<Value> {
    // Issue per kernel result, including a new view on shared storage.
    // CopyTyped retains the original incarnation via TensorHandle::try_retain.
    handle.generation = state.try_next_cbgr_generation().ok_or_else(|| InterpreterError::Panic {
        message: "CBGR generation space exhausted".into(),
    })?;
    let obj = state.heap.alloc_tensor(handle)?;
    state.record_allocation();
    Ok(Value::from_ptr(obj.as_ptr() as *mut u8))
}

/// THE tensor Value-boundary reader (T0202) — twin of
/// `alloc_tensor_value`.
///
/// Returns the payload pointer of a `TypeId::TENSOR` carrier, or null
/// for anything else (nil, non-pointer, foreign heap object,
/// misaligned bits).  The null return feeds the pre-existing per-site
/// `is_null()` guards unchanged, so a non-tensor Value in a tensor
/// position degrades to the same nil-result path as before.
pub(crate) fn tensor_handle_ptr(value: Value) -> *mut super::tensor::TensorHandle {
    if !value.is_regular_ptr() {
        return std::ptr::null_mut();
    }
    let base = value.as_ptr::<u8>();
    // SAFETY: alignment-gated header probe (`try_type_id` rejects null
    // and misaligned pointers); the TENSOR type id proves the inline
    // payload layout per the `alloc_tensor_value` contract.
    if unsafe { super::heap::ObjectHeader::try_type_id(base) } != Some(TypeId::TENSOR)
        // SAFETY: the preceding probe verified a full readable object header.
        || !unsafe { &*base.cast::<super::heap::ObjectHeader>() }.has_tensor_payload()
    {
        return std::ptr::null_mut();
    }
    // SAFETY: TENSOR header established — the data region holds one
    // initialized `TensorHandle`.
    unsafe { base.add(super::heap::OBJECT_HEADER_SIZE) as *mut super::tensor::TensorHandle }
}

// ============================================================================
// Deep Value Equality (used by method_dispatch and comparison handlers)
// ============================================================================

/// Get the length of an array, `LIST<T>`, or `BYTE_LIST` (`List<Byte>`).
///
/// The list-like family (`is_list_like`) shares the
/// `[len, cap, backing_ptr]` 3-Value-header shape; the byte-backed
/// variant differs only in element stride at the backing array.
/// Other variant-shaped or tuple-shaped pointer values fall through
/// to the raw `header.size / sizeof::<Value>()` count.
pub(crate) fn get_array_length(
    ptr: *const u8,
    header: &super::heap::ObjectHeader,
) -> InterpreterResult<usize> {
    if header.type_id.is_list_like() {
        // SAFETY: list-like objects have a 3-Value header [len, cap,
        // backing_ptr] after OBJECT_HEADER_SIZE. The first Value is
        // the length, regardless of whether the backing is stride-8
        // (LIST) or stride-1 (BYTE_LIST).
        let data_ptr = unsafe { ptr.add(super::heap::OBJECT_HEADER_SIZE) as *const Value };
        Ok(unsafe { (*data_ptr).as_i64() } as usize)
    } else {
        Ok(header.size as usize / std::mem::size_of::<Value>())
    }
}

/// Get element at index from an array, `LIST<T>`, or `BYTE_LIST`.
///
/// SECURITY: `index * size_of::<Value>()` can overflow `usize` on
/// huge indices, producing a wrapped offset that would point into
/// arbitrary memory. Use `checked_mul` and return an overflow error
/// if the multiplication wraps. This was previously a silent
/// unsafe-multiply hazard duplicated across handlers; this canonical
/// implementation absorbs the safer variant. `BYTE_LIST` reads use
/// stride 1 (no `checked_mul` needed) so the overflow guard runs
/// only on the stride-8 paths.
pub(crate) fn get_array_element(
    state: &super::state::InterpreterState,
    ptr: *const u8,
    header: &super::heap::ObjectHeader,
    index: usize,
) -> InterpreterResult<Value> {
    if header.type_id == TypeId::BYTE_LIST {
        // Packed-byte backing: read 1 byte at index, zero-extend
        // into a NaN-boxed Value. Stride is 1, so no overflow
        // multiplication.
        let data_ptr = unsafe { ptr.add(super::heap::OBJECT_HEADER_SIZE) as *const Value };
        let backing = state
            .heap
            .backing_view(handlers::ffi_extended::value_as_addr(unsafe { *data_ptr.add(2) }) as *mut u8)
            .data;
        let elem_ptr = unsafe { backing.add(index) };
        return Ok(Value::from_i64(unsafe { *elem_ptr } as i64));
    }

    let elem_offset = index.checked_mul(std::mem::size_of::<Value>()).ok_or(
        InterpreterError::IntegerOverflow {
            operation: "array_index_offset",
        },
    )?;

    if header.type_id == TypeId::LIST {
        // SAFETY: List layout is [header | len | cap | backing_ptr]. The backing pointer
        // is resolved through heap membership before selecting its data address.
        // `elem_offset` was checked_mul-bounded above, so the pointer arithmetic stays
        // within `usize` and the resulting address is within the live allocation.
        let data_ptr = unsafe { ptr.add(super::heap::OBJECT_HEADER_SIZE) as *const Value };
        let backing = state
            .heap
            .backing_view(handlers::ffi_extended::value_as_addr(unsafe { *data_ptr.add(2) }) as *mut u8)
            .data;
        let elem_ptr = unsafe { backing.add(elem_offset) as *const Value };
        Ok(unsafe { *elem_ptr })
    } else {
        // SAFETY: Non-LIST arrays store Values directly after the header. Same
        // checked-offset reasoning as the LIST branch above.
        let elem_ptr =
            unsafe { ptr.add(super::heap::OBJECT_HEADER_SIZE + elem_offset) as *const Value };
        Ok(unsafe { *elem_ptr })
    }
}

// String / array-type-id helper functions previously duplicated here
// have been removed in favor of their canonical homes in
// `super::handlers::string_helpers` (`extract_string`,
// `is_heap_string`, `is_string_id`, `resolve_string_value`,
// `is_array_type_id`).  The mod.rs duplicates were dead code — every
// caller already routed through the `string_helpers` module.

/// **DELETED**: a parallel `deep_value_eq` (with locally-defined,
/// INCOMPATIBLE `is_cbgr_ref` / `decode_cbgr_ref` helpers) once
/// lived here. It was strictly inferior to the canonical
/// implementation at
/// `super::handlers::string_helpers::deep_value_eq` —
///
///   * no recursion-depth bound (cyclic `Heap<T>` structures
///     stack-overflowed where the canonical impl returns at
///     depth 64),
///   * no single-side reference unwrap (`&text == raw_text`
///     returned false),
///   * MOST IMPORTANTLY, the local `decode_cbgr_ref` did
///     `(encoded & 0xFFFF, (encoded >> 16) & 0xFFFF)` which
///     does NOT invert the canonical encoder's
///     `-1 - (idx | mut_bit) - (gen << 32)` formula in
///     `cbgr_helpers::encode_cbgr_ref_mut` — `.eq()` METHOD
///     dispatch (which routed through this duplicate) silently
///     produced garbage results on CBGR-ref values while the
///     `==` operator (which routed through the canonical
///     `string_helpers` impl) was correct.
///
/// Re-exported below as `pub(crate)` for the historical
/// `super::deep_value_eq` import path used by `method_dispatch`.
pub(crate) use self::handlers::string_helpers::deep_value_eq;

/// Default handler for unimplemented opcodes.
fn handle_not_implemented(_state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    Err(InterpreterError::NotImplemented {
        feature: "unknown opcode",
        opcode: None,
    })
}

// ============================================================================
// Optimized Dispatch Loop
// ============================================================================

/// Optimized dispatch loop using function table.
///
/// This is ~30-50% faster than match-based dispatch for hot loops
/// due to better branch prediction and reduced code size.
pub fn dispatch_loop_table(state: &mut InterpreterState) -> InterpreterResult<Value> {
    dispatch_loop_table_with_entry_depth(state, 0)
}

/// Dispatch and resumed tasks enter the same bytecode handler with an owned panic ticket.
fn catch_runtime_panic(
    state: &mut InterpreterState, entry_depth: usize, error: &InterpreterError,
) -> InterpreterResult<bool> {
    if state.exception_handlers.peek().is_none_or(|handler| handler.stack_depth <= entry_depth) {
        return Ok(false);
    }
    let Some(message) = handlers::panic_runtime::panic_class_message(error) else { return Ok(false); };
    handlers::exceptions::discard_unread_panic(state)?;
    let ticket = handlers::panic_runtime::panic_packet(state, message)?;
    let handler = state.exception_handlers.pop().expect("checked handler");
    state.current_exception = Some(super::state::PendingException::RuntimePanic(super::state::PendingPanic {
        ticket, handler_depth: handler.stack_depth, cause: error.clone(),
    }));
    handlers::exceptions::unwind_to_handler(state, handler)?;
    Ok(true)
}

/// Dispatch loop for nested/callback execution.
///
/// This variant tracks the entry stack depth and returns when the stack depth
/// falls back to the entry level after a return. This is essential for re-entrant
/// execution (e.g., FFI callbacks, closure calls) where we want to return control
/// to the caller after the nested function completes.
pub fn dispatch_loop_table_with_entry_depth(
    state: &mut InterpreterState,
    entry_depth: usize,
) -> InterpreterResult<Value> {
    dispatch_entry(state, entry_depth, false)
}

pub(super) fn dispatch_entry(
    state: &mut InterpreterState,
    entry_depth: usize,
    host: bool,
) -> InterpreterResult<Value> {
    let boundary = if host { DispatchBoundary::Host } else { DispatchBoundary::Ordinary };
    match dispatch_loop_outcome(state, entry_depth, boundary)? {
        DispatchExit::Returned(value) => Ok(value),
        DispatchExit::UnhandledThrow(value) => {
            Err(handlers::exceptions::unhandled_throw_error(state, value))
        }
    }
}

fn dispatch_loop_outcome(
    state: &mut InterpreterState,
    entry_depth: usize,
    boundary: DispatchBoundary,
) -> InterpreterResult<DispatchExit> {
    #[cfg(feature = "dispatch_samples")]
    let mut sampling = samples::Dispatch::enter(state);
    state.bind_image();
    let saved = state.dispatch_deadline;
    if saved.is_none() && state.config.timeout_ms > 0 {
        state.dispatch_deadline = std::time::Instant::now().checked_add(std::time::Duration::from_millis(state.config.timeout_ms));
    }
    let may_suspend = state.task_may_suspend;
    let origin_before_call = handlers::memory_collections::Locals::suspended_origin(state, entry_depth);
    let (enabled, ancestor_pc) =
        super::transient::Deferred::enter_dispatch(state, entry_depth, boundary == DispatchBoundary::Synchronous);
    if enabled && boundary == DispatchBoundary::Destructor && !may_suspend {
        super::transient::Deferred::begin_glue(state, entry_depth);
    }
    if entry_depth > 0 { state.task_may_suspend = false; }
    if entry_depth == 0 && !enabled {
        handlers::memory_collections::Locals::begin_dispatch(state);
    }
    #[cfg(feature = "heap_census")]
    let origin = state.heap.census_origin.take();
    let parent = state.transient.host.enter(entry_depth, boundary == DispatchBoundary::Host);
    let result = dispatch_until_return_inner(
        state,
        entry_depth,
        boundary.preserves_throw(),
        #[cfg(feature = "dispatch_samples")]
        &mut sampling,
    );
    #[cfg(feature = "heap_census")]
    { state.heap.census_origin = origin; }
    super::transient::Deferred::leave_dispatch(
        state, entry_depth, enabled, ancestor_pc, matches!(result, Ok(DispatchExit::Returned(_))),
    );
    if let Some(frame) = origin_before_call
        && matches!(result, Ok(DispatchExit::Returned(_)))
    {
        handlers::memory_collections::Locals::resume_origin(state, entry_depth, frame);
    }
    if entry_depth > 0 {
        state.transient.local_lists.finish_entry_boundary();
    }
    state.task_may_suspend = may_suspend;
    super::transient::Host::leave(state, parent, matches!(result, Ok(DispatchExit::Returned(_))));
    state.dispatch_deadline = saved;
    // A fault can leave a handler's frame without executing a Return.
    // Release its unread packet before the host or synchronous caller restores
    // its own exception. A suspended frame still owns its pending message.
    if !matches!(result, Ok(DispatchExit::Returned(_)))
        && let Some(super::state::PendingException::RuntimePanic(owner)) = &state.current_exception
        && owner.handler_depth > entry_depth
    {
        handlers::exceptions::discard_unread_panic(state)?;
    }
    result
}

pub(crate) mod conventions;
use conventions::validate_frame_parameter_convention;

#[cold]
#[inline(never)]
fn run_dispatch_trace_hooks(
    state: &InterpreterState,
    trace_mask: u8,
    pc: usize,
    opcode_byte: u8,
    func_bytecode: &[u8],
) {
    if (trace_mask & crate::interpreter::env_flags::DISPATCH_TRACE_DEREF) != 0 {
        let fname = state
            .call_stack
            .current_function_name(&state.module)
            .unwrap_or_default();
        handlers::cbgr::shared_watch_check(&format!("{fname}@pc={pc} op={opcode_byte:#04x}"));
    }

    if (trace_mask & crate::interpreter::env_flags::DISPATCH_TRACE_PC) != 0
        && let Some(pcfilter) =
            crate::interpreter::env_flags::get(crate::interpreter::env_flags::Flag::TracePc)
    {
        let fname = state
            .call_stack
            .current_function_name(&state.module)
            .unwrap_or_default();
        if fname.contains(pcfilter) {
            let cls = |r: u16| -> String {
                let v = state.get_reg(Reg(r));
                if v.is_nil() {
                    "nil".to_string()
                } else if v.is_int() {
                    format!("int({})", v.as_i64())
                } else if v.is_ptr() {
                    let p = v.as_ptr::<u8>();
                    if v.is_regular_ptr() && state.heap.contains(p.cast()) {
                        // SAFETY: exact live membership precedes diagnostic
                        // reads too; tracing must never inspect retired data.
                        let h = unsafe { &*p.cast::<super::heap::ObjectHeader>() };
                        if h.flags.contains(super::heap::ObjectFlags::VARIANT) && h.size >= 8 {
                            let vtag = unsafe { super::heap::variant_tag(p) };
                            format!("ptr(@{:#x} tid={} vtag={})", p as usize, h.type_id.0, vtag)
                        } else {
                            format!("ptr(@{:#x} tid={})", p as usize, h.type_id.0)
                        }
                    } else {
                        format!("ptr(@{:#x} unowned)", p as usize)
                    }
                } else if v.is_bool() {
                    format!("bool({})", v.as_bool())
                } else {
                    "other".to_string()
                }
            };
            let decoded = if crate::interpreter::env_flags::is_set(
                crate::interpreter::env_flags::Flag::TracePcDecode,
            ) {
                let mut off = pc;
                crate::bytecode::decode_instruction(func_bytecode, &mut off)
                    .map(|ins| format!(" | {:?}", ins))
                    .unwrap_or_default()
            } else {
                String::new()
            };
            eprintln!(
                "[pc] {} pc={} op=0x{:02x} | r1={} r2={} r3={}{}",
                fname,
                pc,
                opcode_byte,
                cls(1),
                cls(2),
                cls(3),
                decoded
            );
        }
    }
}

#[cold]
#[inline(never)]
pub(crate) fn handle_runtime_bridge_error(
    state: &mut InterpreterState,
    entry_depth: usize,
    pc: usize,
    opcode_byte: u8,
    error: InterpreterError,
) -> InterpreterResult<bool> {
    handle_dispatch_error(state, entry_depth, None, pc, opcode_byte, error)
}

#[cold]
#[inline(never)]
fn handle_dispatch_error(
    state: &mut InterpreterState,
    entry_depth: usize,
    diagnostic_site: Option<super::diagnostics::DispatchSite>,
    pc: usize,
    opcode_byte: u8,
    error: InterpreterError,
) -> InterpreterResult<bool> {
    state.transient.cancel();
    let pending = std::mem::take(&mut state.transient.local_lists.deferred);
    state.transient.local_lists.interrupt();
    state.observe_cbgr_dispatch(diagnostic_site, &error);
    // T1536: panic-class errors follow the bytecode handler stack too.
    // A synchronous nested dispatch must propagate to its Rust caller
    // before entering a handler owned by that caller's bytecode frame.
    if catch_runtime_panic(state, entry_depth, &error)? {
        pending.resume_caught(state);
        return Ok(true);
    }
    Err(match error {
        InterpreterError::NotImplemented {
            feature: _,
            opcode: None,
        } => InterpreterError::InvalidOpcode {
            opcode: opcode_byte,
            pc,
        },
        // Enrich bare `NullPointer` with the PC and opcode so the
        // developer gets enough context to map the error back to
        // a specific instruction. Without this every null deref
        // surfaces as a single line "Null pointer dereference"
        // with no way to locate the failing site.
        InterpreterError::NullPointer => {
            let site = state
                .call_stack
                .current_function_name(&state.module)
                .unwrap_or_else(|| "<unknown>".to_string());
            InterpreterError::NullPointerAt {
                op: format!("opcode 0x{:02x}", opcode_byte),
                site,
                pc: pc as u32,
            }
        }
        other => other,
    })
}

// A single lookup selects the candidate executors. Eligibility is not
// permission to enter one: each route still checks live VM state.
const START_SCALAR: u8 = 1;
const START_OSR: u8 = 2;
const START_READERS: u8 = 4;
static REGION_START: [u8; 256] = {
    use crate::instruction::Opcode;
    let mut eligible = [0; 256];
    eligible[Opcode::Len as usize] = START_SCALAR;
    eligible[Opcode::Mov as usize] = START_SCALAR;
    eligible[Opcode::Jmp as usize] = START_SCALAR;
    eligible[Opcode::GetF as usize] = START_SCALAR;
    eligible[Opcode::LoadI as usize] = START_SCALAR;
    eligible[Opcode::MulI as usize] = START_SCALAR;
    eligible[Opcode::AddI as usize] = START_SCALAR;
    eligible[Opcode::SubI as usize] = START_SCALAR;
    eligible[Opcode::Extended as usize] = START_SCALAR;
    eligible[Opcode::AddF as usize] = START_SCALAR;
    eligible[Opcode::SubF as usize] = START_SCALAR;
    eligible[Opcode::MulF as usize] = START_SCALAR;
    eligible[Opcode::DivF as usize] = START_SCALAR;
    eligible[Opcode::NegF as usize] = START_SCALAR;
    eligible[Opcode::AbsF as usize] = START_SCALAR;
    eligible[Opcode::Ref as usize] = START_READERS;
    eligible[Opcode::Len as usize] |= START_OSR;
    let mut i = Opcode::EqI as usize;
    while i <= Opcode::GeF as usize {
        eligible[i] |= START_OSR;
        i += 1;
    }
    i = Opcode::JmpEq as usize;
    while i <= Opcode::JmpGe as usize {
        eligible[i] |= START_OSR;
        i += 1;
    }
    eligible
};

/// The mask also bounds speculative runs between cancellation and deadline polls.
const POLL_MASK: u64 = 0xff;

enum BudgetStop {
    Fuel,
    Cancel,
    Deadline,
}

impl BudgetStop {
    // Keep the large error and optional profiling out of the hot return channel.
    #[cold]
    fn error<const SAMPLED: bool>(self, state: &InterpreterState, max: u64) -> InterpreterError {
        let (limit, _reason) = match self {
            // Zero means cancellation or timeout in the error channel. Unlimited
            // dispatch still cannot count an instruction after u64::MAX.
            Self::Fuel => (if max == 0 { u64::MAX } else { max }, "fuel"),
            Self::Cancel => (0, "cancel"),
            Self::Deadline => (0, "deadline"),
        };
        #[cfg(feature = "dispatch_samples")]
        if SAMPLED {
            samples::fault(state, _reason);
        }
        InterpreterError::InstructionLimitExceeded {
            count: state.global_instruction_count,
            limit,
        }
    }
}

/// Charge one attempted instruction. A finite limit still reports limit + 1
/// when representable. Never publish zero or poll on an unrepresentable step.
#[inline(always)]
fn charge_step(
    state: &mut InterpreterState,
    max: u64,
    deadline: Option<std::time::Instant>,
) -> Option<BudgetStop> {
    let Some(next) = state.global_instruction_count.checked_add(1) else {
        return Some(BudgetStop::Fuel);
    };
    state.global_instruction_count = next;
    if next & POLL_MASK == 0 {
        if let Some(ref flag) = state.config.cancel_flag
            && flag.load(std::sync::atomic::Ordering::Relaxed)
        {
            return Some(BudgetStop::Cancel);
        }
        if let Some(deadline) = deadline
            && std::time::Instant::now() >= deadline
        {
            return Some(BudgetStop::Deadline);
        }
    }
    (max != 0 && next > max).then_some(BudgetStop::Fuel)
}

/// The first instruction is already charged. Reserve only steps strictly
/// before the next observable poll. The caller may have just polled.
pub(crate) fn live_jit_poll_window(state: &InterpreterState) -> Option<u64> {
    (state.config.cancel_flag.is_some()
        || state.dispatch_deadline.is_some()
        || state.config.timeout_ms != 0)
        .then(|| POLL_MASK + 1 - (state.global_instruction_count & POLL_MASK))
}

/// The last check before a bounded, callback-free region publishes its
/// first write. All newly charged instructions are in (count, end].
/// A cancellation source is always live.
/// A monotone deadline can be sampled after evaluation. If already expired
/// or not armed, replay from entry for the precise wire stop.
#[inline]
pub(super) fn may_publish(state: &InterpreterState, count: u64, end: u64) -> bool {
    poll_allows(&state.config, state.dispatch_deadline, count, end)
}

// Scalar programs can hold an exclusive borrow of their cached plan
// until commit. Consult just the disjoint polling fields in that case.
#[inline]
fn poll_allows(
    config: &crate::interpreter::InterpreterConfig,
    deadline: verum_common::Maybe<std::time::Instant>,
    count: u64,
    end: u64,
) -> bool {
    if count & !POLL_MASK == end & !POLL_MASK {
        return true;
    }
    config.cancel_flag.is_none()
        && (config.timeout_ms == 0 || deadline.is_some())
        && deadline.is_none_or(|limit| std::time::Instant::now() < limit)
}

#[cold]
#[inline(never)]
fn take_jit_runtime_error(state: &mut InterpreterState, pc: u32) -> InterpreterError {
    if let Some(cache) = state.baseline_jit.as_deref_mut() {
        cache.take_pending_runtime_error(pc)
    } else {
        InterpreterError::InvalidBytecode {
            pc: pc as usize,
            message: "missing runtime bridge error".into(),
        }
    }
}

fn propagate_unhandled(state: &mut InterpreterState) -> InterpreterResult<DispatchExit> {
    let error = handlers::exceptions::take_unhandled_error(state)?;
    state.transient.host.rethrown();
    Err(error)
}

fn dispatch_until_return_inner(
    state: &mut InterpreterState,
    entry_depth: usize,
    preserve_throw: bool,
    #[cfg(feature = "dispatch_samples")] sampling: &mut samples::Dispatch,
) -> InterpreterResult<DispatchExit> {
    // Capture wall-clock start when `timeout_ms` is configured.
    // Sampled every 256 instructions to bound the cost of
    // `Instant::now()` (~50ns) — matches the existing
    // cancel-flag cadence. Closes the inert-defense pattern:
    // prior to wiring, `InterpreterConfig.timeout_ms` was
    // declared, defaulted, and never read; adversarial bytecode
    // could spin past the documented budget without the
    // dispatch loop ever sampling time.
    let timeout_deadline = state.dispatch_deadline;
    // Combined bitmask of per-instruction trace flags, sampled once per entry
    // (env_flags is process-lifetime OnceLock-cached).
    let trace_mask = crate::interpreter::env_flags::dispatch_trace_mask();
    let max_instructions = state.config.max_instructions;
    let scalar_runs = trace_mask == 0
        && !crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TrapSelfref);
    let baseline_jit = scalar_runs
        && state.active_baseline_jit().is_some()
        && !state.config.count_instructions
        && !state.grad_recording
        && state.scalar_recording.is_none()
        && state.hessian_input.is_none();

    let region_mask = if baseline_jit {
        START_SCALAR | START_OSR | START_READERS
    } else if scalar_runs {
        START_SCALAR
    } else {
        0
    };

    // Outer loop pins the active `Arc<VbcModule>` so the inner hot loop borrows
    // `&module.bytecode` directly without per-instruction `Arc` derefs or
    // `FunctionDescriptor` lookups. Any cross-module swap (`Arc::as_ptr` change)
    // breaks to the outer loop and refreshes immediately.
    loop {
        let pinned_module = std::sync::Arc::clone(&state.module);
        let module_ptr = std::sync::Arc::as_ptr(&pinned_module);
        let pinned_links = state.linked_bodies.clone();
        let pinned_links_epoch = state.linked_bodies_epoch;
        let module_bytecode: &[u8] = &pinned_module.bytecode;
        let mut cached_func_id: Option<FunctionId> = None;
        let mut cached_bc: &[u8] = &[];
        // A negative structural result survives child calls, but never
        // a change of image or archive links. Keep it local to dispatch.
        let mut no_reader_groups = None;
        let mut active_regions = region_mask;

        'step: loop {
            if let Some(stop) = charge_step(state, max_instructions, timeout_deadline) {
                return Err(stop.error::<true>(state, max_instructions));
            }

            // Refresh outer pinned module or archive links if a handler swapped them.
            if std::sync::Arc::as_ptr(&state.module) != module_ptr
                || state.linked_bodies_epoch != pinned_links_epoch
            {
                // Undo the speculative increment for this iteration before re-entering.
                state.global_instruction_count -= 1;
                break;
            }

            // Single call-stack top lookup for parameter validation, function
            // identity, and PC fetch.
            let (func_id, pc, checked) = match state.call_stack.current() {
                Some(frame) => (frame.function, frame.pc as usize, frame.parameter_convention_checked),
                None => return Ok(DispatchExit::Returned(Value::unit())),
            };
            #[cfg(feature = "dispatch_samples")]
            let mut sample = sampling.begin(state);
            #[cfg(feature = "heap_census")]
            state.heap.census_dispatch(&state.call_stack);
            let (pc, opcode_byte, dispatched) = 'dispatch: {
                // Every selected frame, including dynamic methods and synchronous
                // runtime callbacks, is checked before its first instruction executes.
                // Checking the actual frame avoids guessing an owner from a call name.
                if !checked {
                    #[cfg(feature = "dispatch_samples")]
                    sample.route("entry");
                    validate_frame_parameter_convention(state)?;
                    // Only a freshly validated frame can enter a prepared region.
                    // A guard failure leaves its first opcode charged and pending.
                    if pc == 0 && scalar_runs {
                        if baseline_jit
                            && !state.task_may_suspend
                            && state.call_stack.current_generic_witnesses().is_none()
                        {
                            match crate::jit::try_execute_live_frame(
                                state,
                                func_id,
                                max_instructions,
                                timeout_deadline,
                            )? {
                                crate::jit::LiveJitStep::Skipped
                                | crate::jit::LiveJitStep::EntryGuard => {}
                                crate::jit::LiveJitStep::Deopted
                                | crate::jit::LiveJitStep::OsrNormal => continue 'step,
                                crate::jit::LiveJitStep::RuntimeError { pc, opcode } => {
                                    let error = take_jit_runtime_error(state, pc);
                                    break 'dispatch (pc as usize, opcode, Err(error));
                                }
                                crate::jit::LiveJitStep::ReturnedValue(val) => {
                                    let result = do_return(state, val);
                                    break 'dispatch (
                                        0,
                                        crate::instruction::Opcode::Ret as u8,
                                        result,
                                    );
                                }
                            }
                        }
                        #[cfg(feature = "dispatch_samples")]
                        sample.route("iteration");
                        if let Some((site, opcode, result)) = handlers::iteration::run_selected(state, func_id)? {
                            break 'dispatch (site, opcode as u8, result);
                        }
                        if let Some((site, result)) = handlers::scalar_leaf::terminal_return(state, func_id) {
                            #[cfg(feature = "dispatch_samples")]
                            sample.route("leaf_return");
                            break 'dispatch (site, crate::instruction::Opcode::Ret as u8, result);
                        }
                        if handlers::scalar_leaf::run(state, func_id) {
                            #[cfg(feature = "dispatch_samples")]
                            sample.complete(state, "leaf", "continue");
                            continue 'step;
                        }
                    }
                }

                // Refresh cached function bytecode slice only when the active function changes.
                if cached_func_id != Some(func_id) {
                    let Some(func) = pinned_module.get_function(func_id) else {
                        #[cfg(feature = "dispatch_samples")]
                        sample.complete(state, "invalid_body", "early_exit");
                        return Ok(DispatchExit::Returned(Value::unit()));
                    };
                    let slice: &[u8] = if func.bytecode_length == 0
                        && let Some(resolved) = pinned_links.as_ref().and_then(|l| l.get(func_id))
                    {
                        if func.register_count != resolved.register_count
                            || func.params.len() != usize::from(resolved.param_count)
                        {
                            return Err(InterpreterError::InvalidBytecode {
                                pc: 0,
                                message: format!(
                                    "linked archive body for FunctionId({}) disagrees with descriptor frame signature",
                                    func_id.0
                                ),
                            });
                        }
                        state.bc_cache.set_from_linked(
                            &pinned_module,
                            &resolved.bytecode,
                            pinned_links_epoch,
                            func_id,
                        );
                        resolved.bytecode.as_ref()
                    } else {
                        let start = func.bytecode_offset as usize;
                        let Some(end) = start.checked_add(func.bytecode_length as usize) else {
                            #[cfg(feature = "dispatch_samples")]
                            sample.complete(state, "invalid_body", "early_exit");
                            return Ok(DispatchExit::Returned(Value::unit()));
                        };
                        let Some(slice) = module_bytecode.get(start..end) else {
                            #[cfg(feature = "dispatch_samples")]
                            sample.complete(state, "invalid_body", "early_exit");
                            return Ok(DispatchExit::Returned(Value::unit()));
                        };
                        state.bc_cache.set_from_pinned(
                            &pinned_module,
                            pinned_links_epoch,
                            func_id,
                            slice,
                        );
                        slice
                    };
                    active_regions = if no_reader_groups == Some(func_id) {
                        region_mask & !START_READERS
                    } else {
                        region_mask
                    };
                    cached_func_id = Some(func_id);
                    cached_bc = slice;
                }

                // End of function check - handle implicit return unit
                if pc >= cached_bc.len() {
                    #[cfg(feature = "dispatch_samples")]
                    sample.route("implicit_return");
                    let result = do_return(state, Value::unit())?;
                    #[cfg(feature = "dispatch_samples")]
                    sample.complete(state, "implicit_return", samples::exit(&result));
                    match result {
                        DispatchResult::FinalReturn(value) => return Ok(DispatchExit::Returned(value)),
                        DispatchResult::Continue => {
                            if entry_depth > 0 && state.call_stack.depth() <= entry_depth {
                                return Ok(DispatchExit::Returned(Value::unit()));
                            }
                            continue 'step;
                        }
                        DispatchResult::Return(value) => {
                            if entry_depth > 0 && state.call_stack.depth() <= entry_depth {
                                return Ok(DispatchExit::Returned(value));
                            }
                            continue 'step;
                        }
                        DispatchResult::Yield(value) => return Ok(DispatchExit::Returned(value)),
                        DispatchResult::Rethrow => {
                            if preserve_throw {
                                return match handlers::exceptions::take_unhandled_throw_or_error(state)? {
                                    Ok(value) => Ok(DispatchExit::UnhandledThrow(value)),
                                    Err(error) => Err(error),
                                };
                            }
                            return propagate_unhandled(state);
                        }
                    }
                }

                // Do not batch past an observable return to an outer dispatcher
                // or a pending yield. A fallible node reports its own wire site.
                let opcode_byte = cached_bc[pc];
                let candidates = REGION_START[opcode_byte as usize];
                let regions = candidates & active_regions;
                #[cfg(feature = "portable_loops")]
                if candidates & START_OSR != 0
                    && opcode_byte != crate::instruction::Opcode::Len as u8
                    && scalar_runs
                    && state.transient.portable.may_enter(func_id, pc as u32)
                    && (entry_depth == 0 || state.call_stack.depth() > entry_depth)
                    && handlers::portable::run(state, func_id, cached_bc, pc as u32)
                {
                    #[cfg(feature = "dispatch_samples")]
                    sample.complete(state, "portable_loop", "continue");
                    continue 'step;
                }
                if regions & START_READERS != 0
                    && (entry_depth == 0 || state.call_stack.depth() > entry_depth)
                {
                    if crate::jit::borrowed_run::execute(state, func_id, pc as u32)? {
                        #[cfg(feature = "dispatch_samples")]
                        sample.complete(state, "native_readers", "continue");
                        continue 'step;
                    }
                    if state.baseline_jit().is_some_and(|cache| {
                        cache.excludes_reader_groups(&pinned_module, func_id)
                    }) {
                        active_regions &= !START_READERS;
                        no_reader_groups = Some(func_id);
                    }
                }
                if regions & START_OSR != 0
                    && !state.task_may_suspend
                    && (entry_depth == 0 || state.call_stack.depth() > entry_depth)
                    && state.baseline_jit_may_osr(func_id, pc as u32)
                {
                    match crate::jit::try_execute_live_osr_loop(
                        state,
                        max_instructions,
                        timeout_deadline,
                    )? {
                        crate::jit::LiveJitStep::OsrNormal => {
                            if !cfg!(any(
                                feature = "dispatch_samples",
                                feature = "heap_census",
                                feature = "portable_loops",
                            )) && let Some(outcome) = osr_construction::advance(
                                state, cached_bc, func_id, max_instructions, timeout_deadline,
                            )? {
                                break 'dispatch outcome;
                            }
                            continue 'step;
                        }
                        crate::jit::LiveJitStep::Deopted => continue 'step,
                        crate::jit::LiveJitStep::RuntimeError { pc, opcode } => {
                            let error = take_jit_runtime_error(state, pc);
                            break 'dispatch (pc as usize, opcode, Err(error));
                        }
                        crate::jit::LiveJitStep::Skipped
                        | crate::jit::LiveJitStep::EntryGuard
                        | crate::jit::LiveJitStep::ReturnedValue(_) => {}
                    }
                }
                if regions & START_SCALAR != 0
                    && (entry_depth == 0 || state.call_stack.depth() > entry_depth)
                    && !(state.task_may_suspend && state.turn_yielded)
                {
                    #[cfg(feature = "dispatch_samples")]
                    sample.route("scalar_attempt");
                    if opcode_byte == crate::instruction::Opcode::Len as u8 {
                        if let Some((site, op, result)) = handlers::scalar_run::run_indexed(state, cached_bc, pc) {
                            #[cfg(feature = "dispatch_samples")]
                            sample.route("indexed_header");
                            break 'dispatch (site, op as u8, result);
                        }
                    } else if handlers::scalar_run::run(state, cached_bc, pc) {
                        #[cfg(feature = "dispatch_samples")]
                        sample.complete(state, "scalar", "continue");
                        continue 'step;
                    }
                }
                #[cfg(feature = "dispatch_samples")]
                sample.table();
                state.call_stack.set_pc((pc + 1) as u32);
                state.record_instruction();

                if trace_mask != 0 {
                    run_dispatch_trace_hooks(state, trace_mask, pc, opcode_byte, cached_bc);
                }

                // Dispatch via 1-byte narrow return-channel table (T6604):
                // avoids 80-byte `sret` copies on every hot `Continue` opcode.
                let handler = NARROW_DISPATCH_TABLE[opcode_byte as usize];
                let diagnostic_site = if state.cbgr_diagnostics.is_none() {
                    None
                } else {
                    state.cbgr_dispatch_site(pc as u32, opcode_byte)
                };
                let status = handler(state);
                if status == return_channel::DispatchStatus::Continue {
                    #[cfg(feature = "dispatch_samples")]
                    {
                        sample.site(pc, opcode_byte);
                        sample.finish(state, "continue");
                    }
                    if !(state.task_may_suspend && state.turn_yielded)
                        && (entry_depth == 0 || state.call_stack.depth() > entry_depth)
                    {
                        continue 'step;
                    }
                    if state.task_may_suspend && state.turn_yielded {
                        return Ok(DispatchExit::Returned(Value::unit()));
                    }
                    let ret_val = state.get_reg(Reg(0));
                    return Ok(DispatchExit::Returned(ret_val));
                }
                let dispatched = state.dispatch_return.take(status);
                if let Err(error) = dispatched {
                    #[cfg(feature = "dispatch_samples")]
                    {
                        sample.site(pc, opcode_byte);
                        samples::fault(state, "handler");
                    }
                    if handle_dispatch_error(
                        state,
                        entry_depth,
                        diagnostic_site,
                        pc,
                        opcode_byte,
                        error,
                    )? {
                        #[cfg(feature = "dispatch_samples")]
                        sample.complete(state, "table", "caught");
                        continue 'step;
                    }
                    unreachable!()
                }
                (pc, opcode_byte, dispatched)
            };
            #[cfg(feature = "dispatch_samples")]
            sample.site(pc, opcode_byte);
            let result = match dispatched {
                Ok(res) => res,
                Err(error) => {
                    #[cfg(feature = "dispatch_samples")]
                    samples::fault(state, "handler");
                    if handle_dispatch_error(state, entry_depth, None, pc, opcode_byte, error)? {
                        #[cfg(feature = "dispatch_samples")]
                        sample.finish(state, "caught");
                        continue;
                    }
                    unreachable!()
                }
            };
            #[cfg(feature = "dispatch_samples")]
            sample.finish(state, samples::exit(&result));
            match result {
                DispatchResult::Continue => {
                    if state.task_may_suspend && state.turn_yielded {
                        return Ok(DispatchExit::Returned(Value::unit()));
                    }
                    if entry_depth > 0 && state.call_stack.depth() <= entry_depth {
                        let ret_val = state.get_reg(Reg(0));
                        return Ok(DispatchExit::Returned(ret_val));
                    }
                    continue;
                }
                DispatchResult::Return(value) => {
                    if entry_depth > 0 && state.call_stack.depth() <= entry_depth {
                        return Ok(DispatchExit::Returned(value));
                    }
                    continue;
                }
                DispatchResult::FinalReturn(value) => {
                    return Ok(DispatchExit::Returned(value));
                }
                DispatchResult::Rethrow => {
                    if preserve_throw {
                        return match handlers::exceptions::take_unhandled_throw_or_error(state)? {
                            Ok(value) => Ok(DispatchExit::UnhandledThrow(value)),
                            Err(error) => Err(error),
                        };
                    }
                    return propagate_unhandled(state);
                }
                DispatchResult::Yield(value) => {
                    return Ok(DispatchExit::Returned(value));
                }
            }
        }
    }
}

/// Control decision returned by a debug hook before each VBC instruction executes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DebugControl {
    /// Execute the instruction at `(function, pc)` and continue running.
    Continue,
    /// Suspend execution *before* executing the instruction at `(function, pc)`.
    Stop,
}

/// Outcome of a debug-controlled VBC execution slice.
#[derive(Debug, Clone)]
pub enum DebugRunOutcome {
    /// Execution suspended by the debug hook before executing `(function, pc)`.
    Stopped {
        /// Function in the active call frame when the hook requested suspension.
        function: FunctionId,
        /// Byte offset of the next instruction from the start of this function's bytecode.
        pc: u32,
    },
    /// Execution ran to completion and produced a final value.
    Terminated(Value),
}

/// Cold debug-hooked dispatch loop for interactive stepping and breakpoints.
///
/// Kept completely separate from [`dispatch_loop_table`] so normal Tier-0
/// execution incurs zero extra branches or hook checks on the hot path.
#[cold]
pub fn dispatch_loop_debug<F>(
    state: &mut InterpreterState,
    mut on_instruction: F,
) -> InterpreterResult<DebugRunOutcome>
where
    F: FnMut(&InterpreterState, FunctionId, u32) -> DebugControl,
{
    state.bind_image();
    let saved = state.dispatch_deadline;
    if saved.is_none() && state.config.timeout_ms > 0 {
        state.dispatch_deadline = std::time::Instant::now()
            .checked_add(std::time::Duration::from_millis(state.config.timeout_ms));
    }
    #[cfg(feature = "heap_census")]
    let origin = state.heap.census_origin.take();
    let result = dispatch_until_debug_stop(state, &mut on_instruction);
    #[cfg(feature = "heap_census")]
    { state.heap.census_origin = origin; }
    state.dispatch_deadline = saved;
    if result.is_err()
        && let Some(super::state::PendingException::RuntimePanic(_)) = &state.current_exception
    {
        handlers::exceptions::discard_unread_panic(state)?;
    }
    result
}

fn dispatch_until_debug_stop<F>(
    state: &mut InterpreterState,
    on_instruction: &mut F,
) -> InterpreterResult<DebugRunOutcome>
where
    F: FnMut(&InterpreterState, FunctionId, u32) -> DebugControl,
{
    let timeout_deadline = state.dispatch_deadline;
    let trace_mask = crate::interpreter::env_flags::dispatch_trace_mask();
    let max_instructions = state.config.max_instructions;

    loop {
        let pinned_module = std::sync::Arc::clone(&state.module);
        let module_ptr = std::sync::Arc::as_ptr(&pinned_module);
        let pinned_links = state.linked_bodies.clone();
        let pinned_links_epoch = state.linked_bodies_epoch;
        let module_bytecode: &[u8] = &pinned_module.bytecode;
        let mut cached_func_id: Option<FunctionId> = None;
        let mut cached_bc: &[u8] = &[];

        loop {
            if std::sync::Arc::as_ptr(&state.module) != module_ptr
                || state.linked_bodies_epoch != pinned_links_epoch
            {
                break;
            }

            let (func_id, pc, checked) = match state.call_stack.current() {
                Some(frame) => (
                    frame.function,
                    frame.pc as usize,
                    frame.parameter_convention_checked,
                ),
                None => return Ok(DebugRunOutcome::Terminated(Value::unit())),
            };
            #[cfg(feature = "heap_census")]
            state.heap.census_dispatch(&state.call_stack);
            if !checked {
                validate_frame_parameter_convention(state)?;
            }

            if cached_func_id != Some(func_id) {
                let Some(func) = pinned_module.get_function(func_id) else {
                    return Ok(DebugRunOutcome::Terminated(Value::unit()));
                };
                let slice: &[u8] = if func.bytecode_length == 0
                    && let Some(resolved) = pinned_links.as_ref().and_then(|l| l.get(func_id))
                {
                    if func.register_count != resolved.register_count
                        || func.params.len() != usize::from(resolved.param_count)
                    {
                        return Err(InterpreterError::InvalidBytecode {
                            pc: 0,
                            message: format!(
                                "linked archive body for FunctionId({}) disagrees with descriptor frame signature",
                                func_id.0
                            ),
                        });
                    }
                    state.bc_cache.set_from_linked(
                        &pinned_module,
                        &resolved.bytecode,
                        pinned_links_epoch,
                        func_id,
                    );
                    resolved.bytecode.as_ref()
                } else {
                    let start = func.bytecode_offset as usize;
                    let Some(end) = start.checked_add(func.bytecode_length as usize) else {
                        return Ok(DebugRunOutcome::Terminated(Value::unit()));
                    };
                    let Some(slice) = module_bytecode.get(start..end) else {
                        return Ok(DebugRunOutcome::Terminated(Value::unit()));
                    };
                    state.bc_cache.set_from_pinned(
                        &pinned_module,
                        pinned_links_epoch,
                        func_id,
                        slice,
                    );
                    slice
                };
                cached_func_id = Some(func_id);
                cached_bc = slice;
            }

            if pc >= cached_bc.len() {
                match do_return(state, Value::unit())? {
                    DispatchResult::FinalReturn(value) => {
                        return Ok(DebugRunOutcome::Terminated(value));
                    }
                    DispatchResult::Continue | DispatchResult::Return(_) => continue,
                    DispatchResult::Yield(value) => return Ok(DebugRunOutcome::Terminated(value)),
                    DispatchResult::Rethrow => {
                        return Err(handlers::exceptions::take_unhandled_error(state)?);
                    }
                }
            }

            // Debug stop check BEFORE executing the instruction at `(func_id, pc)`.
            if on_instruction(state, func_id, pc as u32) == DebugControl::Stop {
                return Ok(DebugRunOutcome::Stopped {
                    function: func_id,
                    pc: pc as u32,
                });
            }

            if let Some(stop) = charge_step(state, max_instructions, timeout_deadline) {
                return Err(stop.error::<false>(state, max_instructions));
            }

            let opcode_byte = cached_bc[pc];
            state.call_stack.set_pc((pc + 1) as u32);
            state.record_instruction();

            if trace_mask != 0 {
                run_dispatch_trace_hooks(state, trace_mask, pc, opcode_byte, cached_bc);
            }

            let handler = NARROW_DISPATCH_TABLE[opcode_byte as usize];
            let diagnostic_site = if state.cbgr_diagnostics.is_none() {
                None
            } else {
                state.cbgr_dispatch_site(pc as u32, opcode_byte)
            };
            let status = handler(state);
            if status == return_channel::DispatchStatus::Continue {
                if state.task_may_suspend && state.turn_yielded {
                    return Ok(DebugRunOutcome::Terminated(Value::unit()));
                }
                continue;
            }
            let result = match state.dispatch_return.take(status) {
                Ok(res) => res,
                Err(error) => {
                    if handle_dispatch_error(state, 0, diagnostic_site, pc, opcode_byte, error)? {
                        continue;
                    }
                    unreachable!()
                }
            };
            match result {
                DispatchResult::Continue => {
                    if state.task_may_suspend && state.turn_yielded {
                        return Ok(DebugRunOutcome::Terminated(Value::unit()));
                    }
                    continue;
                }
                DispatchResult::Return(_) => continue,
                DispatchResult::FinalReturn(value) => {
                    return Ok(DebugRunOutcome::Terminated(value));
                }
                DispatchResult::Rethrow => {
                    return Err(handlers::exceptions::take_unhandled_error(state)?);
                }
                DispatchResult::Yield(value) => {
                    return Ok(DebugRunOutcome::Terminated(value));
                }
            }
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bytecode;
    use crate::instruction::{ArithSubOpcode, Instruction};
    use crate::module::{FunctionDescriptor, VbcModule};
    use crate::types::StringId;
    use std::sync::Arc;

    #[test]
    fn test_dispatch_table_size() {
        assert_eq!(DISPATCH_TABLE.len(), 256);
    }

    #[test]
    fn test_handler_coverage() {
        let not_impl_ptr = handle_not_implemented as *const () as usize;
        assert!(DISPATCH_TABLE[0x00] as *const () as usize != not_impl_ptr); // Mov
        assert!(DISPATCH_TABLE[0x10] as *const () as usize != not_impl_ptr); // AddI
        assert!(DISPATCH_TABLE[0x50] as *const () as usize != not_impl_ptr); // Jump
    }

    #[test]
    fn test_arith_extended_handler_registered() {
        let not_impl_ptr = handle_not_implemented as *const () as usize;
        assert!(DISPATCH_TABLE[0xBD] as *const () as usize != not_impl_ptr);
    }

    fn create_test_module(bytecode: Vec<u8>, register_count: u16) -> Arc<VbcModule> {
        let mut module = VbcModule::new("arith_test".to_string());

        let mut func = FunctionDescriptor::new(StringId::EMPTY);
        func.id = FunctionId(0);
        func.bytecode_offset = 0;
        func.bytecode_length = bytecode.len() as u32;
        func.register_count = register_count;

        module.functions.push(func);
        module.bytecode = bytecode;

        Arc::new(module)
    }

    fn encode_instructions(instructions: &[Instruction]) -> Vec<u8> {
        let mut bc = Vec::new();
        for instr in instructions {
            bytecode::encode_instruction(instr, &mut bc);
        }
        bc
    }

    #[test]
    fn tensor_concat_wire_resolves_signed_axes_and_refuses_malformed_lists() {
        use crate::instruction::TensorSubOpcode;
        use crate::interpreter::tensor::{DType, tensor_from_slice};
        let bytes = encode_instructions(&[
            Instruction::TensorExtended {
                sub_op: TensorSubOpcode::Concat.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);
        let module = create_test_module(bytes, 3);
        for (axis, malformed, valid) in [(-1, false, true), (-3, false, false), (1, true, false)] {
            let mut state = InterpreterState::new(module.clone());
            state
                .call_stack
                .push_frame(FunctionId(0), 3, 0, Reg(0))
                .unwrap();
            state.registers.push_frame(3);
            let input = tensor_from_slice(&[1., 2.], &[2, 1], DType::F64).unwrap();
            let input = alloc_tensor_value(&mut state, input).unwrap();
            let second = if malformed { Value::from_i64(7) } else { input };
            let list = alloc_list_from_values(&mut state, vec![input, second]).unwrap();
            state.set_reg(Reg(0), list);
            state.set_reg(Reg(1), Value::from_i64(axis));
            let result = dispatch_loop_table(&mut state);
            if valid {
                let ptr = tensor_handle_ptr(result.unwrap());
                // The returned value must be a live tensor owned by this interpreter.
                let joined = unsafe { ptr.as_ref() }.unwrap();
                assert_eq!(&joined.shape[..2], &[2, 2]);
                assert_eq!(
                    (joined.get_element_f64(1), joined.get_element_f64(2)),
                    (Some(1.), Some(2.))
                );
            } else {
                assert!(
                    matches!(result, Err(InterpreterError::InvalidOperand { .. })),
                    "{result:?}"
                );
            }
        }
    }

    #[test]
    fn test_poly_add_integers() {
        let bytecode = encode_instructions(&[
            Instruction::LoadSmallI {
                dst: Reg(0),
                value: 10,
            },
            Instruction::LoadSmallI {
                dst: Reg(1),
                value: 20,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::PolyAdd.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert_eq!(result.as_i64(), 30);
    }

    #[test]
    fn test_poly_add_floats() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: 1.5,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: 2.5,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::PolyAdd.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert!((result.as_f64() - 4.0).abs() < 0.0001);
    }

    #[test]
    fn test_poly_sub_integers() {
        let bytecode = encode_instructions(&[
            Instruction::LoadSmallI {
                dst: Reg(0),
                value: 100,
            },
            Instruction::LoadSmallI {
                dst: Reg(1),
                value: 30,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::PolySub.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert_eq!(result.as_i64(), 70);
    }

    #[test]
    fn test_poly_mul_integers() {
        let bytecode = encode_instructions(&[
            Instruction::LoadSmallI {
                dst: Reg(0),
                value: 7,
            },
            Instruction::LoadSmallI {
                dst: Reg(1),
                value: 8,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::PolyMul.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert_eq!(result.as_i64(), 56);
    }

    #[test]
    fn test_poly_div_integers() {
        let bytecode = encode_instructions(&[
            Instruction::LoadSmallI {
                dst: Reg(0),
                value: 100,
            },
            Instruction::LoadSmallI {
                dst: Reg(1),
                value: 5,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::PolyDiv.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert_eq!(result.as_i64(), 20);
    }

    #[test]
    fn test_poly_div_by_zero() {
        let bytecode = encode_instructions(&[
            Instruction::LoadSmallI {
                dst: Reg(0),
                value: 100,
            },
            Instruction::LoadSmallI {
                dst: Reg(1),
                value: 0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::PolyDiv.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state);
        assert!(matches!(result, Err(InterpreterError::DivisionByZero)));
    }

    #[test]
    fn test_poly_neg_integer() {
        let bytecode = encode_instructions(&[
            Instruction::LoadSmallI {
                dst: Reg(0),
                value: 42,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::PolyNeg.to_byte(),
                operands: vec![1, 0],
            },
            Instruction::Ret { value: Reg(1) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert_eq!(result.as_i64(), -42);
    }

    #[test]
    fn test_poly_rem_integers() {
        let bytecode = encode_instructions(&[
            Instruction::LoadSmallI {
                dst: Reg(0),
                value: 17,
            },
            Instruction::LoadSmallI {
                dst: Reg(1),
                value: 5,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::PolyRem.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert_eq!(result.as_i64(), 2);
    }

    // ========================================================================
    // Binary Float Operations Tests
    // ========================================================================

    #[test]
    fn test_atan2() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: 1.0,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: 1.0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Atan2.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        let expected = std::f64::consts::FRAC_PI_4;
        assert!((result.as_f64() - expected).abs() < 1e-10);
    }

    #[test]
    fn test_atan2_negative() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: -1.0,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: -1.0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Atan2.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        let expected = -3.0 * std::f64::consts::FRAC_PI_4;
        assert!((result.as_f64() - expected).abs() < 1e-10);
    }

    #[test]
    fn test_hypot() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: 3.0,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: 4.0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Hypot.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert!((result.as_f64() - 5.0).abs() < 1e-10);
    }

    #[test]
    fn test_copysign_positive_to_negative() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: 5.0,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: -1.0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Copysign.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert!((result.as_f64() - (-5.0)).abs() < 1e-10);
    }

    #[test]
    fn test_copysign_negative_to_positive() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: -5.0,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: 1.0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Copysign.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert!((result.as_f64() - 5.0).abs() < 1e-10);
    }

    #[test]
    fn test_pow() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: 2.0,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: 3.0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Pow.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert!((result.as_f64() - 8.0).abs() < 1e-10);
    }

    #[test]
    fn test_pow_fractional() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: 4.0,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: 0.5,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Pow.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert!((result.as_f64() - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_log_base() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: 8.0,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: 2.0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::LogBase.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert!((result.as_f64() - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_fmod() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: 5.5,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: 2.0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Fmod.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert!((result.as_f64() - 1.5).abs() < 1e-10);
    }

    #[test]
    fn test_fmod_negative() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: -5.5,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: 2.0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Fmod.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert!((result.as_f64() - (-1.5)).abs() < 1e-10);
    }

    #[test]
    fn test_remainder() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: 5.5,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: 2.0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Remainder.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert!((result.as_f64() - (-0.5)).abs() < 1e-10);
    }

    #[test]
    fn test_fdim_positive() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: 5.0,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: 3.0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Fdim.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert!((result.as_f64() - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_fdim_zero() {
        let bytecode = encode_instructions(&[
            Instruction::LoadF {
                dst: Reg(0),
                value: 3.0,
            },
            Instruction::LoadF {
                dst: Reg(1),
                value: 5.0,
            },
            Instruction::ArithExtended {
                sub_op: ArithSubOpcode::Fdim.to_byte(),
                operands: vec![2, 0, 1],
            },
            Instruction::Ret { value: Reg(2) },
        ]);

        let module = create_test_module(bytecode, 4);
        let mut state = InterpreterState::new(module);
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);

        let result = dispatch_loop_table(&mut state).unwrap();
        assert!((result.as_f64() - 0.0).abs() < 1e-10);
    }
}

#[cfg(test)]
mod script_sync_boundary_tests {
    use super::*;
    use crate::{Instruction, bytecode::encode_instruction,
        module::{FunctionDescriptor, VbcModule},
        types::{TypeRef, TypeParamId, TypeParamDescriptor}};
    use super::super::state::ExceptionHandler;
    use std::sync::Arc;

    #[test]
    fn failed_sync_calls_preserve_parent_witness_handler_context_and_registers() {
        for closure in [false, true] {
            let mut module = VbcModule::new("sync_boundary".into());
            for (name, id, body) in [
                ("parent", 42, vec![Instruction::RetV]),
                ("fails", 7, vec![
                    Instruction::LoadI { dst: Reg(0), value: 17 },
                    Instruction::CtxProvide { ctx_type: 55, value: Reg(0), body_offset: 0 },
                    Instruction::Throw { error: Reg(0) },
                ]),
                ("healthy", 0, vec![Instruction::LoadI { dst: Reg(0), value: 42 }, Instruction::Ret { value: Reg(0) }]),
            ] {
                let mut descriptor = FunctionDescriptor::new(module.intern_string(name));
                descriptor.id = FunctionId(module.functions.len() as u32);
                descriptor.register_count = 8;
                if id != 0 { descriptor.type_params.push(TypeParamDescriptor { id: TypeParamId(id), ..Default::default() }); }
                descriptor.bytecode_offset = module.bytecode.len() as u32;
                for instruction in body { encode_instruction(&instruction, &mut module.bytecode); }
                descriptor.bytecode_length = module.bytecode.len() as u32 - descriptor.bytecode_offset;
                module.functions.push(descriptor);
            }
            let mut state = InterpreterState::new(Arc::new(module));
            state.call_stack.push_frame(FunctionId(0), 8, 0, Reg(0)).unwrap();
            state.registers.push_frame(8);
            state.call_stack.set_generic_witnesses(vec![TypeRef::Concrete(TypeId::INT)].into_boxed_slice());
            state.registers.set(0, Reg(0), Value::from_i64(123));
            state.set_pc(77);
            state.context_stack.provide(55, Value::from_i64(5), 1);
            state.exception_handlers.push(ExceptionHandler {
                handler_pc: 999, stack_depth: 1, reg_base: 0, func_id: FunctionId(0), grad_guard_watermark: 0, hessian_watermark: None,
            });
            state.current_exception = Some(super::super::state::PendingException::Thrown(Value::from_i64(9)));
            state.pending_call_witness = Some([TypeRef::Concrete(TypeId::TEXT)].into());
            let result = if closure {
                let mut data = vec![0; 8];
                data[..4].copy_from_slice(&1u32.to_ne_bytes());
                data.extend_from_slice(&1u16.to_le_bytes());
                crate::bytecode::encode_type_ref(&TypeRef::Concrete(TypeId::BOOL), &mut data);
                let object = state.heap.alloc_with_init(TypeId(0xC000), data.len(), |payload| payload.copy_from_slice(&data)).unwrap();
                call_closure_sync(&mut state, Value::from_ptr(object.as_ptr()), &[])
            } else {
                call_function_sync_with_witnesses(&mut state, FunctionId(1), &[],
                    Some([TypeRef::Concrete(TypeId::BOOL)].into()))
            };
            assert!(matches!(result, Err(InterpreterError::Panic { ref message }) if message.contains("17")), "{result:?}");
            assert_eq!(state.call_stack.depth(), 1);
            assert_eq!(state.registers.top(), 8);
            assert_eq!(state.pc(), 77);
            assert_eq!(state.get_reg(Reg(0)).as_i64(), 123);
            assert_eq!(state.context_stack.get(55).unwrap().as_i64(), 5);
            assert_eq!(state.exception_handlers.len(), 1);
            assert_eq!(state.exception_handlers.peek().unwrap().handler_pc, 999);
            assert!(matches!(state.current_exception, Some(super::super::state::PendingException::Thrown(value)) if value.as_i64() == 9));
            assert_eq!(state.call_stack.current_generic_witnesses().unwrap(), [TypeRef::Concrete(TypeId::INT)]);
            assert_eq!(state.pending_call_witness.as_deref().unwrap(), [TypeRef::Concrete(TypeId::TEXT)]);
            assert_eq!(call_function_sync(&mut state, FunctionId(2), &[]).unwrap().as_i64(), 42);
            assert_eq!(state.get_reg(Reg(0)).as_i64(), 123);
            assert_eq!(state.exception_handlers.peek().unwrap().handler_pc, 999);
        }
    }
}
