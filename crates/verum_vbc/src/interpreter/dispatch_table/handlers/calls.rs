//! Call operation handlers for VBC interpreter dispatch.
//!
//! Handles: Call (0x5B), CallR (0x5F), CallG (0x80), CallV (0x81),
//! CallClosure (0x5E), TailCall (0x5C), NewClosure (0x8A)

use super::super::super::autodiff_record::{propagate_arg, propagate_tail_args};
use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use crate::interpreter::stack::{ConcreteArguments, WitnessTable};
use super::super::DispatchResult;
use super::bytecode_io::*;
use super::call_route::{self, Route};
use super::ctx_runtime::EXPLICIT_LIFETIME_DEPTH;
use super::direct_calls::{Body, GenericSite, Site, Sites};
use crate::instruction::{Reg, RegRange};
use crate::module::FunctionId;
use crate::types::TypeId;
use crate::value::Value;
use verum_common::Maybe;

// ============================================================================
// Call Operations
// ============================================================================

/// **T0144** — the loud, NAMED diagnostic for a cross-module call the
/// ONE resolution authority ([`crate::module::VbcModule::resolve_external_bands`]
/// → [`crate::module::VbcModule::resolve_band_id`]) could not bind.
///
/// A band/stub id is a BY-NAME reference, never a function-table index
/// (`stub_ranges` §XMOD): one that survives to dispatch is a load-time
/// resolution defect. Pre-fix it surfaced as the bare
/// `FunctionNotFound(0x2000_00xx)` — band ids are deliberately not
/// `is_stub_id`, so the named stage-N lenient panic did not cover them
/// and the reader had to reverse a sentinel integer back to a call
/// site by hand. The precompile already recorded the qualified callee
/// in `external_function_names`, so the diagnostic states it.
///
/// The `[xmod-unresolved]` prefix is load-bearing: `run_global_ctors`
/// classifies it as the lenient ctor class, so one unresolved static
/// still cannot abort a whole test file (CTOR-UNWIND contract).
fn unresolved_xmod_call(
    module: &crate::module::VbcModule,
    func_id: FunctionId,
) -> InterpreterError {
    let callee = match module.band_reference_name(func_id.0) {
        Some(name) => format!("'{}'", name),
        None => "<no name recorded in external_function_names>".to_string(),
    };
    InterpreterError::Panic {
        message: format!(
            "[xmod-unresolved] cross-module call to {} never resolved (band id {}): \
             the callee's body is absent from the assembled module — its producing \
             module was pruned from the merge set, or its name was never registered. \
             Re-run with VERUM_TRACE_REMAP_FALLBACK=1 to see the merge-time \
             resolution attempt.",
            callee, func_id.0
        ),
    }
}

const IV_UNKNOWN: u8 = 0;
pub(super) const IV_NONE: u8 = 1;
const IV_WRAPPER_ONLY: u8 = 2;
const IV_RUNTIME: u8 = 3;

/// Call function: `dst = fn(args...)`
///
/// Format: `[0x5B] [dst:reg] [func_id:varint] [args:reg_range]`
pub(in super::super) fn handle_call(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let depth = state.call_stack.depth();
    if state.transient.local_lists.check_text_call(depth) {
        let result = direct_call(state)?;
        super::memory_collections::Locals::entered_text_call(state, depth, false);
        return Ok(result);
    }
    direct_call(state)
}

pub(super) enum DirectSelection {
    Unknown,
    Frame(Body),
    // Issued only by an executed constant producer, never inferred from
    // an empty range, a declaration name or the result value.
    Constant,
}

fn direct_call(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    // A sidecar belongs only to the immediately following method call.
    state.pending_call_witness = None;
    let site = Sites::current(state);
    let depth = state.call_stack.depth();
    let trace = crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCalls);
    if !trace
        && let Some(site) = site
        && let Some(body) = state.direct_calls.lookup(site)
        && state.intercept_verdicts.get(body.target.0 as usize) == Some(&IV_NONE)
    {
        // Scalar batching may already have retired the staging Mov.
        // Enter only at the exact ordinary Call, before changing its PC
        // or suspending any local ownership permissions. A miss leaves the
        // already charged call and all of its ordinary checks intact.
        if body.args.count == 1
            && state.baseline_jit().is_some()
            && state.cbgr_deref_source.is_none()
            && let Some(frame) = state.call_stack.current()
            && frame.operand_end == u32::MAX
            && body.args.start.0 < frame.reg_count
            && state.get_reg(body.args.start).is_regular_ptr()
            && let Some((caller, pc)) = frame.pc.checked_sub(1).map(|pc| (frame.function, pc))
            && crate::jit::borrowed_run::execute(state, caller, pc)?
        {
            return Ok(DispatchResult::Continue);
        }
        state.set_pc(body.resume);
        state.transient.local_lists.begin_cached_frame(depth);
        let result = enter_body(state, body);
        confirm_direct_frame(state, depth, DirectSelection::Frame(body), result.is_ok());
        return result;
    }
    // Suspend sealed entry permissions before any implicit intercept
    // can run. Only an actual ordinary frame may restore them.
    state.transient.local_lists.unresolved_call(depth);
    let mut entered = DirectSelection::Unknown;
    let result = resolve_call(state, site, trace, &mut entered);
    confirm_direct_frame(state, depth, entered, result.is_ok());
    result
}

// The handoff is between execution frames, not cache entries. A monomorphic
// cache hit and an uncached generic body must both have entered exactly the
// decoded frame. Neither an intercept nor a scalar leaf can stand in for it.
#[inline]
fn confirm_direct_frame(
    state: &mut InterpreterState,
    depth: usize,
    selection: DirectSelection,
    success: bool,
) {
    if !state.transient.local_lists.check_direct_frame(depth) {
        return;
    }
    let entered = match selection {
        DirectSelection::Constant if success && depth == 2 && state.call_stack.depth() == depth => {
            state.transient.local_lists.selected_reader(depth, None);
            return;
        }
        DirectSelection::Frame(body) if success => Some(body),
        _ => None,
    };
    let selected = entered.is_some_and(|body| {
        state.call_stack.depth() == depth + 1
            && state.intercept_verdicts.get(body.target.0 as usize) == Some(&IV_NONE)
            && state.call_stack.current().is_some_and(|f| {
                f.function == body.target && f.return_pc == body.resume && f.pc == 0
                    && f.return_reg == body.dst && f.reg_count == body.registers
            })
            && state.module.get_function(body.target).is_some_and(|f| {
                f.id == body.target && f.register_count == body.registers && f.bytecode_length != 0
                    && !f.requires_intrinsic_implementation() && !f.is_generator
                    && f.closure_capture_count.is_none() && f.contexts.is_empty()
                    && f.params.len() == usize::from(body.args.count)
                    && f.register_count >= u16::from(body.args.count)
            })
    });
    state.transient.local_lists.selected_reader(
        depth,
        entered.filter(|_| selected).map(|b| (b.resume, b.target, b.args, b.dst)),
    );
    state.transient.local_lists.finish_direct_frame(depth, selected);
}

fn resolve_call(
    state: &mut InterpreterState,
    site: verum_common::Maybe<Site>,
    trace: bool,
    entered: &mut DirectSelection,
) -> InterpreterResult<DispatchResult> {
    let (dst, func_id, args) = read_call_operands(state)?;

    // Task #16 stages 1+2 unresolved-stub detection (deferred reland
    // prerequisite).  Stage-1 / stage-2 pre-passes in
    // `stdlib_bootstrap.rs` reserve two sentinel FunctionId ranges:
    //
    //   * Stage-1 canonical-type static-method stubs:
    //       [u32::MAX - 0x50_0000, u32::MAX - 0x40_0000]
    //   * Stage-2 stdlib-variant-constructor stubs:
    //       [u32::MAX - 0xD0_0000, u32::MAX - 0xC0_0000]
    //
    // When stages 1+2 are active and the producing module SUCCEEDS,
    // its real body's `register_function` overwrites the stub via
    // the gate at `stdlib_bootstrap.rs:1453`.  When the producing
    // module FAILS to compile, the stub stays — the caller's codegen
    // already emitted `Call { func_id = sentinel }` because the
    // stub was visible in `ctx.functions` at compile time, but the
    // archive has no body at that id (stubs are codegen-context
    // entries, not VBC functions).
    //
    // Pre-fix the runtime fell through to
    // `InterpreterError::FunctionNotFound(func_id)` with the
    // generic `Function N not found` message, which is strictly
    // WORSE than the pre-stages clean lenient-skip panic carrying
    // the original method name.  This was the regression that
    // forced reverting stages 1+2 in commits 09416454a +
    // e8e4a82ac + 081459a11 + c322b9010.
    //
    // **Re-attempt prerequisite landed here**: detect sentinel-range
    // FunctionIds at the dispatch boundary and emit a clean
    // `[lenient] <T>.<m> stub never resolved` panic.  Once this
    // safety net is in tree, stages 1+2 can be re-applied without
    // the regression hazard — the failure mode degrades gracefully
    // (panic-stub-equivalent message) instead of catastrophically
    // (`Function N not found` with no actionable context).
    //
    // The function name is recovered from a side-table embedded in
    // the archive (see `verum_vbc::module::VbcModule::stub_names`)
    // when present; otherwise falls back to the bare id for
    // diagnosis.
    // Canonical stub-id ranges live in `crate::stub_ranges` (stages
    // 1-4). When the producing module's real body lands, the registry
    // entry is overwritten, BUT any bytecode that compiled BEFORE the
    // overwrite still holds the stub_id at its Call sites.
    // `ArchiveBodyRemap::map_function` actively rejects stub-range ids
    // in Tier 2a/2b so the remap can chase the real id via the
    // archive-wide name index — this branch is a runtime safety net
    // for the case where even that fallback misses (e.g. the producing
    // module failed to compile, the unique-name index has no real-body
    // entry, or the body lives only in a still-unloaded archive).
    //
    // T0144: the carried-fact band-resolution map (computed once at
    // module assembly) is consulted FIRST — one resolution point for
    // cross-module band/stub references instead of per-dispatch
    // chases. Misses fall through to the loud paths unchanged.
    let func_id = state
        .module
        .resolve_band_id(func_id.0)
        .unwrap_or(func_id);
    // REMAP-POISON-1 (T0144): a poisoned id marks a call whose
    // archive-local target had no remap entry and no name at merge —
    // the alternative was a silent misroute onto whatever function
    // occupies the raw id. Die loud with the recovery path.
    if crate::stub_ranges::is_remap_poison(func_id.0) {
        return Err(InterpreterError::Panic {
            message: "[remap-poison] call target was an archive-local id with no \
                      remap entry and no name (REMAP-POISON-1/T0144): the callee's \
                      producing module was pruned from the merge set. Re-run with \
                      VERUM_TRACE_REMAP_FALLBACK=1 to see the original archive id \
                      at merge time."
                .to_string(),
        });
    }
    let stub_stage = crate::stub_ranges::stage_of(func_id.0);

    // Get function descriptor — extract needed fields to release borrow.
    // For sentinel-range IDs, we check lookup AND body before panicking:
    // a real overlaid body (`bytecode_length > 0`) is the SUCCESS case
    // for a future stages-1+2 reland and dispatches normally.  Only
    // stubs that never got resolved (lookup miss OR empty body) emit
    // the lenient panic.
    let func = match state.module.get_function(func_id) {
        Some(f) => f,
        None => {
            if let Some(stage) = stub_stage {
                let stub_class = crate::stub_ranges::stub_class(func_id.0).unwrap_or("stub");
                // **T1172** — NAME the callee. The module records the
                // qualified name of every band/stub reference in
                // `external_function_names`, and `band_reference_name`
                // already reads it for the XMOD branch a few lines
                // below; the stage-N branch printed a bare sentinel
                // number instead, and the advice it gave in its place
                // ("check for `[lenient] SKIP` warnings") sends the
                // reader to a log that, for this class, has nothing in
                // it. An id with no recorded name still prints as
                // before — the absence is then itself the finding.
                let callee = state
                    .module
                    .band_reference_name(func_id.0)
                    .map(|n| format!(" to '{}'", n))
                    .unwrap_or_default();
                return Err(InterpreterError::Panic {
                    message: format!(
                        "[lenient] stage-{} {} stub{} never resolved (func_id={}); the producing stdlib module failed precompile OR the body lives in an archive that wasn't loaded — check stderr for `[lenient] SKIP <Type>.<method>` warnings during the build",
                        stage, stub_class, callee, func_id.0
                    ),
                });
            }
            // T0144: a BY-NAME cross-module reference that survived the
            // carried-fact resolution — say WHICH callee never resolved
            // instead of leaving the reader a bare sentinel id.
            if crate::stub_ranges::is_xmod_name_reference(func_id.0) {
                // The band carries the callee's qualified NAME, and a whole
                // class of these callees is bodyless BY DESIGN — platform
                // oracles like `core.sys.common.__ctx_store_tier0_raw` that
                // this file answers from `try_dispatch_intrinsic_*`. Their
                // producing module is filter-rejected from the merge set
                // precisely because there is no body worth merging, so
                // "body absent" is the expected state, not a defect.
                //
                // Try the by-name intercept before reporting a miss (T0734).
                // Measured: `block_on_end_to_end.vr` died here on
                // `__ctx_store_tier0_raw` while this very file has answered
                // that name all along — the diagnostic even printed it. A
                // genuine miss still dies, and still dies NAMED.
                if let Some(name) = state.module.band_reference_name(func_id.0) {
                    let name = name.to_string();
                    let caller_base = state.reg_base();
                    if let Some(value) = try_dispatch_intrinsic_named(
                        state,
                        name,
                        dst,
                        args.start,
                        args.count as u8,
                        caller_base,
                        IntrinsicNameOrigin::ExternalSymbol,
                    )? {
                        state.set_reg(dst, value);
                        return Ok(DispatchResult::Continue);
                    }
                }
                return Err(unresolved_xmod_call(&state.module, func_id));
            }
            return Err(InterpreterError::FunctionNotFound(func_id));
        }
    };
    if let Some(stage) = stub_stage
        && func.bytecode_length == 0
    {
        let stub_class = crate::stub_ranges::stub_class(func_id.0).unwrap_or("stub");
        // T1172: same naming as the never-resolved branch above.
        let callee = state
            .module
            .band_reference_name(func_id.0)
            .map(|n| format!(" to '{}'", n))
            .unwrap_or_default();
        return Err(InterpreterError::Panic {
            message: format!(
                "[lenient] stage-{} {} stub{} never overlaid (func_id={}); descriptor present but bytecode_length=0 — the producing stdlib module failed to emit a body. Check stderr for `[lenient] SKIP <Type>.<method>` warnings during the build",
                stage, stub_class, callee, func_id.0
            ),
        });
    }
    let bytecode_length = func.bytecode_length;
    let func_name_id = func.name;
    let reg_count = func.register_count;
    let has_intrinsic_marker = func.intrinsic_name.is_some();
    let declared_intrinsic = func.requires_intrinsic_implementation();
    let exact = func.id == func_id && func.params.len() == usize::from(args.count);
    let ordinary = !trace && exact && call_route::ordinary_signature(func, args.count);

    if trace {
        let func_name: String = state
            .module
            .strings
            .get(func_name_id)
            .map(|s| s.to_string())
            .unwrap_or_default();
        eprintln!(
            "[trace-call] handler=Call func_id={} name='{}' descriptor.id={} args.count={} bytecode_length={}",
            func_id.0, func_name, func.id.0, args.count, bytecode_length
        );
    }

    // A mismatched operand count must neither consume nor publish the
    // descriptor verdict. In particular a declined first probe cannot
    // suppress an interceptor at another Call with the right arity.
    let idx = func_id.0 as usize;
    let route = match state.intercept_verdicts.get(idx).copied() {
        Some(IV_NONE) if exact => Route::Body,
        Some(IV_WRAPPER_ONLY) if exact => Route::Wrapper,
        Some(IV_RUNTIME) if exact => Route::Runtime,
        _ => {
            let route = if func.id != func_id {
                Route::Runtime
            } else {
                Route::select(&state.module, func, args.count)
            };
            if exact {
                if state.intercept_verdicts.len() <= idx {
                    state.intercept_verdicts.resize(idx + 1, IV_UNKNOWN);
                }
                state.intercept_verdicts[idx] = match route {
                    Route::Body => IV_NONE,
                    Route::Wrapper => IV_WRAPPER_ONLY,
                    Route::Runtime => IV_RUNTIME,
                };
            }
            route
        }
    };
    if route == Route::Wrapper {
        let caller_base = state.reg_base();
        let wrapper = state
            .module
            .strings
            .get(func_name_id)
            .and_then(super::wrapper_runtime::heap_cell_method);
        if let Some(result) = super::wrapper_runtime::try_intercept_wrapper_call(
            state,
            wrapper,
            args.start.0,
            args.count,
            caller_base,
        )? {
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
    } else if route == Route::Runtime {
        let caller_base = state.reg_base();
        // Hold the immutable name table across the mutable host call.
        let module = std::sync::Arc::clone(&state.module);
        let func_name = module.get_string(func_name_id).unwrap_or_default();
        if !func_name.is_empty() {
            // Char mutators write through the caller's slot before
            // filesystem dispatch. Hashers use their ordinary VBC bodies.
            if let Some(result) = super::char_runtime::try_intercept_char_mutator(
                state,
                func_name,
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            // A Heap cell carries its allocation header across a raw transfer.
            if let Some(result) = super::wrapper_runtime::try_intercept_wrapper_call(
                state,
                super::wrapper_runtime::heap_cell_method(&func_name),
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            // NB: V-LLSI context-system + defer raw intrinsics
            // (`__ctx_*_raw` / `__defer_*_raw`) used to be intercepted
            // here as a sibling to char_runtime.  The
            // widened bytecode_length gate below (`is_intrinsic_stub`)
            // now routes them through `try_dispatch_intrinsic_function`
            // directly.  See the `is_intrinsic_stub` comment for
            // the architectural rationale.
            if let Some(result) = super::shell_runtime::try_intercept_shell_runtime(
                state,
                func_name,
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            if let Some(result) = super::file_runtime::try_intercept_file_runtime(
                state,
                func_id,
                func_name,
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            // Path/PathBuf constructors and free helpers
            // (`Path.new`, `PathBuf.from`, etc.).  Sibling to file_runtime —
            // see `path_ops_runtime` doc comment for the rationale.
            if let Some(result) = super::path_ops_runtime::try_intercept_path_constructor(
                state,
                func_name,
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            // Path/PathBuf INHERENT methods statically dispatched
            // via Call(func_id) when codegen knew the receiver
            // type at compile time.  Mirrors the CallM-path
            // `try_intercept_path_method` but treats arg[0] as
            // the receiver.  Without this sibling,
            // `p.join_str(&other)` where `p: &Path` lands at the
            // stub `RetV` and returns Unit, propagating up as
            // "path='<value:N>' exists=false" at downstream
            // `path_exists(&joined.as_path())` call sites.
            if let Some(result) = super::path_ops_runtime::try_intercept_path_inherent_call(
                state,
                func_name,
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            // Remaining runtime Text operations.
            let declared_text_mutator = state
                .module
                .get_function(func_id)
                .is_some_and(|f| f.source_mutates(&state.module, crate::types::TypeId::TEXT));
            if !declared_text_mutator && let Some(result) = super::text_static_runtime::try_intercept_text_static_runtime(
                state,
                func_name,
                args.start.0,
                args.count,
                caller_base,
                entered,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            if let Some(result) = super::env_runtime::try_intercept_env_runtime(
                state,
                func_name,
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            if let Some(result) = super::stdio_runtime::try_intercept_stdio_runtime(
                state,
                func_name,
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            if let Some(result) = super::process_runtime::try_intercept_process_runtime(
                state,
                func_name,
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            if let Some(result) = super::net_runtime::try_intercept_net_runtime(
                state,
                func_name,
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            // Runtime-bridge getters (#330): supply Tier 0 defaults
            // for `verum_get_runtime_*` so AsyncRuntimeConfig.default()
            // and other manifest-bridge consumers work in `verum run`
            // without AOT's `__verum_runtime_*` globals.
            if let Some(result) = super::runtime_bridge::try_intercept_runtime_bridge(
                state,
                func_name,
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            // Async-runtime intercept (#334): top-level `block_on`
            // call. Under the interpreter's documented "async-as-sync"
            // semantics (codegen/expressions.rs:12778 — async fns
            // are NOT compiled to suspend/resume state machines),
            // `block_on(small_work())` receives the already-computed
            // body value (e.g. `Int(42)`), not a Future state
            // machine. The pure-Verum `.poll()` dispatch crashes on
            // a non-Heap receiver; intercept short-circuits.
            if let Some(result) = super::async_runtime::try_intercept_async_runtime(
                state,
                func_name,
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
            if call_route::legacy_backtrace(&state.module, func_name, args.count) {
                let trace = super::backtrace_runtime::legacy_backtrace(state)?;
                state.set_reg(dst, trace);
                return Ok(DispatchResult::Continue);
            }
            // panic_impl(msg, file, line, col) intercept
            // (PANIC-IMPL-EXIT-1, T0148): the stdlib body writes stderr
            // then exit_process(101) — correct for Tier-1 top-level
            // panics, but under the interpreter it made panic_at /
            // resume_unwind uncatchable (ProcessExit is not a panic)
            // and killed the whole per-file test batch. Raise the
            // canonical InterpreterError::Panic instead so
            // catch_unwind can catch it and uncaught panics report
            // per-test.
            // (Never yields Some — it either declines with Ok(None) or
            // raises the panic via Err, which `?` propagates.)
            let _ = super::panic_runtime::try_intercept_panic_impl(
                state,
                func_id,
                args.start.0,
                args.count,
                caller_base,
            )?;
            // catch_unwind(f) intercept (#50): run f, catch the
            // panic-class errors (Panic / AssertionFailed /
            // Unreachable), build Result<T, PanicInfo>.  Must come
            // LAST so other intercepts that match "catch_unwind" are
            // not reachable (none currently).
            if let Some(result) = super::panic_runtime::try_intercept_catch_unwind(
                state,
                func_id,
                args.start.0,
                args.count,
                caller_base,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
        }
    }

    // Declaration provenance selects intrinsic dispatch. Generated forward
    // returns never establish an implementation, and real source bodies retain
    // their semantics even when their instruction stream is only a Unit return.
    if declared_intrinsic || (bytecode_length == 0 && !has_intrinsic_marker) {
        let caller_base = state.reg_base();
        if let Some(result) = try_dispatch_intrinsic_function(
            state,
            func_id,
            dst,
            args.start,
            args.count,
            caller_base,
        )? {
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
        // Fall through to normal call path — function may have register_count > 0
        // but empty bytecode (e.g., placeholder stubs that immediately return).
    }

    let body = Body { target: func_id, resume: state.pc(), dst, registers: reg_count, args };
    let result = enter_body(state, body)?;
    if !trace && !declared_intrinsic && exact && route == Route::Body {
        *entered = DirectSelection::Frame(body);
    }
    if ordinary && let Some(site) = site
        && state.intercept_verdicts.get(func_id.0 as usize) == Some(&IV_NONE)
    {
        state.direct_calls.remember(&state.module, site, body);
    }
    Ok(result)
}

#[inline]
fn can_enter_native(state: &InterpreterState) -> bool {
    use crate::interpreter::env_flags::{self, Flag};
    if state.task_may_suspend
        || state.config.count_instructions
        || state.grad_recording
        || state.scalar_recording.is_some()
        || state.hessian_input.is_some()
        || !state.grad_reg_nodes.is_empty()
        || state.pending_deref_receiver.is_some()
        || state.pending_call_witness.is_some()
        || state.method_profile.is_some()
        || env_flags::dispatch_trace_mask() != 0
        || env_flags::is_set(Flag::TrapSelfref)
        || env_flags::is_set(Flag::TraceCalls)
    {
        return false;
    }
    true
}

/// Physical registers touched by a linked reader or scalar edge. Only the
/// set is reusable. No live owner, generation or permission is cached.
#[derive(Default)]
pub(crate) struct ReaderSlots {
    words: smallvec::SmallVec<[u64; 1]>,
    receiver: Reg,
    highest: u16,
}

impl ReaderSlots {
    #[cold]
    pub(crate) fn link<'a>(
        receiver: Reg,
        writes: impl IntoIterator<Item = &'a (Reg, u8)>,
    ) -> Self {
        use crate::interpreter::transient::DetachedSlots;

        let mut set = Self::default();
        if usize::from(receiver.0) >= DetachedSlots::LIMIT {
            return set;
        }
        set.receiver = receiver;
        for &(reg, _) in writes {
            if reg == receiver || usize::from(reg.0) >= DetachedSlots::LIMIT {
                // An unrepresentable set can never authorize a sealed entry.
                return Self::default();
            }
            set.insert(reg);
        }
        if !set.words.is_empty() {
            set.insert(receiver);
        }
        set
    }

    fn insert(&mut self, reg: Reg) {
        let index = usize::from(reg.0) / 64;
        if index >= self.words.len() {
            self.words.resize(index + 1, 0);
        }
        self.words[index] |= 1u64 << (reg.0 % 64);
        self.highest = self.highest.max(reg.0);
    }

    #[inline]
    pub(in crate::interpreter) fn words_for(&self, receiver: Reg, width: u16) -> Maybe<&[u64]> {
        (receiver == self.receiver && self.highest < width && !self.words.is_empty())
            .then_some(self.words.as_slice())
    }
}

/// The selected group has no writable parameter, side effect or hidden
/// argument. A sealed local still requires an explicit proof that all
/// physical sources and destinations are independent of the owner.
#[inline]
pub(crate) fn can_commit_readers(
    state: &InterpreterState,
    caller: FunctionId,
    receiver: Reg,
    writes: &ReaderSlots,
    reference: Value,
) -> bool {
    state.transient.local_lists.permits_direct_return(state.call_stack.depth(), None)
        || super::memory_collections::Locals::permits_reader_group(
            state, caller, receiver, writes, reference,
        )
}

pub(crate) fn can_group_readers(state: &InterpreterState, caller: FunctionId) -> bool {
    can_enter_native(state)
        && !state.transient.observes_branch()
        && !state.transient.pending_projection()
        && state.call_stack.current_generic_witnesses().is_none()
        && state.call_stack.current().is_some_and(|f| {
            f.function == caller && f.parameter_convention_checked
                && f.operand_end == u32::MAX
                && !state.registers.has_native_cell_in_window(f.reg_base, f.reg_count)
                && state.module.get_function(caller).is_some_and(|d| d.register_count == f.reg_count)
        })
}

pub(crate) fn borrowed_site_present(
    state: &InterpreterState,
    caller: FunctionId,
    operand_pc: u16,
) -> bool {
    Sites::plain_body(state, caller, operand_pc).is_some()
}

/// Before sealing a group, require the ordinary dispatcher to have selected
/// this exact immutable positional edge in the same module.
pub(crate) fn borrowed_site(
    state: &mut InterpreterState,
    caller: FunctionId,
    pc: u32,
    callee: FunctionId,
    dst: Reg,
    arg: Reg,
    resume: u32,
    reference: Value,
) -> bool {
    let Some(operand) = pc.checked_add(1).and_then(|p| u16::try_from(p).ok()) else {
        return false;
    };
    let Some(body) = Sites::plain_body(state, caller, operand) else {
        return false;
    };
    body.target == callee && body.dst == dst && body.resume == resume
        && body.args.start == arg && body.args.count == 1
        && super::super::conventions::check_direct_call_convention(
            state, caller, callee, state.reg_base(), Some(reference), RegRange { start: arg, count: 0 },
        )
}

/// One physical loan and the pointer *stored in* its slot, observed together.
/// This identifies a binding, not a live heap object. Only the immediately
/// adjacent, non-suspending reader edge may compare two such observations.
pub(crate) struct ReaderLoan {
    pub(crate) reference: Value,
    owner: Value,
}

impl ReaderLoan {
    #[inline]
    pub(crate) fn same_binding(&self, next: &Self) -> bool {
        self.reference.bits() == next.reference.bits() && self.owner.bits() == next.owner.bits()
    }
}

#[inline]
pub(crate) fn borrowed_receiver(state: &InterpreterState, src: Reg) -> Option<ReaderLoan> {
    if state.cbgr_deref_source.is_some_and(|(reg, _)| reg == src.0) {
        return None;
    }
    // Do not follow register aliases that might be overwritten by this group.
    let value = state.get_reg(src);
    if value.is_nil() || !value.is_regular_ptr() {
        return None;
    }
    Some(ReaderLoan {
        reference: super::cbgr::register_loan(state, src),
        owner: value,
    })
}

#[inline]
fn try_direct_native_call(
    state: &mut InterpreterState,
    body: Body,
    receiver: Maybe<Value>,
) -> InterpreterResult<bool> {
    let Some(cache) = state.active_baseline_jit() else {
        return Ok(false);
    };
    if cache.skip_direct_entry(state, body.target)
        || !can_enter_native(state)
        || !state.transient.local_lists.permits_direct_return(state.call_stack.depth(), None)
    {
        return Ok(false);
    }
    let Some(caller) = state.call_stack.current() else {
        return Ok(false);
    };
    if !caller.parameter_convention_checked
        || caller.operand_end != u32::MAX
        || body.dst.0 >= caller.reg_count
        || (body.args.count != 0
            && u32::from(body.args.start.0) + u32::from(body.args.count)
                > u32::from(caller.reg_count))
    {
        return Ok(false);
    }
    let caller_base = caller.reg_base;
    let caller_fn = caller.function;
    if !super::super::conventions::check_direct_call_convention(
        state,
        caller_fn,
        body.target,
        caller_base,
        receiver,
        body.args,
    ) {
        return Ok(false);
    }
    let max_reg_room = state.registers.frame_room();
    crate::jit::try_execute_direct_call(
        state,
        caller_base,
        body.target,
        receiver,
        body.args,
        body.dst,
        body.resume,
        max_reg_room,
    )
}

/// A prepared terminal edge can read caller arguments directly. Other
/// calls push an unchecked frame and validate at the first instruction.
#[inline]
fn enter_body(state: &mut InterpreterState, body: Body) -> InterpreterResult<DispatchResult> {
    if try_direct_native_call(state, body, None)? {
        return Ok(DispatchResult::Continue);
    }
    if super::scalar_leaf::selected_call(state, body.target, None, body.args, body.dst) {
        return Ok(DispatchResult::Continue);
    }
    let caller_base = state.reg_base();
    let new_base = state.call_stack.push_frame(body.target, body.registers, body.resume, body.dst)?;
    push_function_arguments(state, caller_base, new_base, body.registers, body.args)?;
    state.record_call();
    Ok(DispatchResult::Continue)
}

/// Complete a just-pushed frame when the register window wasn't seeded.
/// Register admission checks both logical and physical limits before any
/// slot changes. On refusal only the provisional call frame needs undoing.
#[inline]
pub(super) fn admit_call_registers(
    state: &mut InterpreterState,
    reg_count: u16,
) -> InterpreterResult<()> {
    if let Err(new_top) = state.registers.try_push_frame(reg_count) {
        state.call_stack.pop_frame()?;
        return Err(crate::interpreter::RegisterFile::frame_overflow(new_top));
    }
    Ok(())
}

/// Call, CallR and CallG have the same contiguous argument layout.
#[inline]
fn push_function_arguments(
    state: &mut InterpreterState,
    caller_base: u32,
    new_base: u32,
    reg_count: u16,
    args: RegRange,
) -> InterpreterResult<()> {
    if !state.grad_recording
        && state.registers.try_push_call(caller_base, new_base, reg_count, args, None)
    {
        return Ok(());
    }
    push_arguments_slow(state, caller_base, new_base, reg_count, args, None, true)
}

/// CallM and CallV have already selected the receiver (including whether
/// to pass one). Only attach witnesses after the register window is live.
/// CallFrame::new starts the callee at PC zero and retains the caller's PC.
pub(super) fn enter_method_body(
    state: &mut InterpreterState,
    target: FunctionId,
    registers: u16,
    dst: Reg,
    args: RegRange,
    receiver: Maybe<Value>,
    witnesses: Maybe<WitnessTable>,
) -> InterpreterResult<DispatchResult> {
    // Resolution owns the receiver and witnesses. Direct and framed
    // execution must both resume at the same point in the caller.
    let resume = state.pc();
    let body = Body { target, registers, resume, dst, args };
    if witnesses.is_none() && try_direct_native_call(state, body, receiver)? {
        return Ok(DispatchResult::Continue);
    }
    let caller = state.reg_base();
    let callee = state.call_stack.push_frame(target, registers, resume, dst)?;
    if state.grad_recording
        || !state.registers.try_push_call(caller, callee, registers, args, receiver)
    {
        push_arguments_slow(state, caller, callee, registers, args, receiver, false)?;
    }
    if let Some(table) = witnesses {
        state.call_stack.attach_witnesses(table);
    }
    state.record_call();
    Ok(DispatchResult::Continue)
}

/// Growth, mapped slots, tracing and recording require ordinary admission
/// and per-slot access. Keep this loop out of the contiguous call path.
/// Numeric methods transfer their own receiver and argument origins.
#[inline(never)]
fn push_arguments_slow(
    state: &mut InterpreterState,
    caller: u32,
    callee: u32,
    registers: u16,
    args: RegRange,
    receiver: Maybe<Value>,
    propagate: bool,
) -> InterpreterResult<()> {
    admit_call_registers(state, registers)?;
    if let Some(value) = receiver {
        state.registers.set(callee, Reg(0), value);
    }
    let prefix = u16::from(receiver.is_some());
    for index in 0..u16::from(args.count) {
        let src = Reg(args.start.0 + index);
        let dst = Reg(prefix + index);
        let value = state.registers.get(caller, src);
        state.registers.set(callee, dst, value);
        if propagate {
            propagate_arg(state, caller, src, callee, dst);
        }
    }
    Ok(())
}

/// CallR (0x5F) - Indirect call via register.
///
/// The function address is stored in a register rather than being a constant.
pub(in super::super) fn handle_call_indirect(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // A CallM witness cannot cross another call boundary.
    state.pending_call_witness = None;
    let call_pc = state.pc().saturating_sub(1) as usize;
    let dst = read_reg(state)?;
    let fn_reg = read_reg(state)?;
    let argc = read_u8(state)?;
    let frame = state.call_stack.current().ok_or(InterpreterError::StackUnderflow)?;
    let frame_size = frame.reg_count;
    if dst.0 >= frame_size {
        return Err(InterpreterError::InvalidRegister { reg: dst, frame_size });
    }
    let args = RegRange::for_call_r(fn_reg, argc, frame_size)
        .map_err(|reg| InterpreterError::InvalidRegister { reg, frame_size })?;

    // Get function reference from register
    let fn_val = state.get_reg(fn_reg);

    // Check if it's a function reference
    if fn_val.is_func_ref() {
        let func_id = fn_val.as_func_id();

        // Get function descriptor
        let func = state
            .module
            .get_function(func_id)
            .ok_or(InterpreterError::FunctionNotFound(func_id))?;

        let reg_count = func.register_count;
        if func.closure_capture_count.is_some()
            || func.arity() != usize::from(argc)
            || u16::from(argc) > reg_count
        {
            return Err(InterpreterError::InvalidOperand {
                message: format!(
                    "CallR cannot pass {argc} arguments to {func_id:?} (arity {}, registers {reg_count}, closure captures {:?})",
                    func.arity(), func.closure_capture_count
                ),
            });
        }
        // A raw function register carries no type witnesses or closure environment.
        if !func.type_params.is_empty() {
            return Err(InterpreterError::InvalidBytecode {
                pc: call_pc,
                message: "generic CallR requires explicit type witnesses".into(),
            });
        }
        let caller = state.module.get_function(frame.function)
            .ok_or(InterpreterError::FunctionNotFound(frame.function))?;
        state.module.validate_parameter_call(caller, func)
            .map_err(|message| InterpreterError::InvalidBytecode {
                pc: call_pc, message: message.into_string(),
            })?;
        let return_pc = state.pc();
        let caller_base = state.reg_base();

        // Push new frame
        let new_base = state
            .call_stack
            .push_frame(func_id, reg_count, return_pc, dst)?;

        push_function_arguments(state, caller_base, new_base, reg_count, args)?;
        state.record_call();
        Ok(DispatchResult::Continue)
    } else {
        Err(InterpreterError::TypeMismatch {
            expected: "function reference",
            got: "other",
            operation: "indirect call",
        })
    }
}

/// CallG (0x80) - Generic function call with type parameters.
///
/// Encoding: opcode + dst:reg + func_id:varint + type_args:TypeRef vector + args:reg_range.
pub(in super::super) fn handle_call_generic(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let depth = state.call_stack.depth();
    if state.transient.local_lists.check_text_call(depth) {
        let result = generic_call(state)?;
        super::memory_collections::Locals::entered_text_call(state, depth, true);
        return Ok(result);
    }
    generic_call(state)
}

fn generic_call(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    // CallG supplies its own witnesses; never leak a method sidecar onward.
    state.pending_call_witness = None;
    let trace = crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCalls);
    let key = if trace { None } else { GenericSite::current(state) };
    if let Some((body, witnesses)) = key.and_then(|key| key.lookup(&state.direct_calls)) {
        state.set_pc(body.resume);
        return match witnesses {
            Some(table) => enter_generic_body(state, body, WitnessTable::Shared(table)),
            None => enter_body(state, body),
        };
    }
    resolve_generic_call(state, key, trace)
}

fn resolve_generic_call(
    state: &mut InterpreterState,
    key: verum_common::Maybe<GenericSite>,
    trace: bool,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let func_id = FunctionId(read_operand(state, crate::bytecode::decode_call_target)?);
    let type_args = read_call_witnesses(state)?;
    let args = read_reg_range(state)?;

    // QUALIFIED-CALL-2: same named stage-N lenient panic as
    // `handle_call` — a stub-range id surviving to CallG dispatch is
    // an unresolved BY-NAME reference and must die LOUD with its
    // stage/class, never the bare `Function N not found`.
    //
    // T0144: carried-fact band resolution first (see handle_call).
    let func_id = state
        .module
        .resolve_band_id(func_id.0)
        .unwrap_or(func_id);
    // REMAP-POISON-1 (T0144): a poisoned id marks a call whose
    // archive-local target had no remap entry and no name at merge —
    // the alternative was a silent misroute onto whatever function
    // occupies the raw id. Die loud with the recovery path.
    if crate::stub_ranges::is_remap_poison(func_id.0) {
        return Err(InterpreterError::Panic {
            message: "[remap-poison] call target was an archive-local id with no \
                      remap entry and no name (REMAP-POISON-1/T0144): the callee's \
                      producing module was pruned from the merge set. Re-run with \
                      VERUM_TRACE_REMAP_FALLBACK=1 to see the original archive id \
                      at merge time."
                .to_string(),
        });
    }
    let stub_stage = crate::stub_ranges::stage_of(func_id.0);

    // Get function descriptor — extract needed fields to release borrow
    let func = match state.module.get_function(func_id) {
        Some(f) => f,
        None => {
            if let Some(stage) = stub_stage {
                let stub_class = crate::stub_ranges::stub_class(func_id.0).unwrap_or("stub");
                // **T1172** — NAME the callee. The module records the
                // qualified name of every band/stub reference in
                // `external_function_names`, and `band_reference_name`
                // already reads it for the XMOD branch a few lines
                // below; the stage-N branch printed a bare sentinel
                // number instead, and the advice it gave in its place
                // ("check for `[lenient] SKIP` warnings") sends the
                // reader to a log that, for this class, has nothing in
                // it. An id with no recorded name still prints as
                // before — the absence is then itself the finding.
                let callee = state
                    .module
                    .band_reference_name(func_id.0)
                    .map(|n| format!(" to '{}'", n))
                    .unwrap_or_default();
                return Err(InterpreterError::Panic {
                    message: format!(
                        "[lenient] stage-{} {} stub{} never resolved (func_id={}); the producing stdlib module failed precompile OR the body lives in an archive that wasn't loaded — check stderr for `[lenient] SKIP <Type>.<method>` warnings during the build",
                        stage, stub_class, callee, func_id.0
                    ),
                });
            }
            // T0144: same NAMED diagnostic as `handle_call` — a band
            // reference reaching CallG dispatch is the identical
            // load-time resolution defect.
            if crate::stub_ranges::is_xmod_name_reference(func_id.0) {
                // The band carries the callee's qualified NAME, and a whole
                // class of these callees is bodyless BY DESIGN — platform
                // oracles like `core.sys.common.__ctx_store_tier0_raw` that
                // this file answers from `try_dispatch_intrinsic_*`. Their
                // producing module is filter-rejected from the merge set
                // precisely because there is no body worth merging, so
                // "body absent" is the expected state, not a defect.
                //
                // Try the by-name intercept before reporting a miss (T0734).
                // Measured: `block_on_end_to_end.vr` died here on
                // `__ctx_store_tier0_raw` while this very file has answered
                // that name all along — the diagnostic even printed it. A
                // genuine miss still dies, and still dies NAMED.
                if let Some(name) = state.module.band_reference_name(func_id.0) {
                    let name = name.to_string();
                    let caller_base = state.reg_base();
                    if let Some(value) = try_dispatch_intrinsic_named(
                        state,
                        name,
                        dst,
                        args.start,
                        args.count as u8,
                        caller_base,
                        IntrinsicNameOrigin::ExternalSymbol,
                    )? {
                        state.set_reg(dst, value);
                        return Ok(DispatchResult::Continue);
                    }
                }
                return Err(unresolved_xmod_call(&state.module, func_id));
            }
            return Err(InterpreterError::FunctionNotFound(func_id));
        }
    };
    let bytecode_length = func.bytecode_length;
    let func_name_id = func.name;
    let reg_count = func.register_count;
    let has_intrinsic_marker = func.intrinsic_name.is_some();
    let declared_intrinsic = func.requires_intrinsic_implementation();
    let monomorphic = !func.is_generic && func.type_params.is_empty();

    if trace {
        let func_name: String = state
            .module
            .strings
            .get(func_name_id)
            .map(|s| s.to_string())
            .unwrap_or_default();
        eprintln!(
            "[trace-callG] func_id={} name='{}' descriptor.id={} args.count={} bytecode_length={}",
            func_id.0, func_name, func.id.0, args.count, bytecode_length
        );
    }

    let wrapper = state.module.strings.get(func_name_id).and_then(super::wrapper_runtime::heap_cell_method);
    if let Some(result) = super::wrapper_runtime::try_intercept_wrapper_call(
        state, wrapper,
        args.start.0, args.count, state.reg_base(),
    )? {
        state.set_reg(dst, result);
        return Ok(DispatchResult::Continue);
    }

    // Use the same declaration-owned dispatch as ordinary calls.
    if declared_intrinsic || (bytecode_length == 0 && !has_intrinsic_marker) {
        let caller_base = state.reg_base();
        if let Some(result) = try_dispatch_intrinsic_function(
            state,
            func_id,
            dst,
            args.start,
            args.count,
            caller_base,
        )? {
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
    }

    let body = Body { target: func_id, resume: state.pc(), dst, registers: reg_count, args };
    let key = key.filter(|_| !declared_intrinsic && !has_intrinsic_marker
        && wrapper.is_none() && bytecode_length != 0);
    // A closed static method can be emitted as CallG with no type arguments.
    // Keep CallG resolution and cache identity, but transfer the live values
    // like a plain call. An absent table is distinct from an empty binding.
    if type_args.is_empty() {
        let result = enter_body(state, body)?;
        if let Some(key) = key && monomorphic {
            key.remember(&mut state.direct_calls, body, None);
        }
        return Ok(result);
    }
    if let Some(key) = key && ConcreteArguments::from_witnesses(&type_args).is_some() {
        let shared = match type_args {
            WitnessTable::Shared(table) => table,
            WitnessTable::Owned(table) => table.into(),
        };
        let result = enter_generic_body(state, body, WitnessTable::Shared(shared.clone()))?;
        key.remember(&mut state.direct_calls, body, Some(shared));
        return Ok(result);
    }
    enter_generic_body(state, body, type_args)
}

fn enter_generic_body(
    state: &mut InterpreterState,
    body: Body,
    witnesses: WitnessTable,
) -> InterpreterResult<DispatchResult> {
    let caller_base = state.reg_base();
    let new_base = state.call_stack.push_frame(body.target, body.registers, body.resume, body.dst)?;
    push_function_arguments(state, caller_base, new_base, body.registers, body.args)?;
    state.call_stack.attach_witnesses(witnesses);

    state.record_call();
    Ok(DispatchResult::Continue)
}

/// CallV (0x81) - Virtual dispatch call.
///
/// Performs vtable-based method dispatch on the receiver's runtime type.
/// The vtable_slot encodes protocol index (upper 16 bits) and method index (lower 16 bits).
pub(in super::super) fn handle_call_virtual(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let receiver = read_reg(state)?;
    let vtable_slot = read_operand(state, crate::bytecode::decode_call_target)?;
    let args = read_reg_range(state)?;

    // Get receiver value
    let recv_val = state.get_reg(receiver);

    // Resolve the actual function via vtable dispatch
    let resolved_func_id = resolve_vtable_method(state, recv_val, vtable_slot)?;

    // Get function descriptor
    let func = state
        .module
        .get_function(resolved_func_id)
        .ok_or(InterpreterError::FunctionNotFound(resolved_func_id))?;

    let reg_count = func.register_count;
    enter_method_body(state, resolved_func_id, reg_count, dst, args, Some(recv_val), None)
}

/// Resolves a live heap pointer (either header base or payload+24) to its
/// verified `ObjectHeader.type_id` without unchecked pointer subtraction (T6238).
fn checked_heap_object_type_id(
    state: &InterpreterState,
    ptr: *mut u8,
) -> InterpreterResult<TypeId> {
    use super::super::super::heap::OBJECT_HEADER_SIZE;

    if ptr.is_null() {
        return Err(InterpreterError::NullPointer);
    }
    // Regular VBC heap `Value::from_ptr` points to `ObjectHeader` at offset 0,
    // while `Heap::get_object` takes `data_ptr = header_base + OBJECT_HEADER_SIZE`.
    // Some raw/ThinRef carriers point directly to the data payload. Check both
    // through exact live-object membership before reading any header word.
    let obj = state
        .heap
        .get_object(ptr.wrapping_add(OBJECT_HEADER_SIZE))
        .or_else(|| state.heap.get_object(ptr))
        .ok_or_else(|| InterpreterError::InvalidOperand {
            message: "CallV receiver does not reference a live managed heap object".into(),
        })?;
    Ok(obj.header().type_id)
}

/// Resolves the runtime `TypeId` of a `CallV` receiver carrier with full
/// generation, capability, and live-heap checks (T6238).
fn resolve_virtual_receiver_type_id(
    state: &InterpreterState,
    recv_val: Value,
    depth: u8,
) -> InterpreterResult<TypeId> {
    if depth >= 4 {
        return Err(InterpreterError::InvalidOperand {
            message: "CallV receiver indirection depth exceeded".into(),
        });
    }
    if recv_val.is_type_ref() {
        return Ok(recv_val.as_type_id());
    }
    if recv_val.is_nil() {
        return Err(InterpreterError::NullPointer);
    }
    if recv_val.is_cbgr_regref() {
        let Some(slot) = super::cbgr_helpers::live_register_slot(state, recv_val)? else {
            return Err(InterpreterError::InvalidOperand {
                message: "CallV register reference is not live".into(),
            });
        };
        let target = state.registers.get_absolute(slot);
        return resolve_virtual_receiver_type_id(state, target, depth + 1);
    }
    // IMPORTANT: `is_thin_ref()` and `is_fat_ref()` MUST precede `is_ptr()`
    // because `Value::is_ptr()` matches the shared `TAG_POINTER` family.
    if recv_val.is_thin_ref() {
        let thin_ref = state.heap.thin_ref(recv_val)?;
        if thin_ref.ptr.is_null() {
            return Err(InterpreterError::NullPointer);
        }
        use super::super::super::heap::OBJECT_HEADER_SIZE;
        let obj = state
            .heap
            .get_object(thin_ref.ptr.wrapping_add(OBJECT_HEADER_SIZE))
            .or_else(|| state.heap.get_object(thin_ref.ptr))
            .ok_or_else(|| InterpreterError::InvalidOperand {
                message: "CallV ThinRef receiver does not reference a live managed object".into(),
            })?;
        obj.validate(thin_ref.generation, thin_ref.epoch())?;
        return Ok(obj.header().type_id);
    }
    if recv_val.is_fat_ref() {
        let fat_ref = recv_val.try_as_fat_ref().ok_or_else(|| {
            InterpreterError::InvalidOperand {
                message: "CallV FatRef handle is invalid".into(),
            }
        })?;
        let ptr = fat_ref.thin.ptr;
        if ptr.is_null() {
            return Err(InterpreterError::NullPointer);
        }
        use super::super::super::heap::OBJECT_HEADER_SIZE;
        let obj = state
            .heap
            .get_object(ptr.wrapping_add(OBJECT_HEADER_SIZE))
            .or_else(|| state.heap.get_object(ptr))
            .ok_or_else(|| InterpreterError::InvalidOperand {
                message: "CallV FatRef receiver does not reference a live managed object".into(),
            })?;
        obj.validate(fat_ref.thin.generation, fat_ref.thin.epoch())?;
        return Ok(obj.header().type_id);
    }
    if recv_val.is_generator() {
        return Err(InterpreterError::InvalidOperand {
            message: "CallV receiver cannot be a raw generator handle".into(),
        });
    }
    if recv_val.is_regular_ptr() {
        return checked_heap_object_type_id(state, recv_val.as_ptr::<u8>());
    }
    Ok(get_builtin_type_id(recv_val))
}

/// Resolves a vtable slot to a concrete FunctionId based on the receiver's runtime type.
fn resolve_vtable_method(
    state: &mut InterpreterState,
    recv_val: Value,
    vtable_slot: u32,
) -> InterpreterResult<FunctionId> {
    let (protocol_index, method_index) = crate::instruction::virtual_dispatch_indices(vtable_slot);
    let type_id = resolve_virtual_receiver_type_id(state, recv_val, 0)?;

    // Look up type descriptor
    let type_desc = state
        .module
        .get_type(type_id)
        .ok_or(InterpreterError::InvalidType(type_id))?;

    // Find the protocol implementation
    let protocol_impl = type_desc.protocols.get(protocol_index).ok_or_else(|| {
        InterpreterError::InvalidFieldIndex {
            type_id,
            field: protocol_index as u16,
            num_fields: type_desc.protocols.len() as u16,
        }
    })?;

    // Get the method from the protocol; `u32::MAX` is the empty-slot sentinel.
    let func_id_raw =
        *protocol_impl
            .methods
            .get(method_index)
            .ok_or(InterpreterError::InvalidFieldIndex {
                type_id,
                field: method_index as u16,
                num_fields: protocol_impl.methods.len() as u16,
            })?;
    if func_id_raw == u32::MAX {
        return Err(InterpreterError::InvalidFieldIndex {
            type_id,
            field: method_index as u16,
            num_fields: protocol_impl.methods.len() as u16,
        });
    }

    Ok(state.module.resolved_function_id(func_id_raw))
}

/// Returns the builtin TypeId for a primitive Value.
pub(super) fn get_builtin_type_id(val: Value) -> TypeId {
    if val.is_int() {
        TypeId::INT
    } else if val.is_float() {
        TypeId::FLOAT
    } else if val.is_bool() {
        TypeId::BOOL
    } else if val.is_unit() {
        TypeId::UNIT
    } else if val.is_small_string() {
        TypeId::TEXT
    } else {
        TypeId::PTR
    }
}

/// Call closure: `dst = closure(args...)`
pub(in super::super) fn handle_call_closure(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let closure_reg = read_reg(state)?;
    let args_start = read_reg(state)?;
    let arg_count = read_u8(state)?;
    call_closure(state, dst, closure_reg, args_start, arg_count, None)
}

pub(super) fn call_closure(state: &mut InterpreterState, dst: Reg, closure_reg: Reg, args_start: Reg, arg_count: u8, signature: Option<super::typed_calls::Operand>)
    -> InterpreterResult<DispatchResult>
{
    let frame = state.call_stack.current().ok_or(InterpreterError::StackUnderflow)?;
    let frame_size = frame.reg_count;
    for reg in [dst, closure_reg] {
        if reg.0 >= frame_size {
            return Err(InterpreterError::InvalidRegister { reg, frame_size });
        }
    }
    if arg_count != 0 {
        let last = args_start.0.saturating_add(u16::from(arg_count) - 1);
        if last >= frame_size {
            return Err(InterpreterError::InvalidRegister { reg: Reg(last), frame_size });
        }
    }
    let caller_base = frame.reg_base;
    if caller_base as usize + usize::from(frame_size) != state.registers.top() {
        return Err(InterpreterError::InvalidOperand {
            message: "CallClosure caller frame does not match the active register window".into(),
        });
    }
    let closure_val = state.get_reg(closure_reg);
    let (invocation, site) = match signature {
        Some(operand) => operand.activate(state, closure_val)?,
        None => (verum_common::List::new(), None),
    };

    // Extract function ID and captures from closure object.
    // Closure layout: [ObjectHeader][func_id:u32][capture_count:u32][captures:Value...]
    //
    // **FuncRef fallback (zero-capture path).** When the value
    // passed is a bare `FuncRef` (NaN-boxed function id) rather than
    // a heap-allocated closure, treat it as a zero-capture closure.
    // This is load-bearing for stdlib generics like
    // `retry<T, E, F: fn() -> Result<T, E>>(...)` where the user
    // passes a free function reference: the type allows `F` to be
    // any callable, but the codegen always emits `CallClosure`
    // (because at compile time `F` is a generic type parameter and
    // the closure-vs-funcref distinction is erased).  Without this
    // fallback the runtime over-rejects free-function references
    // with `TypeMismatch: expected closure got non-pointer`.
    let (func_id, capture_count, base_ptr_opt) = if closure_val.is_func_ref() {
        (closure_val.as_func_id(), 0usize, None)
    } else if closure_val.is_regular_ptr()
        && state.heap.contains(closure_val.as_ptr())
    {
        let base_ptr = closure_val.as_ptr::<u8>();
        // SAFETY: exact live heap membership verified above; ObjectHeader is
        // readable at base_ptr.
        let header = unsafe { &*base_ptr.cast::<super::super::super::heap::ObjectHeader>() };
        if header.type_id != TypeId(0xC000) || header.size < 8 || !header.is_valid() {
            return Err(InterpreterError::TypeMismatch {
                expected: "closure",
                got: "non-closure object",
                operation: "call_closure",
            });
        }
        // SAFETY: validated live closure heap object with size >= 8;
        // `closure_header` reads (func_id, capture_count) at the canonical
        // offsets pinned by `verum_common::layout`.
        let (raw_func_id, capture_count_u32) = unsafe {
            super::super::super::heap::closure_header(base_ptr)
        };
        (
            FunctionId(raw_func_id),
            capture_count_u32 as usize,
            Some(base_ptr),
        )
    } else {
        return Err(InterpreterError::TypeMismatch {
            expected: "closure",
            got: if closure_val.is_nil() { "nil" } else { "non-pointer" },
            operation: "call_closure",
        });
    };
    if let Some(site) = site && invocation.is_empty() {
        site.remember(state, func_id, capture_count);
    }
    let func = state
        .module
        .get_function(func_id)
        .ok_or(InterpreterError::FunctionNotFound(func_id))?;

    let func = if func.requires_intrinsic_implementation() {
        func.validate_closure_environment(capture_count)
            .map_err(|message| InterpreterError::InvalidOperand { message: message.into_string() })?;
        if capture_count != 0 {
            return Err(InterpreterError::InvalidBytecode {
                pc: state.pc() as usize,
                message: "an intrinsic declaration cannot receive a captured environment".into(),
            });
        }
        if let Some(result) = try_dispatch_intrinsic_function(
            state, func_id, dst, args_start, arg_count, caller_base,
        )? {
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
        state.module.get_function(func_id)
            .ok_or(InterpreterError::FunctionNotFound(func_id))?
    } else {
        func
    };
    // Intrinsics do not enter a bytecode frame. Any remaining target must
    // fit both its declared parameter list and the actual VM slot layout.
    super::super::check_closure_frame(func, capture_count, usize::from(arg_count))?;
    let reg_count = func.register_count;
    let witnesses = state.closure_invocation_witnesses(closure_val, func_id, &invocation)?;
    let return_pc = state.pc();

    let new_base = state
        .call_stack
        .push_frame(func_id, reg_count, return_pc, dst)?;
    admit_call_registers(state, reg_count)?;
    if !witnesses.is_empty() { state.call_stack.set_generic_witnesses(witnesses); }

    if let Some(base_ptr) = base_ptr_opt {
        for i in 0..capture_count {
            // SAFETY: closure_invocation_witnesses checked the complete capture
            // prefix. Frame growth moves registers only, never the heap object.
            let value = unsafe { super::super::super::heap::closure_captures_ptr(base_ptr, i).read() };
            state.registers.set(new_base, Reg(i as u16), value);
        }
    }

    // Caller slots precede the new frame. Read by index after growth so no
    // borrow or pointer into a potentially relocated register file survives.
    for i in 0..u16::from(arg_count) {
        let src = Reg(args_start.0 + i);
        let dst_reg = Reg(capture_count as u16 + i);
        let val = state.registers.get(caller_base, src);
        state.registers.set(new_base, dst_reg, val);
        propagate_arg(state, caller_base, src, new_base, dst_reg);
    }

    // Jump to function start
    state.set_pc(0);
    Ok(DispatchResult::Continue)
}

/// Tail call: reuses current stack frame
///
/// Format: `[0x5C] [func_id:varint] [args:reg_range]`
pub(in super::super) fn handle_tail_call_op(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    super::super::super::autodiff_record::check_recording_return(state)?;
    let call_pc = state.pc().saturating_sub(1) as usize;
    let func_id = FunctionId(read_operand(state, crate::bytecode::decode_call_target)?);
    let args = read_reg_range(state)?;

    // Get function descriptor
    let func = state
        .module
        .get_function(func_id)
        .ok_or(InterpreterError::FunctionNotFound(func_id))?;

    if let Some(frame) = state.call_stack.current() {
        let caller = state.module.get_function(frame.function)
            .ok_or(InterpreterError::FunctionNotFound(frame.function))?;
        state.module.validate_parameter_call(caller, func)
            .map_err(|message| InterpreterError::InvalidBytecode {
                pc: state.pc() as usize, message: message.into_string(),
            })?;
    }

    // TailCall has no type-argument operand. The old frame's evidence belongs
    // to its old declaration and cannot authorize a different generic target.
    if !func.type_params.is_empty() {
        return Err(InterpreterError::InvalidBytecode {
            pc: state.pc() as usize, message: "generic tail call requires explicit type witnesses".into(),
        });
    }
    let reg_count = func.register_count;
    let intrinsic_stub = func.requires_intrinsic_implementation();
    let current_base = state.reg_base();
    let old_count = state.call_stack.current()
        .ok_or_else(|| InterpreterError::InvalidBytecode {
            pc: call_pc, message: "tail call without a caller frame".into(),
        })?.reg_count;
    if current_base as usize + usize::from(old_count) != state.registers.top()
        || (args.count != 0 && usize::from(args.start.0) + usize::from(args.count) > usize::from(old_count))
    {
        return Err(InterpreterError::InvalidBytecode {
            pc: call_pc, message: "tail call argument range exceeds the caller frame".into(),
        });
    }
    if intrinsic_stub {
        if let Some(result) = try_dispatch_intrinsic_function(
            state, func_id, Reg(0), args.start, args.count, current_base,
        )? {
            return super::super::do_return(state, result);
        }
    }

    if u16::from(args.count) > reg_count {
        return Err(InterpreterError::InvalidBytecode {
            pc: call_pc, message: "tail call arguments do not fit the target frame".into(),
        });
    }
    // Grow before touching bindings, handlers or the continuation. A refusal
    // leaves the current invocation intact. No fallible work follows admission.
    if reg_count > old_count {
        state.registers.try_push_frame(reg_count - old_count).map_err(|depth| {
            InterpreterError::StackOverflow {
                depth, max_depth: crate::interpreter::registers::MAX_SIZE,
            }
        })?;
    }
    propagate_tail_args(state, current_base, args.start, u16::from(args.count));
    state.registers.replace_tail_frame(current_base, old_count, reg_count, args);

    super::exceptions::leave_frame(state, state.call_stack.depth());
    state.call_stack.clear_current_generic_witnesses();

    // Update current frame to new function
    if let Some(frame) = state.call_stack.current_mut() {
        frame.function = func_id;
        // The descriptor pair was checked above. Validate actual
        // reference slots on entry just as for a freshly pushed frame.
        frame.parameter_convention_checked = false;
        frame.pc = 0;
        frame.reg_count = reg_count;
    }

    // Reset PC to start of new function (also in frame)
    state.set_pc(0);

    Ok(DispatchResult::Continue)
}

/// Create closure: `dst = closure(fn_id, captures...)`
/// Encoding: opcode + dst:reg + func_id:varint + captures:reg_vec
pub(in super::super) fn handle_new_closure(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    create_closure(state, false, false)
}

pub(in super::super) fn handle_new_closure_typed(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    create_closure(state, true, false)
}

pub(in super::super) fn handle_new_closure_witnessed(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    create_closure(state, true, true)
}

fn create_closure(
    state: &mut InterpreterState,
    typed: bool,
    witnessed: bool,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let func_id = read_operand(state, crate::bytecode::decode_call_target)?;
    let capture_count = read_varint(state)?;
    if capture_count > u16::MAX as u64 {
        return Err(InterpreterError::Panic { message: "excessive closure capture count".into() });
    }
    let capture_count = capture_count as usize;
    let mut capture_regs = Vec::with_capacity(capture_count.min(16));
    for _ in 0..capture_count {
        let reg=read_reg(state)?;
        super::super::super::autodiff_record::reject_hessian_store(state,reg);
        capture_regs.push(reg);
    }

    let flags = if witnessed { read_u8(state)? } else { u8::from(typed) };
    if flags > 3 {
        return Err(InterpreterError::Panic { message: "invalid closure capture declaration flags".into() });
    }
    let typed = flags & 1 != 0;
    let owns_captures = flags & 2 != 0;
    let types = if typed {
        let count = read_varint(state)?;
        if count > u16::MAX as u64 {
            return Err(InterpreterError::Panic { message: "excessive closure capture type count".into() });
        }
        let mut types = Vec::with_capacity((count as usize).min(16));
        for _ in 0..count {
            types.push(match super::bytecode_io::read_u8(state)? {
                0 => None,
                1 => Some(super::bytecode_io::read_type_ref(state)?),
                _ => return Err(InterpreterError::Panic { message: "invalid closure capture type presence".into() }),
            });
        }
        Some(types)
    } else { None };
    let mut lexical_payload = Vec::new();
    let mut lexical_types = verum_common::List::new();
    if witnessed {
        let count = read_varint(state)?;
        if count > u16::MAX as u64 {
            return Err(InterpreterError::Panic { message: "excessive closure lexical type count".into() });
        }
        lexical_payload.extend_from_slice(&(count as u16).to_le_bytes());
        for _ in 0..count {
            let ty = super::bytecode_io::read_type_ref(state)?;
            let ty = state.resolve_generic_witness(&ty)?;
            if !crate::mono::is_concrete_type(&ty) {
                return Err(InterpreterError::Panic { message: "unresolved closure lexical witness".into() });
            }
            crate::bytecode::encode_type_ref(&ty, &mut lexical_payload);
            lexical_types.push(ty);
        }
    }
    let resolved_types = types.as_ref().map(|types| types.iter()
        .map(|ty| ty.as_ref().map(|ty| state.resolve_generic_witness(ty)).transpose())
        .collect::<InterpreterResult<Vec<_>>>()).transpose()?;
    state.module.validate_closure_captures(resolved_types.as_deref(), capture_count,
        |ty| ty.clone())
        .map_err(|message| InterpreterError::Panic { message })?;
    // Formation admits the environment, just as LoadFn forms a reference
    // without executing its target. Resolve available names now, but require
    // an executable body only at invocation; declaration-only dependencies
    // can otherwise make an unused callable abort module initialization.
    let func_id = state.module.resolve_band_id(func_id).unwrap_or(FunctionId(func_id));
    if let Some(declaration) = state.module.get_function(func_id) {
        declaration.validate_closure_environment(capture_count)
            .map_err(|message| InterpreterError::InvalidOperand { message: message.into_string() })?;
    }
    let func_id = func_id.0;
    let capture_types = resolved_types.unwrap_or_default().into_iter()
        .collect::<Option<verum_common::List<_>>>()
        .ok_or_else(|| InterpreterError::InvalidBytecode {
            pc: state.pc() as usize, message: "validated callable lost its capture declarations".into(),
        })?;
    let mut captures = verum_common::List::new();
    captures.try_reserve_exact(capture_count).map_err(|_| InterpreterError::InvalidOperand {
        message: "cannot allocate closure formation workspace".into(),
    })?;
    for register in &capture_regs { captures.push(state.get_reg(*register)); }

    // Allocate closure object on heap.
    // Layout: [ObjectHeader][func_id:u32][capture_count:u32][captures:Value...]
    // Header offsets and writer routed through canonical helpers in
    // `verum_vbc::interpreter::heap` (see `closure_header` /
    // `closure_captures_ptr_mut` / `write_closure_data_header`).
    let prefix_size = 8 + capture_count * std::mem::size_of::<Value>();
    let data_size = prefix_size + lexical_payload.len();
    let type_id = TypeId(0xC000); // Closure type ID

    let obj = state.heap.alloc_with_init(type_id, data_size, |data| {
        data[prefix_size..].copy_from_slice(&lexical_payload);
        // SAFETY: data section is exactly `data_size` bytes; helper
        // writes the leading 8 (func_id + capture_count header).
        unsafe {
            super::super::super::heap::write_closure_data_header(
                data.as_mut_ptr(),
                func_id,
                capture_count as u32,
            )
        };
    })?;
    state.record_allocation();

    if owns_captures {
        captures = match super::copy_typed::copy_captures(state, &captures, &capture_types) {
            Ok(captures) => captures,
            Err(error) => {
                // SAFETY: no capture was published; the transaction rolled back
                // its allocations and retains. This is the fresh empty carrier.
                unsafe { state.heap.free(obj); }
                return Err(error);
            }
        };
    }

    // Write captured values via the canonical helper.
    let base_ptr = obj.as_ptr() as *mut u8;
    for (i, val) in captures.iter().copied().enumerate() {
        // SAFETY: i < capture_count, base_ptr is a freshly allocated
        // closure with `capture_count` slots after the header.
        unsafe {
            std::ptr::write(
                super::super::super::heap::closure_captures_ptr_mut(base_ptr, i),
                val,
            );
        }
    }

    state.heap.record_callable(&obj, FunctionId(func_id), capture_types, lexical_types, owns_captures);
    let closure_val = Value::from_ptr(base_ptr);
    state.set_reg(dst, closure_val);
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Intrinsic Function Interception for External/Library Calls
// ============================================================================

/// Attempts to dispatch a function call as an intrinsic by looking up the
/// function's name in the module string table. This handles external functions
/// declared with @intrinsic("llvm.xxx") that have no bytecode body
/// (bytecode_length == 0).
///
/// Returns `Ok(Some(result))` if the intrinsic was handled, `Ok(None)` if not
/// recognized (caller should fall through to normal call path).
///
/// Covers:
/// - F64/F32 math functions (sqrt, sin, cos, tan, exp, log, pow, etc.)
/// - Rounding functions (floor, ceil, round, trunc)
/// - Special float ops (abs, copysign, fma, hypot, cbrt)
/// - Float classification (is_nan, is_inf, is_finite)
/// - Saturating arithmetic (saturating_add/sub/mul)
/// - Platform intrinsics (num_cpus, abort, cbgr_advance_epoch)
/// - Execution-tier introspection (tier_promote, get_tier)
fn try_dispatch_intrinsic_function(
    state: &mut InterpreterState,
    func_id: FunctionId,
    dst: Reg,
    args_start: Reg,
    arg_count: u8,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let descriptor = state
        .module
        .get_function(func_id)
        .ok_or(InterpreterError::FunctionNotFound(func_id))?;
    let declaration_id = descriptor.name;
    let intrinsic_name = descriptor.intrinsic_name;
    let declared_arity = descriptor.params.len();
    // The attribute, not the source function's spelling, owns intrinsic identity.
    let identity = intrinsic_name.unwrap_or(descriptor.name);
    let name: String = state
        .module
        .strings
        .get(identity)
        .unwrap_or("<invalid intrinsic name>")
        .into();
    if intrinsic_name.is_some() {
        if declared_arity != usize::from(arg_count) {
            return Err(InterpreterError::InvalidBytecode {
                pc: state.pc() as usize,
                message: format!(
                    "intrinsic '{name}' declaration expects {declared_arity} arguments, call provides {arg_count}"
                ),
            });
        }
        if let Some(info) = crate::intrinsics::lookup_intrinsic(&name) {
            let intrinsic = info.intrinsic;
            if declared_arity != usize::from(intrinsic.param_count) {
                return Err(InterpreterError::InvalidBytecode {
                    pc: state.pc() as usize,
                    message: format!(
                        "intrinsic '{name}' contract expects {} arguments, declaration provides {declared_arity}",
                        intrinsic.param_count
                    ),
                });
            }
            if let Some(message) = intrinsic.opcode_declaration_error(&state.module, descriptor) {
                return Err(InterpreterError::InvalidBytecode {
                    pc: state.pc() as usize, message: message.into_string(),
                });
            }
            if let crate::intrinsics::registry::CodegenStrategy::InlineSequence(sequence) = intrinsic.strategy
                && let Some(op) = sequence.byte_span_opcode()
            {
                // Only an explicitly bodyless integer-address declaration
                // reaches this path. Source bodies execute their own code.
                if !super::byte_span::accepts_declaration(descriptor) {
                    return Err(InterpreterError::InvalidBytecode {
                        pc: state.pc() as usize,
                        message: format!("{name} requires (Int, Int, Int) -> Int"),
                    });
                }
                let args = [0, 1, 2].map(|index| state.registers.get(caller_base, Reg(args_start.0 + index)));
                return super::byte_span::execute(state, op, args).map(Some);
            }
            if let crate::intrinsics::registry::CodegenStrategy::InlineSequence(sequence) = intrinsic.strategy
                && let Some(operation) = sequence.raw_word_opcode()
            {
                let address = state.registers.get(caller_base, args_start);
                let operand = (arg_count == 2).then(|| state.registers.get(caller_base, Reg(args_start.0 + 1)));
                return super::mem_extended::raw_word_access(state, operation.to_byte(), address, operand)
                    .map(Some);
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::CharGeneralCategory))
            {
                let arg = state.registers.get(caller_base, args_start);
                return super::char_extended::general_category(arg, state.pc() as usize).map(Some);
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::TextAppendReserved))
            {
                let destination = state.registers.get(caller_base, args_start);
                let source = state.registers.get(caller_base, Reg(args_start.0 + 1));
                super::text_storage::append_reserved(state, destination, source)?;
                return Ok(Some(Value::unit()));
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::TextSliceChecked))
            {
                let text = state.registers.get(caller_base, args_start);
                let start = state.registers.get(caller_base, Reg(args_start.0 + 1));
                let end = state.registers.get(caller_base, Reg(args_start.0 + 2));
                return super::text_storage::slice_checked(state, text, start, end).map(Some);
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::TextHasPrefix))
            {
                let text = state.registers.get(caller_base, args_start);
                let prefix = state.registers.get(caller_base, Reg(args_start.0 + 1));
                return super::text_storage::has_prefix(state, text, prefix)
                    .map(|matched| Some(Value::from_bool(matched)));
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::TextHasSuffix))
            {
                let text = state.registers.get(caller_base, args_start);
                let suffix = state.registers.get(caller_base, Reg(args_start.0 + 1));
                return super::text_storage::has_suffix(state, text, suffix)
                    .map(|matched| Some(Value::from_bool(matched)));
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::TextTrimChecked))
            {
                let text = state.registers.get(caller_base, args_start);
                let mode = state.registers.get(caller_base, Reg(args_start.0 + 1));
                return super::text_storage::trim_checked(state, text, mode).map(Some);
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::TextSplitChecked))
            {
                let text = state.registers.get(caller_base, args_start);
                let sep = state.registers.get(caller_base, Reg(args_start.0 + 1));
                return super::text_storage::split_checked(state, text, sep).map(Some);
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::TextFxHash))
            {
                let text = state.registers.get(caller_base, args_start);
                let hash = super::text_storage::fxhash_checked(state, text)?;
                return state.word_value(hash).map(Some);
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::TextEqChecked))
            {
                let lhs = state.registers.get(caller_base, args_start);
                let rhs = state.registers.get(caller_base, Reg(args_start.0 + 1));
                let matched = super::text_storage::eq_checked(state, lhs, rhs)?;
                return Ok(Some(Value::from_bool(matched)));
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::TextCmpChecked))
            {
                let lhs = state.registers.get(caller_base, args_start);
                let rhs = state.registers.get(caller_base, Reg(args_start.0 + 1));
                let ord = super::text_storage::cmp_checked(state, lhs, rhs)?;
                return Ok(Some(Value::from_i64(ord)));
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::BytesFindByte))
            {
                let haystack = state.registers.get(caller_base, args_start);
                let start = state.registers.get(caller_base, Reg(args_start.0 + 1));
                let len = state.registers.get(caller_base, Reg(args_start.0 + 2));
                let needle = state.registers.get(caller_base, Reg(args_start.0 + 3));
                let index = super::byte_ops::eval_find_byte(state, haystack, start, len, needle)?;
                return Ok(Some(Value::try_from_i64(index)?));
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::BytesCmp))
            {
                let lhs = state.registers.get(caller_base, args_start);
                let lhs_start = state.registers.get(caller_base, Reg(args_start.0 + 1));
                let lhs_len = state.registers.get(caller_base, Reg(args_start.0 + 2));
                let rhs = state.registers.get(caller_base, Reg(args_start.0 + 3));
                let rhs_start = state.registers.get(caller_base, Reg(args_start.0 + 4));
                let rhs_len = state.registers.get(caller_base, Reg(args_start.0 + 5));
                let ord = super::byte_ops::eval_cmp(
                    state, lhs, lhs_start, lhs_len, rhs, rhs_start, rhs_len,
                )?;
                return Ok(Some(Value::try_from_i64(ord)?));
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::InlineSequence(
                crate::intrinsics::registry::InlineSequenceId::TextTryZeroOwned))
            {
                let receiver = state.registers.get(caller_base, args_start);
                return super::text_storage::try_zero_owned(state, receiver)
                    .map(|erased| Some(Value::from_bool(erased)));
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::Rdtscp) {
                return super::time_extended::rdtscp(state).map(Some);
            }
            if let crate::intrinsics::registry::CodegenStrategy::LinuxSignal(op) = intrinsic.strategy {
                let arg = state.registers.get(caller_base, args_start);
                return state.execute_signal_watch(op, arg).map(Some);
            }
            if matches!(intrinsic.strategy, crate::intrinsics::registry::CodegenStrategy::CallableEnvironmentQuery) {
                if !crate::intrinsics::registry::accepts_callable_environment_query(descriptor) {
                    return Err(InterpreterError::InvalidBytecode { pc: state.pc() as usize,
                        message: format!("intrinsic '{name}' requires an immutable borrow of a synchronous function and a Bool result") });
                }
                let argument = state.registers.get(caller_base, args_start);
                let function = super::cbgr_helpers::read_live_reference(state, argument)?;
                let (_, captures) = super::super::synchronous_callable(state, function)?;
                return Ok(Some(Value::from_bool(captures == 0)));
            }
            if let crate::intrinsics::registry::CodegenStrategy::BlockingPool(op) = intrinsic.strategy {
                if !op.accepts_declaration(descriptor) {
                    return Err(InterpreterError::InvalidBytecode { pc: state.pc() as usize,
                        message: format!("intrinsic '{name}' has an incompatible worker pool signature") });
                }
                return execute_pool_operation(state, op, caller_base, args_start).map(Some);
            }
            if let Some((scope, operand)) =
                crate::interpreter::permission::intrinsic_permission_request(intrinsic).map_err(
                    |message| InterpreterError::InvalidBytecode {
                        pc: state.pc() as usize,
                        message: message.into_string(),
                    },
                )?
            {
                if operand >= usize::from(arg_count) {
                    return Err(InterpreterError::InvalidBytecode {
                        pc: state.pc() as usize,
                        message: format!("intrinsic '{name}' is missing its permission target"),
                    });
                }
                let target = state
                    .registers
                    .get(caller_base, Reg(args_start.0 + operand as u16));
                let target =
                    target
                        .try_as_i64()
                        .ok_or_else(|| InterpreterError::InvalidBytecode {
                            pc: state.pc() as usize,
                            message: format!(
                                "intrinsic '{name}' permission target must be an integer"
                            ),
                        })?;
                crate::interpreter::permission::assert_permission(state, scope, target as u64)?;
            }
        }
    }
    let result = try_dispatch_intrinsic_named(
        state,
        name,
        dst,
        args_start,
        arg_count,
        caller_base,
        if intrinsic_name.is_some() {
            IntrinsicNameOrigin::DeclaredIdentity
        } else {
            IntrinsicNameOrigin::ExternalSymbol
        },
    )?;
    if result.is_none() && intrinsic_name.is_some() {
        return Err(InterpreterError::UnsupportedIntrinsic {
            declaration: state
                .module
                .strings
                .get(declaration_id)
                .unwrap_or("<invalid declaration name>")
                .into(),
            intrinsic: state
                .module
                .strings
                .get(identity)
                .unwrap_or("<invalid intrinsic name>")
                .into(),
        });
    }
    Ok(result)
}

/// Pool calls are reached only after the descriptor's exact identity and ABI
/// have been checked, on both direct and first-class invocation paths.
fn execute_pool_operation(
    state: &mut InterpreterState,
    op: crate::intrinsics::registry::PoolOperation,
    caller_base: u32,
    args: Reg,
) -> InterpreterResult<Value> {
    use crate::intrinsics::registry::PoolOperation;
    let operand = |state: &InterpreterState, index| state.registers.get(caller_base, Reg(args.0 + index));
    let integer = |value: Value| value.try_as_i64().ok_or(InterpreterError::TypeMismatch {
        expected: "Int", got: "non-integer", operation: "blocking worker pool",
    });
    match op {
        PoolOperation::Create => {
            if !(1..=PoolOperation::MAX_WORKERS).contains(&integer(operand(state, 0))?) {
                return Err(InterpreterError::Panic { message: "invalid blocking worker count".into() });
            }
            state.blocking_pools.create().map(Value::from_i64)
        }
        PoolOperation::Destroy => {
            state.blocking_pools.destroy(integer(operand(state, 0))?)?;
            Ok(Value::unit())
        }
        PoolOperation::Await => state.blocking_pools.take(integer(operand(state, 0))?).map(Value::from_i64),
        PoolOperation::PollWorkers => {
            // A worker already owns the scheduler turn. The host can run the
            // oldest ready task, including a sibling that a worker awaits.
            if state.executing_task.is_none() && state.blocking_pools.has_dispatched()
                && let Some(next) = state.tasks.steal_ready()
                && let Err(error @ InterpreterError::InstructionLimitExceeded { .. }) =
                    super::super::task_turn::run_one_turn(state, next)
            {
                return Err(error);
            }
            state.blocking_pools.check_dispatch()?;
            Ok(Value::unit())
        }
        PoolOperation::Submit | PoolOperation::GlobalSubmit | PoolOperation::Dispatch | PoolOperation::GlobalDispatch | PoolOperation::GlobalDispatchAsync => {
            let index = if op.is_global_submission() { 0 } else {
                state.blocking_pools.require(integer(operand(state, 0))?)?;
                1
            };
            let function = operand(state, index);
            let (entry, captures) = super::super::synchronous_callable(state, function)?;
            if captures != 0 {
                return Err(InterpreterError::Panic {
                    message: PoolOperation::CAPTURE_REFUSAL.into(),
                });
            }
            let argument = operand(state, index + 1);
            integer(argument)?;
            if matches!(op, PoolOperation::GlobalDispatch | PoolOperation::GlobalDispatchAsync) {
                // The queue stores a function id and loses the callable carrier.
                // Check the exact closure contract before publishing the task.
                let descriptor = state.module.get_function(entry)
                    .ok_or(InterpreterError::FunctionNotFound(entry))?;
                super::super::check_closure_frame(descriptor, captures, 1)?;
                let witnesses = state.closure_generic_witnesses(function, entry)?;
                let call = crate::interpreter::state::SpawnCall { witnesses, ..Default::default() };
                let task = state.tasks.spawn_function(entry, vec![argument], Vec::new(), call);
                state.blocking_pools.dispatch(task);
                // A synchronous global entry gets its first turn during host
                // submission. The async submitter receives its handle first.
                if op == PoolOperation::GlobalDispatch && state.executing_task.is_none() {
                    let first = state.tasks.next_ready().expect("newly queued pool callback");
                    debug_assert_eq!(first, task);
                    super::super::task_turn::run_one_turn(state, first)?;
                    state.blocking_pools.check_dispatch()?;
                }
                return Ok(Value::unit());
            }
            let result = super::super::call_closure_sync(state, function, &[argument])?;
            if op.is_dispatch() {
                return if result.is_unit() {
                    Ok(result)
                } else {
                    Err(InterpreterError::TypeMismatch {
                        expected: "Unit", got: "non-unit", operation: "blocking pool dispatch callback",
                    })
                };
            }
            let result = integer(result)?;
            let receipt = state.blocking_pools.complete(result)?;
            if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TracePool) {
                eprintln!("[pool] {op:?} completed task {receipt} with {result}");
            }
            Ok(Value::from_i64(receipt))
        }
    }
}

/// Attribute identities and unresolved external symbol spellings have
/// different resolution rules; qualification cannot create intrinsic identity.
#[derive(Clone, Copy, PartialEq, Eq)]
enum IntrinsicNameOrigin {
    DeclaredIdentity,
    ExternalSymbol,
}

/// Dispatch an exact declared identity or a legacy external-symbol reference.
fn try_dispatch_intrinsic_named(
    state: &mut InterpreterState,
    func_name: String,
    _dst: Reg,
    args_start: Reg,
    arg_count: u8,
    caller_base: u32,
    origin: IntrinsicNameOrigin,
) -> InterpreterResult<Option<Value>> {

    // Helper closures to read argument values from the caller's frame
    let get_arg = |state: &InterpreterState, idx: u8| -> Value {
        if idx < arg_count {
            state
                .registers
                .get(caller_base, Reg(args_start.0 + idx as u16))
        } else {
            Value::from_i64(0)
        }
    };

    let get_f64_arg = |state: &InterpreterState, idx: u8| -> f64 { get_arg(state, idx).as_f64() };

    let get_i64_arg = |state: &InterpreterState, idx: u8| -> i64 { get_arg(state, idx).as_i64() };

    // Declared identities permit only exact operations and aliases recorded in
    // the intrinsic registry. Historical external-symbol qualification is a
    // separate compatibility route; it cannot authorize an attribute identity.
    let normalized: String = if origin == IntrinsicNameOrigin::DeclaredIdentity {
        crate::intrinsics::lookup_intrinsic(&func_name)
            .map(|info| info.intrinsic.name.to_owned())
            .unwrap_or_else(|| func_name.clone())
    } else if func_name.starts_with("llvm.") {
        func_name.clone()
    } else if let Some(idx) = func_name.rfind('.') {
        func_name[idx + 1..].to_string()
    } else {
        func_name.clone()
    };
    let name = normalized.as_str();

    // Match against known intrinsic function names.
    // We check both qualified names (e.g., "llvm.sqrt.f64") and bare names
    // (e.g., "sqrt", "sqrt_f64") to handle all codegen paths.
    // ENV-IMPL-TRIO-1 (#55): the env `@intrinsic` trio bottoms out
    // HERE (intrinsic-stub bodies route through this by-name dispatch,
    // not the CallG intercept chain — the qualifier-gated high-level
    // env_runtime intercepts never see bare-resolved user calls).
    // Bridge to the shared env_runtime arms.
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceEnvstub) && func_name.contains("env") {
        eprintln!("[envstub] by-name dispatch sees func_name={} bare={}", func_name, name);
    }
    if matches!(name, "get_env_impl" | "set_env_impl" | "unset_env_impl") {
        if let Some(v) = super::env_runtime::try_intercept_env_runtime(
            state,
            name,
            args_start.0,
            arg_count,
            caller_base,
        )? {
            return Ok(Some(v));
        }
    }
    let result = match name {
        // ================================================================
        // F64 Square Root
        // ================================================================
        "sqrt" | "sqrt_f64" | "llvm.sqrt.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.sqrt())))
        }
        "sqrt_f32" | "llvm.sqrt.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.sqrt() as f64)))
        }

        // ================================================================
        // F64 Trigonometric
        // ================================================================
        "sin" | "sin_f64" | "llvm.sin.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.sin())))
        }
        "cos" | "cos_f64" | "llvm.cos.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.cos())))
        }
        "tan" | "tan_f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.tan())))
        }
        "asin" | "asin_f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.asin())))
        }
        "acos" | "acos_f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.acos())))
        }
        "atan" | "atan_f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.atan())))
        }
        "atan2" | "atan2_f64" => {
            let y = get_f64_arg(state, 0);
            let x = get_f64_arg(state, 1);
            Ok(Some(Value::from_f64(y.atan2(x))))
        }

        // ================================================================
        // F32 Trigonometric
        // ================================================================
        "sin_f32" | "llvm.sin.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.sin() as f64)))
        }
        "cos_f32" | "llvm.cos.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.cos() as f64)))
        }
        "tan_f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.tan() as f64)))
        }
        "asin_f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.asin() as f64)))
        }
        "acos_f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.acos() as f64)))
        }
        "atan_f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.atan() as f64)))
        }
        "atan2_f32" => {
            let y = get_f64_arg(state, 0) as f32;
            let x = get_f64_arg(state, 1) as f32;
            Ok(Some(Value::from_f64(y.atan2(x) as f64)))
        }

        // ================================================================
        // F64 Hyperbolic
        // ================================================================
        "sinh" | "sinh_f64" | "llvm.sinh.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.sinh())))
        }
        "cosh" | "cosh_f64" | "llvm.cosh.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.cosh())))
        }
        "tanh" | "tanh_f64" | "llvm.tanh.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.tanh())))
        }
        "asinh" | "asinh_f64" | "llvm.asinh.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.asinh())))
        }
        "acosh" | "acosh_f64" | "llvm.acosh.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.acosh())))
        }
        "atanh" | "atanh_f64" | "llvm.atanh.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.atanh())))
        }

        // ================================================================
        // F32 Hyperbolic
        // ================================================================
        "sinh_f32" | "llvm.sinh.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.sinh() as f64)))
        }
        "cosh_f32" | "llvm.cosh.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.cosh() as f64)))
        }
        "tanh_f32" | "llvm.tanh.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.tanh() as f64)))
        }

        // ================================================================
        // F64 Exponential / Logarithmic
        // ================================================================
        "exp" | "exp_f64" | "llvm.exp.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.exp())))
        }
        "exp2" | "exp2_f64" | "llvm.exp2.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.exp2())))
        }
        "expm1" | "expm1_f64" | "llvm.expm1.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.exp_m1())))
        }
        "log" | "log_f64" | "llvm.log.f64" | "ln" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.ln())))
        }
        "log2" | "log2_f64" | "llvm.log2.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.log2())))
        }
        "log10" | "log10_f64" | "llvm.log10.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.log10())))
        }
        "log1p" | "log1p_f64" | "llvm.log1p.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.ln_1p())))
        }
        "pow" | "pow_f64" | "llvm.pow.f64" => {
            let base = get_f64_arg(state, 0);
            let exp = get_f64_arg(state, 1);
            Ok(Some(Value::from_f64(base.powf(exp))))
        }
        "powi" | "powi_f64" | "llvm.powi.f64" | "llvm.powi.f64.i32" => {
            let base = get_f64_arg(state, 0);
            let exp = get_i64_arg(state, 1) as i32;
            Ok(Some(Value::from_f64(base.powi(exp))))
        }

        // ================================================================
        // F32 Exponential / Logarithmic
        // ================================================================
        "exp_f32" | "llvm.exp.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.exp() as f64)))
        }
        "exp2_f32" | "llvm.exp2.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.exp2() as f64)))
        }
        "expm1_f32" | "llvm.expm1.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.exp_m1() as f64)))
        }
        "log_f32" | "llvm.log.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.ln() as f64)))
        }
        "log2_f32" | "llvm.log2.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.log2() as f64)))
        }
        "log10_f32" | "llvm.log10.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.log10() as f64)))
        }
        "log1p_f32" | "llvm.log1p.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.ln_1p() as f64)))
        }
        "pow_f32" | "llvm.pow.f32" => {
            let base = get_f64_arg(state, 0) as f32;
            let exp = get_f64_arg(state, 1) as f32;
            Ok(Some(Value::from_f64(base.powf(exp) as f64)))
        }
        "powi_f32" | "llvm.powi.f32" | "llvm.powi.f32.i32" => {
            let base = get_f64_arg(state, 0) as f32;
            let exp = get_i64_arg(state, 1) as i32;
            Ok(Some(Value::from_f64(base.powi(exp) as f64)))
        }

        // ================================================================
        // F64 Root / Power
        // ================================================================
        "cbrt" | "cbrt_f64" | "llvm.cbrt.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.cbrt())))
        }
        "hypot" | "hypot_f64" | "llvm.hypot.f64" => {
            let x = get_f64_arg(state, 0);
            let y = get_f64_arg(state, 1);
            Ok(Some(Value::from_f64(x.hypot(y))))
        }

        // ================================================================
        // F32 Root / Power
        // ================================================================
        "cbrt_f32" | "llvm.cbrt.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.cbrt() as f64)))
        }
        "hypot_f32" | "llvm.hypot.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            let y = get_f64_arg(state, 1) as f32;
            Ok(Some(Value::from_f64(x.hypot(y) as f64)))
        }

        // ================================================================
        // F64 Rounding
        // ================================================================
        "floor" | "floor_f64" | "llvm.floor.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.floor())))
        }
        "ceil" | "ceil_f64" | "llvm.ceil.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.ceil())))
        }
        "round" | "round_f64" | "llvm.round.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.round())))
        }
        "trunc" | "trunc_f64" | "llvm.trunc.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.trunc())))
        }
        "rint" | "rint_f64" | "llvm.rint.f64" => {
            let x = get_f64_arg(state, 0);
            // IEEE 754 round-to-nearest-even
            Ok(Some(Value::from_f64(x.round_ties_even())))
        }

        // ================================================================
        // F32 Rounding
        // ================================================================
        "floor_f32" | "llvm.floor.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.floor() as f64)))
        }
        "ceil_f32" | "llvm.ceil.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.ceil() as f64)))
        }
        "round_f32" | "llvm.round.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.round() as f64)))
        }
        "trunc_f32" | "llvm.trunc.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.trunc() as f64)))
        }

        // ================================================================
        // F64 Special
        // ================================================================
        "abs" | "abs_f64" | "fabs" | "llvm.fabs.f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.abs())))
        }
        "copysign" | "copysign_f64" | "llvm.copysign.f64" => {
            let mag = get_f64_arg(state, 0);
            let sign = get_f64_arg(state, 1);
            Ok(Some(Value::from_f64(mag.copysign(sign))))
        }
        "fma" | "fma_f64" | "llvm.fma.f64" => {
            let a = get_f64_arg(state, 0);
            let b = get_f64_arg(state, 1);
            let c = get_f64_arg(state, 2);
            Ok(Some(Value::from_f64(a.mul_add(b, c))))
        }
        "minnum" | "minnum_f64" | "llvm.minnum.f64" => {
            let x = get_f64_arg(state, 0);
            let y = get_f64_arg(state, 1);
            Ok(Some(Value::from_f64(x.min(y))))
        }
        "maxnum" | "maxnum_f64" | "llvm.maxnum.f64" => {
            let x = get_f64_arg(state, 0);
            let y = get_f64_arg(state, 1);
            Ok(Some(Value::from_f64(x.max(y))))
        }

        // ================================================================
        // F32 Special
        // ================================================================
        "abs_f32" | "llvm.fabs.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_f64(x.abs() as f64)))
        }
        "copysign_f32" | "llvm.copysign.f32" => {
            let mag = get_f64_arg(state, 0) as f32;
            let sign = get_f64_arg(state, 1) as f32;
            Ok(Some(Value::from_f64(mag.copysign(sign) as f64)))
        }
        "fma_f32" | "llvm.fma.f32" => {
            let a = get_f64_arg(state, 0) as f32;
            let b = get_f64_arg(state, 1) as f32;
            let c = get_f64_arg(state, 2) as f32;
            Ok(Some(Value::from_f64(a.mul_add(b, c) as f64)))
        }
        "minnum_f32" | "llvm.minnum.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            let y = get_f64_arg(state, 1) as f32;
            Ok(Some(Value::from_f64(x.min(y) as f64)))
        }
        "maxnum_f32" | "llvm.maxnum.f32" => {
            let x = get_f64_arg(state, 0) as f32;
            let y = get_f64_arg(state, 1) as f32;
            Ok(Some(Value::from_f64(x.max(y) as f64)))
        }

        // ================================================================
        // Float Classification
        // ================================================================
        "is_nan" | "is_nan_f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_bool(x.is_nan())))
        }
        "is_inf" | "is_infinite" | "is_infinite_f64" | "is_inf_f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_bool(x.is_infinite())))
        }
        "is_finite" | "is_finite_f64" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_bool(x.is_finite())))
        }
        "is_nan_f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_bool(x.is_nan())))
        }
        "is_infinite_f32" | "is_inf_f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_bool(x.is_infinite())))
        }
        "is_finite_f32" => {
            let x = get_f64_arg(state, 0) as f32;
            Ok(Some(Value::from_bool(x.is_finite())))
        }

        // ================================================================
        // Saturating Arithmetic
        // ================================================================
        "verum_saturating_add"
        | "verum_saturating_add_i64"
        | "verum_saturating_add_i128"
        | "saturating_add" => {
            let a = get_i64_arg(state, 0);
            let b = get_i64_arg(state, 1);
            Ok(Some(Value::from_i64(a.saturating_add(b))))
        }
        "verum_saturating_sub"
        | "verum_saturating_sub_i64"
        | "verum_saturating_sub_i128"
        | "saturating_sub" => {
            let a = get_i64_arg(state, 0);
            let b = get_i64_arg(state, 1);
            Ok(Some(Value::from_i64(a.saturating_sub(b))))
        }
        "verum_saturating_mul"
        | "verum_saturating_mul_i64"
        | "verum_saturating_mul_i128"
        | "saturating_mul" => {
            let a = get_i64_arg(state, 0);
            let b = get_i64_arg(state, 1);
            Ok(Some(Value::from_i64(a.saturating_mul(b))))
        }

        // ================================================================
        // Platform Intrinsics
        // ================================================================
        "verum_num_cpus" | "num_cpus" => {
            let cpus = std::thread::available_parallelism()
                .map(|n| n.get() as i64)
                .map_err(|error| InterpreterError::Panic {
                    message: format!("Unable to determine available processor count: {error}"),
                })?;
            Ok(Some(Value::from_i64(cpus)))
        }
        "abort" | "verum_abort" => Err(InterpreterError::Panic {
            message: "abort() called".to_string(),
        }),

        // ================================================================
        // Tier / Async Stubs (no-ops in interpreter)
        // ================================================================
        "verum_tier_promote" | "tier_promote" => {
            // No-op: JIT promotion not available in interpreter
            Ok(Some(Value::unit()))
        }
        "verum_get_tier" | "get_tier" => {
            // Interpreter is always tier 0
            Ok(Some(Value::from_i64(0)))
        }
        "is_interpreted" => Ok(Some(Value::from_bool(true))),
        "verum_supervisor_set_parent" | "supervisor_set_parent" => {
            // No-op: supervisor hierarchy not available
            Ok(Some(Value::unit()))
        }
        "verum_middleware_chain_empty" | "middleware_chain_empty" => {
            // Return unit as empty chain
            Ok(Some(Value::unit()))
        }

        // ================================================================
        // Type conversion intrinsics
        // ================================================================
        "int_to_float" | "sitofp" | "uitofp" => {
            let x = get_i64_arg(state, 0);
            Ok(Some(Value::from_f64(x as f64)))
        }
        "float_to_int" | "fptosi" | "fptoui" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_i64(x as i64)))
        }

        // ================================================================
        // Runtime Intrinsics — Real implementations for interpreter
        // These mirror the AOT C runtime functions, using Rust std.
        // ================================================================

        // --- File I/O (Tier-0: real std::fs-backed implementations) ---
        //
        // Pre-fix these were stubs returning -1 / 0 / nil, leaving the
        // entire `core.sys.file_ops` stack inert under `--interp`.
        // Real implementations route through `state.open_files` (the
        // synthetic-fd table) so user code observes the same
        // open/read/write/close lifecycle as the AOT path.
        //
        // POSIX O_* flag mapping (matches `core.sys.file_ops.OpenMode`):
        //   0x000 = O_RDONLY            (read())
        //   0x002 = O_RDWR              (read_write())
        //   0x301 = O_WRONLY|O_CREAT|O_TRUNC   (write())
        //   0x241 = O_WRONLY|O_CREAT|O_EXCL    (create())
        //   0x409 = O_WRONLY|O_CREAT|O_APPEND  (append())
        "__file_open_raw" => {
            let path = super::string_helpers::resolve_string_value(&get_arg(state, 0), state);
            let flags = get_i64_arg(state, 1);
            let _mode = get_i64_arg(state, 2);
            let mut opts = std::fs::OpenOptions::new();
            // Bit 0/1 = access mode (POSIX): 0=RDONLY, 1=WRONLY, 2=RDWR.
            let access = flags & 0x3;
            opts.read(access == 0 || access == 2);
            opts.write(access == 1 || access == 2);
            // O_APPEND = 0x400 (Darwin/Linux convention).
            if flags & 0x400 != 0 {
                opts.append(true);
            }
            // O_CREAT — accept BOTH the documented ABSTRACT bit (os.vr:
            // "0x100=create") AND the Linux platform value (0x40).  The
            // file-I/O stack currently drifts across four conventions
            // (os.vr doc 0x100 / io.file.vr 0x200 / sys.file_ops 0x409 /
            // this Linux 0x40) — OS-FILEOPEN-FLAG-DRIFT-1 (task #6).  Until
            // that's unified, this superset honours the documented abstract
            // convention without breaking existing 0x40 callers.
            if flags & (0x40 | 0x100) != 0 {
                opts.create(true);
            }
            // O_TRUNC = 0x200 — but tier-0 maps via `truncate(true)`
            // only when WRITE is set; otherwise it's a no-op POSIX-side.
            if flags & 0x200 != 0 && (access == 1 || access == 2) {
                opts.truncate(true);
            }
            // O_EXCL = 0x800 on darwin, 0x80 on linux — interpreted as
            // create_new() which requires create+!exists.
            if flags & 0x80 != 0 && (flags & 0x40) != 0 {
                opts.create_new(true);
            }
            match opts.open(&path) {
                Ok(file) => {
                    let fd = state.next_fd;
                    state.next_fd += 1;
                    state.open_files.insert(fd, file);
                    Ok(Some(Value::from_i64(fd)))
                }
                Err(_) => Ok(Some(Value::from_i64(-1))),
            }
        }
        "__file_close_raw" => {
            let fd = get_i64_arg(state, 0);
            state.open_files.remove(&fd);
            Ok(Some(Value::from_i64(0)))
        }
        "__fd_close_raw" => {
            // T0111 — unlike the file-only surface above, the process
            // fd surface can legitimately hold either an open_files
            // synthetic id (legacy `__process_spawn_raw` pipes) or a
            // raw host fd (modern `spawn_child` intercept handout);
            // close through the ONE two-space bridge.
            let fd = get_i64_arg(state, 0);
            super::process_runtime::host_fd_close(state, fd);
            Ok(Some(Value::from_i64(0)))
        }
        "__file_size_raw" => {
            let fd = get_i64_arg(state, 0);
            match state.open_files.get(&fd) {
                Some(file) => match file.metadata() {
                    Ok(md) => Ok(Some(Value::from_i64(md.len() as i64))),
                    Err(_) => Ok(Some(Value::from_i64(-1))),
                },
                None => Ok(Some(Value::from_i64(-1))),
            }
        }
        "__file_seek_raw" => {
            use std::io::{Seek, SeekFrom};
            let fd = get_i64_arg(state, 0);
            let offset = get_i64_arg(state, 1);
            let whence = get_i64_arg(state, 2);
            let from = match whence {
                0 => SeekFrom::Start(offset.max(0) as u64),
                1 => SeekFrom::Current(offset),
                2 => SeekFrom::End(offset),
                _ => return Ok(Some(Value::from_i64(-1))),
            };
            match state.open_files.get_mut(&fd) {
                Some(file) => match file.seek(from) {
                    Ok(pos) => Ok(Some(Value::from_i64(pos as i64))),
                    Err(_) => Ok(Some(Value::from_i64(-1))),
                },
                None => Ok(Some(Value::from_i64(-1))),
            }
        }
        "__file_delete_raw" => {
            let path = super::string_helpers::resolve_string_value(&get_arg(state, 0), state);
            match std::fs::remove_file(&path) {
                Ok(()) => Ok(Some(Value::from_i64(0))),
                Err(_) => Ok(Some(Value::from_i64(-1))),
            }
        }
        "__mkdir_raw" => {
            let path = super::string_helpers::resolve_string_value(&get_arg(state, 0), state);
            match std::fs::create_dir(&path) {
                Ok(()) => Ok(Some(Value::from_i64(0))),
                Err(_) => Ok(Some(Value::from_i64(-1))),
            }
        }
        "__file_read_to_string_raw" => {
            let path = super::string_helpers::resolve_string_value(&get_arg(state, 0), state);
            let body = std::fs::read_to_string(&path).unwrap_or_default();
            let v = super::string_helpers::alloc_string_value(state, &body)?;
            Ok(Some(v))
        }
        "__file_write_string_raw" => {
            let path = super::string_helpers::resolve_string_value(&get_arg(state, 0), state);
            let content = super::string_helpers::resolve_string_value(&get_arg(state, 1), state);
            match std::fs::write(&path, content.as_bytes()) {
                Ok(()) => Ok(Some(Value::from_i64(content.len() as i64))),
                Err(_) => Ok(Some(Value::from_i64(-1))),
            }
        }
        "__file_write_text_raw" => {
            // Fd-based write of a Text payload — required by `append_file`
            // and any other caller that opened the fd with a non-trunc
            // mode (O_APPEND etc.) and so cannot route through the
            // path-based `__file_write_string_raw`.  Honours the fd's
            // open-flags.
            use std::io::Write;
            let fd = get_i64_arg(state, 0);
            let content = super::string_helpers::resolve_string_value(&get_arg(state, 1), state);
            match state.open_files.get_mut(&fd) {
                Some(file) => match file.write_all(content.as_bytes()) {
                    Ok(()) => Ok(Some(Value::from_i64(content.len() as i64))),
                    Err(_) => Ok(Some(Value::from_i64(-1))),
                },
                None => Ok(Some(Value::from_i64(-1))),
            }
        }
        "__file_read_raw" => {
            use std::io::Read;
            let fd = get_i64_arg(state, 0);
            let buf = get_i64_arg(state, 1);
            let len = get_i64_arg(state, 2);
            // OS-RAWFD-BUF-STUB-1 (2026-07-05): pre-fix this read into a
            // LOCAL vec that was DISCARDED — the user's buffer was never
            // filled (the byte count was returned but the bytes vanished).
            // The stub predated honest raw addressing; a cbgr / mem_raw
            // buffer is now a real dereferenceable address (proven by the
            // mem_raw suite), so copy the bytes into it.
            match state.open_files.get_mut(&fd) {
                Some(file) => {
                    let mut tmp = vec![0u8; len.max(0) as usize];
                    match file.read(&mut tmp) {
                        Ok(n) => {
                            if buf > 0 && n > 0 {
                                // SAFETY: `buf` is a live allocation address
                                // (cbgr / mem_raw) of at least `len` bytes;
                                // `n <= len`.
                                unsafe {
                                    std::ptr::copy_nonoverlapping(
                                        tmp.as_ptr(),
                                        buf as *mut u8,
                                        n,
                                    );
                                }
                            }
                            Ok(Some(Value::from_i64(n as i64)))
                        }
                        Err(_) => Ok(Some(Value::from_i64(-1))),
                    }
                }
                None => Ok(Some(Value::from_i64(-1))),
            }
        }
        "__file_write_raw" => {
            // The (fd, buf_ptr, len) shape — fd-based byte write.
            // OS-RAWFD-BUF-STUB-1: pre-fix this pretended (returned `len`
            // without touching the buffer).  A cbgr / mem_raw buffer is a
            // real address now, so read the bytes from it and write them.
            use std::io::Write;
            let fd = get_i64_arg(state, 0);
            let buf = get_i64_arg(state, 1);
            let len = get_i64_arg(state, 2).max(0) as usize;
            if buf <= 0 || len == 0 {
                return Ok(Some(Value::from_i64(0)));
            }
            // SAFETY: `buf` is a live allocation address of at least `len`
            // bytes (caller warrants the extent — same contract as
            // `__file_read_raw` / memcpy).
            let bytes = unsafe { std::slice::from_raw_parts(buf as *const u8, len) };
            match state.open_files.get_mut(&fd) {
                Some(file) => match file.write(bytes) {
                    Ok(n) => Ok(Some(Value::from_i64(n as i64))),
                    Err(_) => Ok(Some(Value::from_i64(-1))),
                },
                None => Ok(Some(Value::from_i64(-1))),
            }
        }

        // --- Time ---
        "__time_monotonic_nanos_raw" => {
            use std::time::{SystemTime, UNIX_EPOCH};
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos() as i64;
            Ok(Some(Value::from_i64(nanos)))
        }
        "__time_now_ms_raw" => {
            use std::time::{SystemTime, UNIX_EPOCH};
            let ms = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap_or_default()
                .as_millis() as i64;
            Ok(Some(Value::from_i64(ms)))
        }

        // --- Synchronization (single-threaded interpreter stubs) ---
        "__mutex_new_raw" => Ok(Some(Value::from_i64(1))), // fake handle
        "__mutex_lock_raw" | "__mutex_unlock_raw" | "__mutex_trylock_raw" => {
            Ok(Some(Value::from_i64(0))) // always succeed
        }
        "__cond_new_raw" => Ok(Some(Value::from_i64(1))),
        "__cond_wait_raw" | "__cond_timedwait_raw" => Ok(Some(Value::from_i64(0))),
        "__cond_signal_raw" | "__cond_broadcast_raw" => Ok(Some(Value::from_i64(0))),
        // Real handle-table WaitGroup — see crate::interpreter::waitgroup
        // for the architectural rationale (pre-fix these were no-op
        // stubs that made every conformance test silently pass against
        // the wrong counter state).
        "__waitgroup_new_raw" => Ok(Some(Value::from_i64(
            crate::interpreter::waitgroup::wg_new()
        ))),
        "__waitgroup_add_raw" => {
            let h = get_i64_arg(state, 0);
            let delta = get_i64_arg(state, 1);
            Ok(Some(Value::from_i64(
                crate::interpreter::waitgroup::wg_add(h, delta)
            )))
        }
        "__waitgroup_done_raw" => {
            let h = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(
                crate::interpreter::waitgroup::wg_done(h)
            )))
        }
        "__waitgroup_wait_raw" => {
            let h = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(
                crate::interpreter::waitgroup::wg_wait(h)
            )))
        }
        "__waitgroup_try_wait_raw" => {
            let h = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(
                crate::interpreter::waitgroup::wg_try_wait(h)
            )))
        }
        "__waitgroup_destroy_raw" => {
            let h = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(
                crate::interpreter::waitgroup::wg_destroy(h)
            )))
        }
        "__gen_close_raw" => Ok(Some(Value::from_i64(0))),

        // --- IO Engine (VBC-IO-ENGINE-1: backed by per-session
        //     kqueue/epoll fd, see crate::interpreter::io_engine).
        //     Mirrors the Tier-1 KqueueDriver in
        //     core/sys/darwin/io.vr — same API shape, same kernel
        //     primitives, executed on the host side at Tier-0. ---
        "__io_engine_new_raw" => {
            let cap = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::engine_new(cap))))
        }
        "__io_engine_destroy_raw" => {
            let h = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::engine_destroy(h))))
        }
        "__io_submit_raw" => {
            let h = get_i64_arg(state, 0);
            let fd = get_i64_arg(state, 1);
            let flags = get_i64_arg(state, 2);
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::submit(h, fd, flags))))
        }
        "__io_remove_raw" => {
            let h = get_i64_arg(state, 0);
            let fd = get_i64_arg(state, 1);
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::remove(h, fd))))
        }
        "__io_modify_raw" => {
            let h = get_i64_arg(state, 0);
            let fd = get_i64_arg(state, 1);
            let flags = get_i64_arg(state, 2);
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::modify(h, fd, flags))))
        }
        "__io_poll_raw" => {
            let h = get_i64_arg(state, 0);
            let max = get_i64_arg(state, 1);
            let timeout_ns = get_i64_arg(state, 2);
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::poll(h, max, timeout_ns))))
        }
        // VBC-IO-ENGINE-1: companions queried by the Verum-side
        // `AsyncIoReady.poll` Future driver — non-consuming
        // `is_ready` and consuming `take_ready` against the
        // session's ready queue.  Pre-VBC-IO-ENGINE-1 the
        // Verum-side surface called these but they didn't exist
        // (compile-time link error / runtime missing-intrinsic).
        "__io_is_ready_raw" => {
            let h = get_i64_arg(state, 0);
            let fd = get_i64_arg(state, 1);
            let flags = get_i64_arg(state, 2);
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::is_ready(h, fd, flags))))
        }
        "__io_take_ready_raw" => {
            let h = get_i64_arg(state, 0);
            let fd = get_i64_arg(state, 1);
            let flags = get_i64_arg(state, 2);
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::take_ready(h, fd, flags))))
        }

        // --- Socket Options (VBC-IO-ENGINE-1: real syscalls,
        //     not no-op) ---
        "__socket_set_nonblocking_raw" => {
            let fd = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::socket_set_nonblocking(fd, true))))
        }
        "__socket_set_blocking_raw" => {
            let fd = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::socket_set_nonblocking(fd, false))))
        }
        "__socket_set_reuseaddr_raw" => {
            let fd = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::socket_set_reuseaddr(fd))))
        }
        "__socket_set_nodelay_raw" => {
            let fd = get_i64_arg(state, 0);
            let on = get_i64_arg(state, 1) != 0;
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::socket_set_nodelay(fd, on))))
        }
        "__socket_set_keepalive_raw" => {
            let fd = get_i64_arg(state, 0);
            let on = get_i64_arg(state, 1) != 0;
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::socket_set_keepalive(fd, on))))
        }
        "__socket_get_error_raw" => {
            let fd = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(crate::interpreter::io_engine::socket_get_error(fd))))
        }
        // VBC-IO-ENGINE-1: async_accept submits listen_fd to the
        // session's IoEngine, polls until ready, accepts, and
        // returns the synthetic fd of the registered TcpStream.
        // Net status codes from net_runtime apply (NET_STATUS_*).
        "__async_accept_raw" => {
            let engine = get_i64_arg(state, 0);
            let listen_fd = get_i64_arg(state, 1);
            let timeout_ns = get_i64_arg(state, 2);
            Ok(Some(Value::from_i64(
                crate::interpreter::io_engine::async_accept(engine, listen_fd, timeout_ns),
            )))
        }
        "__async_read_raw" => {
            // VBC-IO-ENGINE-2 — zero-copy async read. Caller
            // supplies a raw buffer address + length (`buf` /
            // `len`); we wait for fd readiness via the IoEngine
            // and perform a single libc::read into the buffer.
            // Surface declared in `core/io/engine.vr::IoEngine.read`.
            let engine = get_i64_arg(state, 0);
            let fd = get_i64_arg(state, 1);
            let buf_addr = get_i64_arg(state, 2);
            let len = get_i64_arg(state, 3);
            let timeout_ns = get_i64_arg(state, 4);
            Ok(Some(Value::from_i64(
                crate::interpreter::io_engine::async_read(
                    engine, fd, buf_addr, len, timeout_ns,
                ),
            )))
        }
        "__async_write_raw" => {
            // VBC-IO-ENGINE-2 — zero-copy async write. Symmetric
            // to async_read; libc::write from the caller's raw
            // buffer once the fd reports writability.
            let engine = get_i64_arg(state, 0);
            let fd = get_i64_arg(state, 1);
            let buf_addr = get_i64_arg(state, 2);
            let len = get_i64_arg(state, 3);
            let timeout_ns = get_i64_arg(state, 4);
            Ok(Some(Value::from_i64(
                crate::interpreter::io_engine::async_write(
                    engine, fd, buf_addr, len, timeout_ns,
                ),
            )))
        }

        // --- TCP Networking (Tier-0 std-net backed; see handlers/net_runtime.rs) ---
        "__tcp_listen_raw" | "tcp_listen" => {
            let port = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(super::net_runtime::tcp_listen(port))))
        }
        "__tcp_accept_raw" | "tcp_accept" => {
            let listen_fd = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(super::net_runtime::tcp_accept(
                listen_fd,
            ))))
        }
        "__tcp_connect_raw" | "tcp_connect" => {
            let host = super::string_helpers::resolve_string_value(&get_arg(state, 0), state);
            let port = get_i64_arg(state, 1);
            Ok(Some(Value::from_i64(super::net_runtime::tcp_connect(
                &host, port,
            ))))
        }
        "__tcp_send_raw" | "tcp_send" => {
            let fd = get_i64_arg(state, 0);
            let data = super::string_helpers::resolve_string_value(&get_arg(state, 1), state);
            Ok(Some(Value::from_i64(super::net_runtime::tcp_send(
                fd,
                data.as_bytes(),
            ))))
        }
        "__tcp_recv_raw" | "tcp_recv" => {
            let fd = get_i64_arg(state, 0);
            let max_len = get_i64_arg(state, 1);
            let body = super::net_runtime::tcp_recv(fd, max_len).unwrap_or_default();
            let v = super::string_helpers::alloc_string_value(state, &body)?;
            Ok(Some(v))
        }
        "__tcp_close_raw" | "tcp_close" => {
            let fd = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(super::net_runtime::tcp_close(fd))))
        }
        // Rich-signature listen — backs `core.net.tcp.TcpListener.bind`
        // by way of the unified intrinsic (Route A of the weft TCP-bind
        // architectural-fork closure). Failures return `-errno` so the
        // Verum-side `IoError.from_raw_os_error` mapping is lossless.
        "__tcp_listen_v2_raw" | "tcp_listen_v2" => {
            let host = super::string_helpers::resolve_string_value(&get_arg(state, 0), state);
            let port = get_i64_arg(state, 1);
            let backlog = get_i64_arg(state, 2);
            let flags = get_i64_arg(state, 3);
            Ok(Some(Value::from_i64(super::net_runtime::tcp_listen_v2(
                &host, port, backlog, flags,
            ))))
        }
        // Companion to `__tcp_listen_v2_raw`: retrieves the OS-assigned
        // local port after `port=0` binds. Also works for connected
        // streams and UDP sockets.
        "__tcp_local_port_raw" | "tcp_local_port" => {
            let fd = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(super::net_runtime::tcp_local_port(
                fd,
            ))))
        }
        "__udp_bind_raw" | "udp_bind" => {
            let port = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(super::net_runtime::udp_bind(port))))
        }
        "__udp_send_raw" | "udp_send" => {
            let fd = get_i64_arg(state, 0);
            let data = super::string_helpers::resolve_string_value(&get_arg(state, 1), state);
            let host = super::string_helpers::resolve_string_value(&get_arg(state, 2), state);
            let port = get_i64_arg(state, 3);
            Ok(Some(Value::from_i64(super::net_runtime::udp_send(
                fd,
                data.as_bytes(),
                &host,
                port,
            ))))
        }
        "__udp_recv_raw" | "udp_recv" => {
            let fd = get_i64_arg(state, 0);
            let max_len = get_i64_arg(state, 1);
            let body = super::net_runtime::udp_recv(fd, max_len).unwrap_or_default();
            let v = super::string_helpers::alloc_string_value(state, &body)?;
            Ok(Some(v))
        }
        "__udp_close_raw" | "udp_close" => {
            let fd = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(super::net_runtime::udp_close(fd))))
        }

        // --- VBC-NET-RT-2 + VBC-COOP-SCHED-1: reactor-backed,
        //     cooperatively-scheduled timeout-bound I/O ---
        // Timeout-bound TCP/UDP variants.  Status codes:
        //   >0 = bytes transferred / new fd
        //   0  = empty body (UDP zero-length / no-op)
        //   -1 = EOF / closed
        //   -2 = timeout
        //   -3 = reactor unhealthy (caller may fall back to blocking)
        //   -4 = I/O error after readiness
        "__tcp_accept_timeout_raw" | "tcp_accept_timeout" => {
            let listen_fd = get_i64_arg(state, 0);
            let timeout_ms = get_i64_arg(state, 1);
            let r = super::net_runtime::tcp_accept_timeout_coop(state, listen_fd, timeout_ms);
            Ok(Some(Value::from_i64(r)))
        }
        "__tcp_send_timeout_raw" | "tcp_send_timeout" => {
            let fd = get_i64_arg(state, 0);
            let data = super::string_helpers::resolve_string_value(&get_arg(state, 1), state);
            let timeout_ms = get_i64_arg(state, 2);
            let r = super::net_runtime::tcp_send_timeout_coop(state, fd, data.as_bytes(), timeout_ms);
            Ok(Some(Value::from_i64(r)))
        }
        "__tcp_recv_timeout_raw" | "tcp_recv_timeout" => {
            // Returns Text body; status code is observable via
            // length=0 (caller can disambiguate timeout vs. EOF
            // via a follow-up `__io_wait_readable_raw(fd, 0)` poll).
            let fd = get_i64_arg(state, 0);
            let max_len = get_i64_arg(state, 1);
            let timeout_ms = get_i64_arg(state, 2);
            let (_status, body) =
                super::net_runtime::tcp_recv_timeout_coop(state, fd, max_len, timeout_ms);
            let v = super::string_helpers::alloc_string_value(state, &body)?;
            Ok(Some(v))
        }
        "__tcp_connect_timeout_raw" | "tcp_connect_timeout" => {
            let host = super::string_helpers::resolve_string_value(&get_arg(state, 0), state);
            let port = get_i64_arg(state, 1);
            let timeout_ms = get_i64_arg(state, 2);
            // tcp_connect_timeout doesn't reactor-wait — it uses
            // std's connect_timeout directly.  No cooperative
            // variant needed (DNS resolution + connect handshake
            // is a single bounded blocking call).
            Ok(Some(Value::from_i64(
                super::net_runtime::tcp_connect_timeout(&host, port, timeout_ms),
            )))
        }
        "__udp_recv_timeout_raw" | "udp_recv_timeout" => {
            let fd = get_i64_arg(state, 0);
            let max_len = get_i64_arg(state, 1);
            let timeout_ms = get_i64_arg(state, 2);
            let (_status, body, _peer) =
                super::net_runtime::udp_recv_from_timeout_coop(state, fd, max_len, timeout_ms);
            let v = super::string_helpers::alloc_string_value(state, &body)?;
            Ok(Some(v))
        }

        // --- Context System (V-LLSI, `core.sys.context_ops`) ---
        //
        // Pre-fix these intrinsics returned constant 0 / nil and the
        // type_id-keyed context store was entirely inert.  Wiring
        // them to the real `state.context_stack` makes `tls_get` /
        // `tls_set` / `context_provide` / `context_get` /
        // `context_end` round-trip values correctly under the
        // interpreter — which is the contract `core.sys.context_ops`
        // advertises and that downstream consumers (the V-LLSI
        // bootstrap kernel, async runtime context propagation, etc.)
        // depend on.
        //
        // WHY `EXPLICIT_LIFETIME_DEPTH` AND NOT `call_stack.depth()`
        // (T1467).  These intrinsics are bodiless declarations: the
        // only way to reach one is from inside a stdlib WRAPPER —
        // `core/sys/context_ops.vr`'s `tls_set` / `context_provide`,
        // `core/sys/common.vr`'s `ctx_set`.  The frame the dispatcher
        // sees is therefore the WRAPPER'S, never the scope the user
        // wrote the call in, and the frame-return `end_scope`
        // (T0317 leg 1, `dispatch_table/mod.rs`) dropped the entry the
        // instant the wrapper returned.  Measured: in one programme
        // `__ctx_provide_raw(3, 42)` then `__ctx_get_raw(3)` INLINE in
        // `main` answers 42, while `tls_set(4, 77)` then `tls_get(4)`
        // answers 0 — one wrapper frame is the whole difference.  Every
        // wrapper in that module was a no-op for its callers.
        //
        // Recording at depth 0 is not a workaround for the wrapper, it
        // is the surface's actual contract: this is the MANUAL-lifetime
        // half of the store, ended by an explicit `__ctx_end_raw` /
        // `__ctx_slot_clear_raw` call (or overwritten by the next set),
        // exactly as a TLS slot table behaves at Tier 1 — where a
        // function return does not clear a slot either.  The LEXICAL
        // half — the `CtxProvide` / `CtxEnd` opcodes that `provide` /
        // `using` emit — keeps frame-depth scoping in `context.rs`, so
        // T0317 leg 1 still collects an opcode provide whose `CtxEnd` an
        // early return skipped.  One store, two lifetimes, and the
        // lifetime is chosen by the surface that writes the entry.
        "__ctx_get_raw" => {
            let type_id = get_i64_arg(state, 0);
            let ctx_type = (type_id as u32) & 0x7fff_ffff;
            let v = state
                .context_stack
                .get(ctx_type)
                .map(|val| val.as_i64())
                .unwrap_or(0);
            Ok(Some(Value::from_i64(v)))
        }
        "__ctx_provide_raw" => {
            let type_id = get_i64_arg(state, 0);
            let value = get_i64_arg(state, 1);
            let ctx_type = (type_id as u32) & 0x7fff_ffff;
            state.context_stack.provide_explicit(
                ctx_type,
                Value::from_i64(value),
                EXPLICIT_LIFETIME_DEPTH,
            );
            Ok(Some(Value::from_i64(0)))
        }
        "__ctx_end_raw" => {
            let type_id = get_i64_arg(state, 0);
            let ctx_type = (type_id as u32) & 0x7fff_ffff;
            state.context_stack.end_by_type(ctx_type);
            Ok(Some(Value::from_i64(0)))
        }

        // --- Context slot store authority (CTX-STORE-AUTHORITY-1) ---
        //
        // Backing for the user-callable `sys.common.ctx_get` /
        // `ctx_set` / `ctx_clear` slot surface.  These route to the
        // SAME `state.context_stack` the CtxProvide/CtxGet/CtxEnd
        // opcodes use — ONE store authority per tier — with slot-flat
        // semantics implemented in `ctx_runtime.rs` (overwrite-on-set,
        // clear-empties-slot).  The tier oracle returns 1 so the .vr
        // body selects this leg; under AOT the bodiless declaration
        // default-returns 0 and the platform TLS bodies run instead.
        "__ctx_store_tier0_raw" => Ok(Some(Value::from_i64(1))),
        "__ctx_slot_get_raw" => {
            let slot = get_i64_arg(state, 0);
            let v = super::ctx_runtime::ctx_slot_get(&state.context_stack, slot);
            Ok(Some(Value::from_i64(v)))
        }
        "__ctx_slot_set_raw" => {
            let slot = get_i64_arg(state, 0);
            let value = get_i64_arg(state, 1);
            super::ctx_runtime::ctx_slot_set(
                &mut state.context_stack,
                slot,
                value,
                EXPLICIT_LIFETIME_DEPTH,
            );
            Ok(Some(Value::from_i64(0)))
        }
        "__ctx_slot_clear_raw" => {
            let slot = get_i64_arg(state, 0);
            super::ctx_runtime::ctx_slot_clear(&mut state.context_stack, slot);
            Ok(Some(Value::from_i64(0)))
        }

        // --- Defer Cleanup (V-LLSI, `core.sys.context_ops`) ---
        //
        // Maintains the (fn_id, arg) pair stack — depth tracking is
        // wired end-to-end, so `defer_depth()` returns the real count
        // and `defer_run_to(depth)` correctly truncates back to it.
        // Callback invocation under `defer_execute` / `defer_run_to`
        // is deferred to Tier-1: the interpreter would need to
        // synthesise an indirect dispatch for an arbitrary
        // `fn(Int) -> Int` pointer, which crosses the call-frame
        // machinery boundary.  Pinned as a follow-up in
        // `core-tests/sys/context_ops/audit.md`.
        "__defer_push_raw" => {
            let fn_id = get_i64_arg(state, 0);
            let arg = get_i64_arg(state, 1);
            state.defer_stack.push((fn_id, arg));
            Ok(Some(Value::from_i64(0)))
        }
        "__defer_pop_raw" => {
            state.defer_stack.pop();
            Ok(Some(Value::from_i64(0)))
        }
        "__defer_run_to_raw" => {
            let target_depth = get_i64_arg(state, 0);
            let target = if target_depth < 0 {
                0
            } else {
                target_depth as usize
            };
            while state.defer_stack.len() > target {
                state.defer_stack.pop();
            }
            Ok(Some(Value::from_i64(0)))
        }
        "__defer_depth_raw" => Ok(Some(Value::from_i64(state.defer_stack.len() as i64))),

        // --- Memory Allocation ---
        "__alloc_raw" => {
            let size = get_i64_arg(state, 0) as usize;
            let layout = std::alloc::Layout::from_size_align(size.max(8), 8)
                .unwrap_or(std::alloc::Layout::new::<u64>());
            let ptr = unsafe { std::alloc::alloc_zeroed(layout) };
            Ok(Some(Value::from_i64(ptr as i64)))
        }
        "__alloc_zeroed_raw" => {
            let size = get_i64_arg(state, 0) as usize;
            let layout = std::alloc::Layout::from_size_align(size.max(8), 8)
                .unwrap_or(std::alloc::Layout::new::<u64>());
            let ptr = unsafe { std::alloc::alloc_zeroed(layout) };
            Ok(Some(Value::from_i64(ptr as i64)))
        }
        "__dealloc_raw" => {
            // Skip deallocation in interpreter to avoid double-free
            Ok(Some(Value::from_i64(0)))
        }

        // mmap-shaped allocation for the stdlib CBGR page allocator
        // (`core/mem/allocator.rs::os_mmap` → FFI `mmap`). In the Tier 0
        // interpreter we don't go through libffi/dlopen; route straight
        // to host allocation instead so `Shared::new`, `Map`, `List`
        // allocations work without requiring FFI.
        //

        // Semantics we implement:
        //  mmap(addr=0, len, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANON,
        //  fd=-1, off=0) returns ptr (NOT -1/MAP_FAILED).
        //  mmap with fd != -1 or unexpected flags is passed through as -1
        //  (mapped-file case is out of scope for the interpreter — the
        //  AOT path owns that).
        "mmap" | "mmap_ffi" => {
            let fd = get_i64_arg(state, 4);
            let len = get_i64_arg(state, 1) as usize;
            if fd != -1 || len == 0 {
                return Ok(Some(Value::from_i64(-1)));
            }
            let layout = std::alloc::Layout::from_size_align(len.max(8), 16)
                .unwrap_or(std::alloc::Layout::new::<u64>());
            let ptr = unsafe { std::alloc::alloc_zeroed(layout) };
            if ptr.is_null() {
                Ok(Some(Value::from_i64(-1)))
            } else {
                Ok(Some(Value::from_i64(ptr as i64)))
            }
        }

        // munmap: best-effort release. The interpreter doesn't track page
        // lifetimes (Shared/Heap refcounts are the stdlib's job); deallocating
        // here risks double-free when objects escape their original page.
        // Return 0 ("success") without freeing, matching the __dealloc_raw
        // semantics.
        "munmap" => Ok(Some(Value::from_i64(0))),

        // Memory-protection and advice syscalls: in the interpreter all
        // pages are host-allocated rwx by default, so these are no-ops
        // that must return 0 so the stdlib doesn't error.
        "mprotect"
        | "madvise"
        | "mlock"
        | "munlock"
        | "msync"
        | "madvise_willneed"
        | "madvise_dontneed"
        | "madvise_free"
        | "madvise_free_reusable"
        | "madvise_free_reuse" => Ok(Some(Value::from_i64(0))),

        // --- Process Management (T0111) ---
        // Legacy `core.sys.process_ops` raw surface, consolidated onto
        // the SAME VBC-PROC-3 host authorities the modern
        // `core.io.process` intercepts use (process_runtime.rs:
        // CHILD_REGISTRY, `wait_child_host`, the `host_fd_*` bridge).
        // NOT a parallel implementation — thin marshaling shims only.
        "__process_spawn_raw" => {
            // Signature: (program: Text, args: List<Text>,
            //  capture_stdout: Int, capture_stderr: Int) -> Int
            //  (host ptr to an i64 [pid, stdout_fd, stderr_fd] triple,
            //  or 0 on failure).
            //
            // T0111 C1 — honest Tier-0 spawn matching the AOT
            // `verum_process_spawn_cmd` contract.  Pre-fix this
            // returned a bare synthetic pid (the .vr caller then
            // misread the AOT triple-ptr as a pid — rotten on BOTH
            // tiers), dropped argv entirely, and buried the pipes in
            // `state.spawned_children` where nothing could read them.
            // Now: argv is really marshaled via `read_text_list`;
            // captured pipes land in `state.open_files` so every fd
            // consumer (`native_fd_read_chunk`, `__fd_read_chunk_raw`,
            // `__fd_read_all_raw`, `__fd_close_raw`) resolves them
            // through the ONE host_fd bridge; the Child registers in
            // CHILD_REGISTRY under its REAL host pid so
            // `__process_wait_raw` shares the modern wait authority.
            let program =
                super::string_helpers::resolve_string_value(&get_arg(state, 0), state);
            let args_v = {
                let v = get_arg(state, 1);
                if super::cbgr_helpers::is_cbgr_ref(&v) {
                    let (abs_index, _) = super::cbgr_helpers::decode_cbgr_ref(v);
                    state.registers.get_absolute(abs_index)
                } else {
                    v
                }
            };
            let argv =
                super::process_runtime::read_text_list(state, args_v).unwrap_or_default();
            let capture_stdout = get_i64_arg(state, 2) != 0;
            let capture_stderr = get_i64_arg(state, 3) != 0;
            Ok(Some(Value::from_i64(
                super::process_runtime::spawn_raw_triple(
                    state,
                    &program,
                    &argv,
                    capture_stdout,
                    capture_stderr,
                ),
            )))
        }
        "__process_exec_raw" | "__process_spawn_full_raw" => {
            // Tier-1-only entry points kept as failing stubs in the
            // interpreter for backward-compat with pre-fix callers.
            // The AOT side has emitter stubs of its own: do not grow an
            // implementation here without growing that twin, or the two
            // tiers answer differently for the same call.
            Ok(Some(Value::from_i64(-1)))
        }
        "__process_wait_raw" => {
            // Signature: (pid: Int) -> Int (RAW waitpid status word,
            // or -1 on error) — the same contract as AOT's
            // `verum_process_wait`.
            //
            // T0111 C1 — routes onto the ONE wait authority
            // (`wait_child_host`: CHILD_REGISTRY take + wait,
            // waitpid(2) fallback for foreign pids), raw-word encoding
            // via `encode_exit_status`.  Pre-fix Tier-0 returned the
            // DECODED exit code here, silently diverging from Tier-1;
            // the .vr-side `process_ops` now decodes the raw word
            // identically on both tiers.
            let pid = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(
                super::process_runtime::wait_child_host(pid).unwrap_or(-1),
            )))
        }
        "__process_kill_raw" => {
            // Signature: (pid: Int) -> Int (0 ok / -1 error).
            // T0111 C1 — CHILD_REGISTRY-first SIGKILL, kill(2)
            // fallback (`kill_child_host`).
            let pid = get_i64_arg(state, 0);
            Ok(Some(Value::from_i64(
                if super::process_runtime::kill_child_host(pid) {
                    0
                } else {
                    -1
                },
            )))
        }
        "__fd_read_all_raw" => {
            // Signature: (fd: Int) -> Int (ptr to [len@0, cap@8,
            // buf_ptr@16] header, or 0 on allocation failure).
            //
            // T0111 LEG B — honest Tier-0 drain.  Mirrors the AOT
            // `verum_fd_read_all` emitter
            // (`platform_ir.rs::emit_fd_read_all_ir`, the canonical
            // byte-buffer-header ABI): read errors terminate the drain
            // exactly like EOF (AOT: `n <= 0` -> EOF) and the header is
            // returned with whatever was read; 0 ONLY on allocation
            // failure.  The fd resolves through the ONE two-space
            // bridge (`host_fd_read_to_end`: `state.open_files`
            // synthetic ids first, raw host fds second).  POSIX pipe
            // contract: the drain BLOCKS until the child closes its
            // write end (normally at exit).
            //
            // NB: `__fd_read_chunk_raw` deliberately does NOT share
            // this arm any more — it has a placeholder `.vr` body in
            // core/io/buffer.vr, so the bodyless-intrinsic gate never
            // routes it here; its real Tier-0 implementation is the
            // HIGH-LEVEL `process_runtime` name intercept
            // (`intercept_fd_read_chunk_bare`), which fires before any
            // body dispatch and returns the bare `List<Byte>` the
            // buffer.vr contract wants (NOT this host header).
            let fd = get_i64_arg(state, 0);
            let bytes =
                super::process_runtime::host_fd_read_to_end(state, fd).unwrap_or_default();
            Ok(Some(Value::from_i64(
                super::process_runtime::alloc_len_cap_buf_header(&bytes),
            )))
        }
        "__fd_write_all_raw" => Ok(Some(Value::from_i64(-1))),
        "__ptr_read_i64" => {
            // Signature: (ptr: Int, index: Int) -> Int — i64-array
            // indexed host read; the Tier-0 twin of the AOT GEP+load
            // lowering (instruction.rs `__ptr_read_i64`).  Used by
            // `core.sys.process_ops` to unpack the
            // `[pid, stdout_fd, stderr_fd]` spawn triple and the
            // `[len, cap, buf]` read_all header.  Pre-fix this
            // returned constant 0, silently corrupting every caller.
            let ptr = get_i64_arg(state, 0);
            let idx = get_i64_arg(state, 1);
            if ptr <= 4096 || idx < 0 {
                // Null-page / negative-index guard: AOT would UB here;
                // Tier-0 degrades to 0 for the same inputs the .vr
                // callers already treat as "no data".
                return Ok(Some(Value::from_i64(0)));
            }
            // SAFETY: ptr originates from the host allocators
            // (`alloc_host_i64_triple` / `alloc_len_cap_buf_header`)
            // whose 8-aligned allocations outlive the interpreter
            // (no-op `__ptr_free` policy); idx is bounded by the .vr
            // caller's contract (triple: 0..=2, header: 0..=2).
            let v = unsafe { *(ptr as *const i64).add(idx as usize) };
            Ok(Some(Value::from_i64(v)))
        }
        // No-op on BOTH tiers: AOT's `__ptr_free` lowering is a
        // documented no-op ("24 bytes per spawn call are negligible");
        // the Tier-0 host allocators mirror that static-lifetime
        // policy.
        "__ptr_free" => Ok(Some(Value::from_i64(0))),

        // --- Echo control (interactive password prompt) ---
        "__termios_save_and_disable_echo" | "__windows_save_and_disable_echo" => {
            Ok(Some(Value::from_i64(0)))
        }
        "__termios_restore_echo" | "__windows_restore_echo" => Ok(Some(Value::from_i64(0))),

        // --- Metal GPU (interpreter: not available) ---
        "__metal_get_device" => Ok(Some(Value::from_i64(0))), // no GPU
        "__metal_device_name"
        | "__metal_max_memory"
        | "__metal_max_threads_per_threadgroup"
        | "__metal_gpu_core_count" => Ok(Some(Value::from_i64(0))),
        "__metal_alloc"
        | "__metal_alloc_with_data"
        | "__metal_buffer_contents"
        | "__metal_buffer_length"
        | "__metal_compile_shader"
        | "__metal_get_pipeline" => Ok(Some(Value::from_i64(0))),
        "__metal_free"
        | "__metal_wait"
        | "__metal_dispatch_1d"
        | "__metal_dispatch_2d"
        | "__metal_dispatch_async" => Ok(Some(Value::from_i64(0))),
        "__metal_execution_time_ns"
        | "__metal_vector_add_f32"
        | "__metal_sgemm"
        | "__metal_benchmark" => Ok(Some(Value::from_i64(0))),

        // --- LLVM Math Intrinsics ---
        "__llvm_sqrt" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.sqrt())))
        }
        "__llvm_sin" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.sin())))
        }
        "__llvm_cos" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.cos())))
        }
        "__llvm_exp" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.exp())))
        }
        "__llvm_log" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.ln())))
        }
        "__llvm_pow" => {
            let x = get_f64_arg(state, 0);
            let y = get_f64_arg(state, 1);
            Ok(Some(Value::from_f64(x.powf(y))))
        }
        "__llvm_fabs" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.abs())))
        }
        "__llvm_floor" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.floor())))
        }
        "__llvm_ceil" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.ceil())))
        }
        "__llvm_round" => {
            let x = get_f64_arg(state, 0);
            Ok(Some(Value::from_f64(x.round())))
        }
        "__llvm_copysign" => {
            let x = get_f64_arg(state, 0);
            let y = get_f64_arg(state, 1);
            Ok(Some(Value::from_f64(x.copysign(y))))
        }
        "__llvm_minnum" => {
            let x = get_f64_arg(state, 0);
            let y = get_f64_arg(state, 1);
            Ok(Some(Value::from_f64(x.min(y))))
        }
        "__llvm_maxnum" => {
            let x = get_f64_arg(state, 0);
            let y = get_f64_arg(state, 1);
            Ok(Some(Value::from_f64(x.max(y))))
        }
        "__llvm_fma" => {
            let a = get_f64_arg(state, 0);
            let b = get_f64_arg(state, 1);
            let c = get_f64_arg(state, 2);
            Ok(Some(Value::from_f64(a.mul_add(b, c))))
        }

        // --- Kernel-boundary time (bodyless decls in runtime/time.vr;
        //     sleep_ms/sleep_ns/realtime_nanos had no registry entries, so
        //     calls produced nil: sleeps returned instantly and the
        //     wall-clock reads failed every sanity window) ---
        "sleep_ms" => {
            let ms = get_i64_arg(state, 0);
            if ms > 0 {
                std::thread::sleep(std::time::Duration::from_millis(ms as u64));
            }
            Ok(Some(Value::unit()))
        }
        "sleep_ns" => {
            let ns = get_i64_arg(state, 0);
            if ns > 0 {
                std::thread::sleep(std::time::Duration::from_nanos(ns as u64));
            }
            Ok(Some(Value::unit()))
        }
        "realtime_nanos" => {
            let ns = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos() as i64)
                .unwrap_or(0);
            Ok(Some(Value::from_i64(ns)))
        }

        // ================================================================
        // Not recognized — return None to fall through
        // ================================================================
        _ => {
            // Try suffix matching for qualified names like "math.sqrt", "elementary.sin"
            let suffix = name.rsplit('.').next().unwrap_or(name);
            if origin == IntrinsicNameOrigin::ExternalSymbol && suffix != name {
                // Recurse with just the suffix
                return try_dispatch_intrinsic_by_suffix(
                    state,
                    suffix,
                    args_start,
                    arg_count,
                    caller_base,
                );
            }
            Ok(None)
        }
    };
    state.blocking_pools.check_dispatch()?;
    result
}

/// Fallback dispatch for qualified function names: extracts the last segment
/// and matches against known intrinsic names. E.g., "math.elementary.sqrt" -> "sqrt".
fn try_dispatch_intrinsic_by_suffix(
    state: &InterpreterState,
    suffix: &str,
    args_start: Reg,
    arg_count: u8,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let get_f64_arg = |state: &InterpreterState, idx: u8| -> f64 {
        if idx < arg_count {
            state
                .registers
                .get(caller_base, Reg(args_start.0 + idx as u16))
                .as_f64()
        } else {
            0.0
        }
    };

    let get_i64_arg = |state: &InterpreterState, idx: u8| -> i64 {
        if idx < arg_count {
            state
                .registers
                .get(caller_base, Reg(args_start.0 + idx as u16))
                .as_i64()
        } else {
            0
        }
    };

    match suffix {
        // Platform intrinsics that route through module-qualified names
        // (e.g. `verum.runtime.num_cpus` → suffix `num_cpus`).  Mirror the
        // by-name dispatch arm at the top of `try_dispatch_intrinsic_function`
        // so qualified-form `@intrinsic("verum.runtime.num_cpus")` calls
        // resolve through the suffix-extract path.
        "num_cpus" => {
            let cpus = std::thread::available_parallelism()
                .map(|n| n.get() as i64)
                .map_err(|error| InterpreterError::Panic {
                    message: format!("Unable to determine available processor count: {error}"),
                })?;
            Ok(Some(Value::from_i64(cpus)))
        }
        // Unary F64 math
        "sqrt" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).sqrt()))),
        "sin" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).sin()))),
        "cos" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).cos()))),
        "tan" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).tan()))),
        "asin" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).asin()))),
        "acos" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).acos()))),
        "atan" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).atan()))),
        "sinh" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).sinh()))),
        "cosh" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).cosh()))),
        "tanh" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).tanh()))),
        "asinh" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).asinh()))),
        "acosh" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).acosh()))),
        "atanh" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).atanh()))),
        "exp" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).exp()))),
        "exp2" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).exp2()))),
        "expm1" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).exp_m1()))),
        "ln" | "log" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).ln()))),
        "log2" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).log2()))),
        "log10" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).log10()))),
        "log1p" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).ln_1p()))),
        "cbrt" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).cbrt()))),
        "floor" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).floor()))),
        "ceil" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).ceil()))),
        "round" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).round()))),
        "trunc" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).trunc()))),
        "fabs" | "abs" => Ok(Some(Value::from_f64(get_f64_arg(state, 0).abs()))),
        // Binary F64 math
        "atan2" => Ok(Some(Value::from_f64(
            get_f64_arg(state, 0).atan2(get_f64_arg(state, 1)),
        ))),
        "pow" => Ok(Some(Value::from_f64(
            get_f64_arg(state, 0).powf(get_f64_arg(state, 1)),
        ))),
        "hypot" => Ok(Some(Value::from_f64(
            get_f64_arg(state, 0).hypot(get_f64_arg(state, 1)),
        ))),
        "copysign" => Ok(Some(Value::from_f64(
            get_f64_arg(state, 0).copysign(get_f64_arg(state, 1)),
        ))),
        "minnum" => Ok(Some(Value::from_f64(
            get_f64_arg(state, 0).min(get_f64_arg(state, 1)),
        ))),
        "maxnum" => Ok(Some(Value::from_f64(
            get_f64_arg(state, 0).max(get_f64_arg(state, 1)),
        ))),
        // Ternary
        "fma" => Ok(Some(Value::from_f64(
            get_f64_arg(state, 0).mul_add(get_f64_arg(state, 1), get_f64_arg(state, 2)),
        ))),
        // Classification
        "is_nan" => Ok(Some(Value::from_bool(get_f64_arg(state, 0).is_nan()))),
        "is_infinite" | "is_inf" => Ok(Some(Value::from_bool(get_f64_arg(state, 0).is_infinite()))),
        "is_finite" => Ok(Some(Value::from_bool(get_f64_arg(state, 0).is_finite()))),
        // Saturating
        "saturating_add" => Ok(Some(Value::from_i64(
            get_i64_arg(state, 0).saturating_add(get_i64_arg(state, 1)),
        ))),
        "saturating_sub" => Ok(Some(Value::from_i64(
            get_i64_arg(state, 0).saturating_sub(get_i64_arg(state, 1)),
        ))),
        "saturating_mul" => Ok(Some(Value::from_i64(
            get_i64_arg(state, 0).saturating_mul(get_i64_arg(state, 1)),
        ))),
        // Not recognized
        _ => Ok(None),
    }
}
