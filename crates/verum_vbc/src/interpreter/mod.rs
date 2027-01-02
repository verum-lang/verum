//! VBC Interpreter - register-based virtual machine.
//!
//! The VBC interpreter provides execution of VBC bytecode with:
//! - **Fast startup**: Minimal initialization overhead
//! - **NaN-boxing**: Compact 64-bit value representation
//! - **Register-based execution**: No operand stack
//! - **CBGR integration**: Memory safety through runtime checks
//!
//! # Architecture
//!
//! ```text
//! ┌─────────────────────────────────────────────────────────────────┐
//! │ INTERPRETER ENGINE │
//! ├─────────────────────────────────────────────────────────────────┤
//! │ │
//! │ ┌──────────────┐ ┌──────────────┐ ┌──────────────────────┐ │
//! │ │ RegisterFile │ │ CallStack │ │ Heap │ │
//! │ │ [r0..r255] │ │ CallFrame[] │ │ Object allocation │ │
//! │ └──────────────┘ └──────────────┘ └──────────────────────┘ │
//! │ │
//! │ ┌─────────────────────────────────────────────────────────┐ │
//! │ │ DISPATCH LOOP │ │
//! │ │ while pc < bytecode.len() { │ │
//! │ │ let op = bytecode[pc]; │ │
//! │ │ pc += 1; │ │
//! │ │ match op { ... } │ │
//! │ │ } │ │
//! │ └─────────────────────────────────────────────────────────┘ │
//! │ │
//! └─────────────────────────────────────────────────────────────────┘
//! ```
//!
//! # Performance Targets
//!
//! | Operation | Target | Notes |
//! |-----------|--------|-------|
//! | Arithmetic | 100M ops/sec | Integer add loop |
//! | Function call | 10M calls/sec | Non-generic |
//! | Object alloc | 1M allocs/sec | Small objects |
//!
//! # Example
//!
//! ```ignore
//! use verum_vbc::interpreter::Interpreter;
//! use verum_vbc::VbcModule;
//!
//! let module = VbcModule::new("example".to_string());
//! let mut interp = Interpreter::new(&module);
//! let result = interp.execute_function(FunctionId(0))?;
//! ```

pub mod autodiff;
mod autodiff_record;
mod cbgr_heap;
mod dense_hessian;
pub mod diagnostics;
pub(crate) mod dispatch_table;
pub(crate) mod env_flags;
mod error;
pub mod gpu_simulator;
pub(crate) mod heap;
mod image;
pub(crate) use image::AdmittedBodies;
pub use image::InterpreterImage;
/// Numeric coercions for the enveloped handlers — and the count of how
/// often the interpreter answers with a zero it invented.
pub mod lenient;
mod method_profile;
mod task_diagnostics;
/// Re-exported for integration tests (`crates/verum_vbc/tests/`) that assert a
/// heap variant's discriminant: there is no public `Value` API for the sum-type
/// tag (`Value::tag()` is the NaN-box tag, not the variant tag).
pub use heap::{AddrKey, AddrSet, AddrTable, variant_tag};
#[cfg(feature = "ffi")]
pub(crate) use heap::typed_array_element_spec;
pub mod io_engine;
pub mod kernel;
#[cfg(all(target_os = "linux", target_pointer_width = "64", any(target_arch = "x86_64", target_arch = "aarch64")))]
mod linux_signal;
#[cfg(not(all(target_os = "linux", target_pointer_width = "64", any(target_arch = "x86_64", target_arch = "aarch64"))))]
mod linux_signal {
    #[derive(Default)]
    pub(super) struct OwnedWatches;
    impl OwnedWatches {
        pub(super) fn execute(&mut self, _: crate::signal_watch::SignalWatchOp, _: i64) -> super::InterpreterResult<i64> {
            Err(super::InterpreterError::UnsupportedRuntimeOperation {
                operation: "Linux signal observation".into(),
                reason: "requires Linux x86-64 or AArch64 LP64".into(),
            })
        }
    }
}
pub mod permission;
pub mod reactor;
pub mod roots;
mod bound_cache;
mod registers;
pub mod script_engine;
mod stack;
mod transient;
mod static_scalars;
mod state;
pub(crate) mod task_pool;
pub mod tensor;
pub mod waitgroup;
pub mod worker_pool;

pub use registers::RegisterFile;
pub use roots::{
    RootCategory, ShadowMarkFilter, ShadowMarkReport,
};
pub use stack::{CallFrame, CallStack, WitnessTable};
pub use state::{
    CTX_TYPE_COMPUTE_DEVICE,
    CTX_TYPE_GRADIENT_TAPE,
    CTX_TYPE_MEMORY_POOL,
    CTX_TYPE_PARALLEL_CONFIG,
    CTX_TYPE_PRECISION_MODE,
    CTX_TYPE_USER_START,
    CbgrStats,
    ContextStack,
    // Exception handling
    ExceptionHandler,
    ExceptionHandlerStack,
    ExecutionStats,
    FloatPrecision,
    // Generator system: fn* functions with Yield/GenCreate/GenNext/GenHasNext opcodes
    Generator,
    GeneratorId,
    GeneratorRegistry,
    GeneratorStats,
    GeneratorStatus,
    InterpreterConfig,
    InterpreterState,
    PendingException,
    // PrecisionMode: controls floating-point precision (Float32/Float64/Float128) and rounding
    PrecisionMode,
    RoundingMode,
    TaskQueue,
};
// Function table dispatch (faster, ~30-50% throughput improvement)
pub use cbgr_heap::{CbgrHeap, CbgrHeapStats, CbgrObject, CbgrObjectFlags, CbgrObjectRef};
pub use dispatch_table::{
    DebugControl, DebugRunOutcome, DispatchResult, dispatch_loop_debug, dispatch_loop_table,
    dispatch_loop_table_with_entry_depth, return_channel,
};
#[cfg(feature = "dispatch_samples")]
pub use dispatch_table::samples;
#[cfg(feature = "heap_census")]
pub use heap::census::{
    HeapCensus, HeapCensusRow, HeapOrigin, HeapTrafficRow, IterationEarlyExits, IterationProbe,
    IterationRun, VariantDecision, VariantDecline, VariantRefusal,
};
pub use heap::{
    Heap, HeapStats, OBJECT_HEADER_SIZE, Object, ObjectFlags, ObjectHeader, TEXT_RECORD_SIZE,
    byte_slice_payload, empty_byte_slice_ptr, text_record_cap, text_record_payload,
    value_as_byte_slice, value_as_text_record,
};
// Tier-0 work-stealing thread pool — `T-DEFER-VBC-EXEC-MT` V0
// foundation; see `worker_pool.rs` module-level docs.
pub use worker_pool::{SubmitError, WorkItem, WorkerPool};
// Permission router for intrinsic gating (#12 / P3.2).
pub use permission::{
    PermissionDecision, PermissionRouter, PermissionRouterStats, PermissionScope,
    PermissionTargetId,
};
// Embedded scripting engine — Rust backing for the `core.script` stdlib API.
pub use script_engine::{
    compiler_hook_installed, install_compiler_hook, CompilerHook, ScriptCaps, ScriptEngine,
    ScriptError, ScriptOutcome, ScriptValueOwned, ScriptWorld,
};

/// Executes a function using table-based dispatch.
///
/// This is ~40% faster than the match-based dispatch due to:
/// - O(1) opcode lookup via array indexing
/// - Better branch prediction for indirect calls
/// - Reduced code size improving instruction cache utilization
///
/// This is the default dispatch method in VBC.
///
/// # Arguments
///
/// * `state` - The interpreter state
/// * `func_id` - The function to execute
///
/// # Returns
///
/// The return value of the executed function
///
/// # Errors
///
/// Returns `ModuleNotInterpretable` if the module has the `NOT_INTERPRETABLE` flag set.
/// Systems profile modules are NOT interpretable - VBC serves only as intermediate IR
/// for AOT compilation.
///
/// V-LLSI architecture: only Application/Research profile modules are interpretable.
/// Systems profile modules use VBC as intermediate IR for AOT compilation only.
pub fn execute_table(
    state: &mut InterpreterState,
    func_id: FunctionId,
) -> InterpreterResult<Value> {
    execute_table_with_args(state, func_id, &[])
}

/// Like [`execute_table`] but seeds `args` into the entry frame's first
/// registers before the dispatch loop runs.
///
/// This is the canonical host-call prologue: it pushes exactly **one** frame
/// (call-stack + register file, kept in sync the same way [`execute_table`]
/// does) and copies the arguments into the slots the callee reads its
/// parameters from.  `Interpreter::execute_function_with_args` is the public
/// wrapper.  Passing `&[]` recovers the original no-arg behaviour, so
/// [`execute_table`] simply delegates here — there is one frame-setup path,
/// not two.
pub fn execute_table_with_args(
    state: &mut InterpreterState,
    func_id: FunctionId,
    args: &[Value],
) -> InterpreterResult<Value> {
    use crate::instruction::Reg;

    // Check if module is interpretable (V-LLSI architecture check)
    // Systems profile modules are NOT interpretable - VBC is intermediate IR only
    if !state.module.header.flags.is_interpretable() {
        return Err(InterpreterError::ModuleNotInterpretable {
            module_name: state.module.name.clone(),
            reason: if state.module.header.flags.is_systems_profile() {
                "Systems profile code is AOT-only"
            } else if state.module.header.flags.is_embedded() {
                "Embedded target code is AOT-only"
            } else {
                "Module marked as not interpretable"
            },
        });
    }

    // Get function descriptor
    let func = state
        .module
        .get_function(func_id)
        .ok_or(InterpreterError::FunctionNotFound(func_id))?;
    // **Entry-depth discipline** (SYNC-SYSCALL-CTORS-REGRESSION-1,
    // task #20): a previous top-level execution on this state that
    // ended in an error (e.g. a `__tls_init_*` global ctor whose body
    // hit an unresolved XMOD-band `Call`) leaves its frames on the
    // call stack — `dispatch_loop_table` (entry_depth = 0) runs until
    // the WHOLE stack empties, so the next execution's final `Ret`
    // would pop INTO the dead frame and resume it at the failing
    // instruction.  Live failure: every test in a suite file reported
    // the crashed ctor's `FunctionNotFound(0x2000_00xx)` even though
    // the test body itself completed.  Capturing the pre-push depth
    // and handing it to the entry-depth-aware loop makes each
    // top-level execution terminate at ITS OWN entry frame — stale
    // frames beneath are never re-executed.  With a clean stack the
    // captured depth is 0 and behavior is byte-identical to the old
    // `dispatch_loop_table(state)` call.
    let entry_depth = state.call_stack.depth();
    let guard_watermark = state.grad_guard_sequence;
    // Push initial frame — large enough for both the callee's own registers
    // and any host-supplied arguments.
    let reg_count = func.register_count.max(args.len() as u16);
    // A direct host entry over a live handler has a synchronous lifetime.
    // Its own failures (including a fuel stop) return to the host, leaving
    // the older frame and its exception packet available for resumption.
    let protected = entry_depth != 0
        && (state.current_exception.is_some() || !state.exception_handlers.is_empty());
    let initialize = |state: &mut InterpreterState, base| {
        for (i, arg) in args.iter().enumerate() {
            state.registers.set(base, Reg(i as u16), *arg);
        }
    };
    let host = !protected && transient::Host::accepts(state, entry_depth);
    if !protected {
        let target = if entry_depth == 0 { Reg(0) } else { dispatch_table::HOST_RESULT };
        let base = state.call_stack.push_frame(func_id, reg_count, 0, target)?;
        state.registers.push_frame(reg_count);
        initialize(state, base);
    }

    // An equality diagnostic names a register and the immediately
    // following PC in one invocation. Neither the register identity nor
    // its operands survive a host entry. Preserve a suspended host caller
    // separately, and never lend its operands to the nested invocation.
    let previous_comparison = state.last_generic_eq.take();
    // A host entry cannot consume a suspended caller's method prefix.
    // In particular, a fuel or cancellation stop bypasses normal Ret.
    let previous_call = state::SuspendedCall::take(state);
    let result = if protected {
        dispatch_table::run_suspended_host(state, func_id, reg_count, initialize)
    } else {
        dispatch_table::dispatch_entry(state, entry_depth, host)
    };
    if entry_depth == 0 {
        state::SuspendedCall::default().restore(state);
    } else {
        previous_call.restore(state);
    }
    state.last_generic_eq = if entry_depth == 0 { None } else { previous_comparison };
    autodiff_record::unwind_recording(state, entry_depth);
    if result.is_err() { state.grad_guards.unwind(guard_watermark); }
    result
}
pub use cbgr_heap::{OBJECT_META_SIZE, ObjectMeta};
pub use error::{CbgrFailure, CbgrTarget, CbgrViolationKind, InterpreterError, InterpreterResult, PanicSite};

use crate::module::{FunctionId, VbcModule};
use crate::value::Value;

use std::sync::Arc;

/// Static OSR shape hint. This checks the confinement of the returned
/// binding on the wire. Only a live ticket with both allocation identities
/// and call guards can authorize retirement.
pub(crate) fn returned_array_bindings(
    module: &VbcModule,
    caller: FunctionId,
) -> impl Fn(FunctionId, u32, crate::instruction::Reg) -> verum_common::Maybe<crate::instruction::Reg> + '_ {
    transient::ReturnPlan::binding_prover(module, caller)
}

/// Main interpreter entry point.
///
/// The `Interpreter` manages execution state and provides a high-level
/// interface for running VBC bytecode.
pub struct Interpreter {
    /// Execution state.
    pub state: InterpreterState,
}

impl Interpreter {
    /// Creates a new interpreter for the given module.
    ///
    /// # Panics
    ///
    /// Panics if the module has the `NOT_INTERPRETABLE` flag set.
    /// Systems profile modules are NOT interpretable - VBC serves only as
    /// intermediate IR for AOT compilation. Use `try_new()` for fallible construction.
    ///
    /// V-LLSI: panics if module has NOT_INTERPRETABLE flag (Systems/embedded profiles).
    pub fn new(module: Arc<VbcModule>) -> Self {
        Self::try_new(module).expect("Module is not interpretable")
    }

    /// Creates a new interpreter for the given module, returning an error if
    /// the module is not interpretable.
    ///
    /// # Errors
    ///
    /// Returns `ModuleNotInterpretable` if the module has the `NOT_INTERPRETABLE`
    /// flag set. Systems profile modules are NOT interpretable - VBC serves only
    /// as intermediate IR for AOT compilation.
    ///
    /// V-LLSI: returns ModuleNotInterpretable error for Systems/embedded profiles.
    pub fn try_new(module: Arc<VbcModule>) -> InterpreterResult<Self> {
        // Check if module is interpretable (V-LLSI architecture check)
        if !module.header.flags.is_interpretable() {
            return Err(InterpreterError::ModuleNotInterpretable {
                module_name: module.name.clone(),
                reason: if module.header.flags.is_systems_profile() {
                    "Systems profile code is AOT-only"
                } else if module.header.flags.is_embedded() {
                    "Embedded target code is AOT-only"
                } else {
                    "Module marked as not interpretable"
                },
            });
        }

        Ok(Self {
            state: InterpreterState::new(module),
        })
    }

    /// Creates a new interpreter with a custom `InterpreterConfig`.
    ///
    /// Closes the architectural gap that left `[runtime]` manifest
    /// settings (`cbgr_mode`, `async_scheduler`, `task_stack_size`,
    /// `heap_policy`, etc.) unable to reach the interpreter through
    /// the public Interpreter API. Pre-fix `try_new` always
    /// constructed `InterpreterState::new(module)` with default
    /// config; this builder accepts an externally-prepared config so
    /// embedders threading verum.toml `[runtime]` values can route
    /// them through.
    ///
    /// Same V-LLSI interpretability check as `try_new` — Systems /
    /// embedded profile modules surface as `ModuleNotInterpretable`.
    pub fn try_new_with_config(
        module: Arc<VbcModule>,
        config: InterpreterConfig,
    ) -> InterpreterResult<Self> {
        if !module.header.flags.is_interpretable() {
            return Err(InterpreterError::ModuleNotInterpretable {
                module_name: module.name.clone(),
                reason: if module.header.flags.is_systems_profile() {
                    "Systems profile code is AOT-only"
                } else if module.header.flags.is_embedded() {
                    "Embedded target code is AOT-only"
                } else {
                    "Module marked as not interpretable"
                },
            });
        }

        Ok(Self {
            state: InterpreterState::with_config(module, config),
        })
    }

    /// Creates a new interpreter for the given module **after** running
    /// the per-instruction bytecode validator.
    ///
    /// This is the secure-default constructor for any module that
    /// did NOT come from this process's own compiler — downloaded
    /// modules, archives shared across processes, files edited by
    /// hand, network-loaded bytecode. The validator walks every
    /// function's bytecode and rejects out-of-range cross-references,
    /// register-bounds violations, branch offsets landing mid-
    /// instruction, and call-arity mismatches. Cost is O(N) in
    /// total instruction count.
    ///
    /// `try_new` (the non-validating constructor) is preserved for
    /// trusted-source loads where the validator's walk is wasted
    /// work — for example, the in-process compiler emitting bytecode
    /// it just produced.
    ///
    /// # Errors
    ///
    /// * `ModuleNotInterpretable` — propagated from `try_new`.
    /// * `ValidationFailed { module_name, reason }` — the bytecode
    ///  validator surfaced a typed error. The `reason` string is
    ///  the rendered `VbcError`.
    pub fn try_new_validated(module: Arc<VbcModule>) -> InterpreterResult<Self> {
        // Run the validator BEFORE the interpretable-flag check so
        // the user gets a load-time validation failure on a corrupt
        // module even if the flag would have rejected it for a
        // different reason. In practice both surfaces are early-
        // exit; ordering here is only relevant when both apply.
        let mut contexts = crate::module::ContextIds::default();
        if let Err(err) = crate::validate::validate_for_interpreter(&module, &mut contexts) {
            return Err(InterpreterError::ValidationFailed {
                module_name: module.name.clone(),
                reason: err.to_string(),
            });
        }
        InterpreterImage::validated(module, contexts).instantiate(InterpreterConfig::default())
    }

    /// Executes a function by ID and returns the result.
    ///
    /// Executes a function by ID using function pointer table dispatch.
    ///
    /// This is ~40% faster than match-based dispatch due to:
    /// - O(1) opcode lookup via array indexing
    /// - Better branch prediction for indirect calls
    /// - Reduced code size improving instruction cache utilization
    pub fn execute_function(&mut self, func_id: FunctionId) -> InterpreterResult<Value> {
        execute_table(&mut self.state, func_id)
    }

    /// Executes a function as a fresh entry point, seeding `args` into its
    /// parameter registers.
    ///
    /// Unlike [`call`](Self::call) — which is the re-entrant call path used
    /// while already executing bytecode — this is the host-facing entry used
    /// to invoke a script function from Rust with arguments.  It pushes a
    /// single correctly-sized frame (see [`execute_table_with_args`]).
    pub fn execute_function_with_args(
        &mut self,
        func_id: FunctionId,
        args: &[Value],
    ) -> InterpreterResult<Value> {
        execute_table_with_args(&mut self.state, func_id, args)
    }

    /// Executes the main function (function 0) if it exists.
    ///
    /// Runs `module.global_ctors` in priority order before `main`, matching
    /// the AOT path (whose emitted `main` calls `__verum_static_init` right
    /// after `verum_runtime_init` — NOT via `llvm.global_ctors`, which dyld
    /// runs before the runtime exists; T0837 darwin autopsy). This is
    /// required for `@thread_local static` initializers (which compile to
    /// `__tls_init_<NAME>` synthetic functions via
    /// `codegen::compile_pending_tls_inits`) to populate their TLS slots
    /// before user code reads them. Without it, `TlsGet` on an
    /// uninitialized slot falls back to `Value::default()`, which is not
    /// the declared static's initial value — e.g. `static mut LOCAL_HEAP:
    /// Maybe<LocalHeap> = None` reads back as a raw zero `Value` instead
    /// of the `None` variant, and the CBGR allocator bootstrap crashes on
    /// the first `Shared::new(...)`.
    pub fn run_main(&mut self) -> InterpreterResult<Value> {
        self.run_global_ctors()?;
        self.execute_function(FunctionId(0))
    }

    /// Executes the subset of `module.global_ctors` that initialise
    /// `@thread_local static` slots (functions named `__tls_init_*`).
    ///
    /// Why restricted to TLS inits: historically `global_ctors` also
    /// contains declared-only FFI library initializers (e.g. Windows
    /// `kernel32` startup functions) that panic via debug_assert! inside
    /// `value.rs` when invoked from the interpreter on macOS. Those were
    /// intentionally skipped in `pipeline::phase_interpret` (commit
    /// 4e3e4f5). However skipping *all* ctors broke `@thread_local`
    /// initializers — `__tls_init_<NAME>` synthetic functions are the
    /// only way a `@thread_local static`'s declared initial value
    /// reaches its TLS slot, and without them `TlsGet` on an unset slot
    /// yields `Value::default()`. The CBGR allocator's LOCAL_HEAP /
    /// CURRENT_HEAP bootstrap then reads a raw zero `Value` as
    /// `Maybe<LocalHeap>` and its pattern-match misfires, causing
    /// `Shared::new(...)` to crash with "Expected int, got None".
    ///
    /// Call this before executing user code. Each successful source
    /// initializer runs once per program instance. A failed initializer
    /// remains pending, and resetting the instance starts a new lifetime.
    pub fn run_global_ctors(&mut self) -> InterpreterResult<()> {
        self.state.bind_image();
        if let Some(error) = &self.state.static_scalars.error {
            return Err(InterpreterError::InvalidOperand { message: error.to_string() });
        }
        if self.state.module.global_ctors.is_empty() {
            return Ok(());
        }
        // Canonical stub-id ranges (`crate::stub_ranges`) — skip any
        // ctor whose id lives in a pre-registration sentinel band. The
        // producing module's real body wasn't merged (e.g. its archive
        // failed to load), so invoking it would FunctionNotFound. The
        // pre-fix behavior crashed the entire test-runner; skipping
        // these ctors lets tests that DON'T touch the un-resolved
        // static still run.
        // XMOD-band coverage: `is_stub_id` covers the u32::MAX-relative
        // pre-registration stages, but a ctor id can ALSO be an
        // unresolved XMOD-band (0x2000_00xx) name-resolved stub — the
        // FN-LOCAL-STATIC-ONCE-1 hoist adds `__tls_init_<fn>$static$…`
        // synthetics whose ids ride the same archive channels, and a
        // merged-suite compile (STUB-STAGE-INSUITE-1) can leave one
        // unresolved.  Executing it aborted every test in the file with
        // `global_ctors: FunctionNotFound(0x2000_00xx)`.  Same lenient
        // discipline as the stage bands: skip with a trace; a test that
        // actually touches the static hits a clear null-deref naming it.
        // T0144: gate on the CANONICAL by-name-reference predicate.
        // `in_xmod_call_band` covers only the EMISSION band, so a
        // ctor id in the merge-time FRESH band (0x3000_0000+) was
        // recognised as a band reference nowhere and fell through to
        // execution — exactly the blind spot
        // `is_xmod_name_reference` exists to close.
        let is_stub_id = |id: u32| -> bool {
            crate::stub_ranges::is_stub_id(id)
                || (crate::stub_ranges::is_xmod_name_reference(id)
                    && self.state.module.get_function(FunctionId(id)).is_none())
        };
        let mut ctors: Vec<(u32, FunctionId)> = self
            .state
            .module
            .global_ctors
            .iter()
            .filter(|(id, _prio)| !is_stub_id(id.0))
            .map(|(id, prio)| (*prio, *id))
            .collect();
        ctors.sort_by_key(|(prio, _)| *prio);
        for (_prio, ctor) in ctors {
            let is_tls_init = self
                .state
                .module
                .get_function(ctor)
                .and_then(|desc| self.state.module.get_string(desc.name))
                .map(|name| name.starts_with("__tls_init_"))
                .unwrap_or(false);
            if is_tls_init && !self.state.initialized_statics.contains(&ctor) {
                // **Lenient stage-N stub recovery (task #47 close-out)**:
                // if a TLS init body's execution panics because it called
                // a stage-N stub that never got a real body, emit the
                // warning but DO NOT abort the test runner. The user's
                // test may not touch the unresolved static at all — the
                // panic only matters if the test code subsequently
                // dereferences a null TLS slot. By skipping the failed
                // ctor, tests that DON'T touch the affected static can
                // still run, while tests that DO will hit a clear
                // null-deref pointing at the unresolved name.
                //
                // **CTOR-UNWIND** (SYNC-SYSCALL-CTORS-REGRESSION-1,
                // task #20): an errored ctor aborts the dispatch loop
                // mid-flight, leaving its frames on `call_stack` and
                // its register window allocated.  "Lenient skip" MUST
                // restore the pre-ctor stack shape — otherwise every
                // subsequent execution on this interpreter (the next
                // ctor, `main`, every `verum test` body) `Ret`-pops
                // into the dead frame and re-executes the failing
                // `Call`, mis-attributing the crashed ctor's
                // `FunctionNotFound(0x2000_00xx)` to ITSELF.  Live
                // failure: 9 `core-tests/runtime/{sync,syscall,
                // supervisor}` tests red with the ctor's frozen
                // XMOD-band id even though the test bodies completed.
                // Snapshot the depths, unwind on error.
                let pre_call_depth = self.state.call_stack.depth();
                let pre_reg_top = self.state.registers.top();
                if let Err(e) = self.execute_function(ctor) {
                    // Drop the crashed ctor's dead frames FIRST —
                    // both for the lenient-skip continue and for the
                    // hard-error return (the caller may keep using
                    // this interpreter).  `Registers::pop_frame`
                    // bumps generations of the released slots, so
                    // CBGR refs captured into the dead window go
                    // stale instead of dangling.
                    while self.state.call_stack.depth() > pre_call_depth {
                        if self.state.call_stack.pop_frame().is_err() {
                            break;
                        }
                    }
                    if self.state.registers.top() > pre_reg_top {
                        self.state.registers.pop_frame(pre_reg_top as u32);
                    }
                    let is_lenient_stub_panic = matches!(
                        &e,
                        crate::interpreter::error::InterpreterError::Panic { message }
                            if message.starts_with("[lenient] stage-")
                    )
                    // XMOD-band inner-call miss (STUB-STAGE-INSUITE-1):
                    // the ctor's BODY called a 0x2000_00xx id whose name
                    // chase missed at load — same blast radius as the
                    // stage-stub panic (the static reads nil later, with
                    // a clear message at the touching test), so the same
                    // lenient skip applies.  Pre-fix this aborted EVERY
                    // test in the file ("global_ctors: FunctionNotFound").
                    || matches!(
                        &e,
                        crate::interpreter::error::InterpreterError::FunctionNotFound(fid)
                            if crate::stub_ranges::is_xmod_name_reference(fid.0)
                    )
                    // T0144: the SAME class, now reported by the
                    // dispatch handlers with the callee's qualified
                    // NAME (`[xmod-unresolved] …`) instead of a bare
                    // sentinel id.  Classifying it here keeps the
                    // CTOR-UNWIND contract intact — naming the callee
                    // must not promote a lenient ctor skip into a
                    // fatal error that aborts every test in the file.
                    || matches!(
                        &e,
                        crate::interpreter::error::InterpreterError::Panic { message }
                            if message.starts_with("[xmod-unresolved]")
                                // XMOD-BAND-NAME-CARRY-1 (T0277): a NAMELESS
                                // unresolvable external is re-homed to
                                // REMAP_POISON at build — same lenient class,
                                // now dying through the named poison
                                // diagnostic instead of '<no name recorded>'.
                                || message.starts_with("[remap-poison]")
                    );
                    if is_lenient_stub_panic {
                        // This is a KNOWN, HANDLED, EXPECTED case: a global
                        // static whose initializer calls into a module that was
                        // pruned from the merge set (e.g. `NEVER_FLAG` in
                        // core/async/cancellation.vr eagerly inits via
                        // `AtomicInt.new`, absent for a non-async program). The
                        // static simply stays uninitialised; any code that later
                        // touches it gets a clear message at THAT site. Printing
                        // this diagnostic to stderr on EVERY program run alarmed
                        // external devs with a scary "crashed via lenient-stub
                        // panic" for a benign, self-healing condition (T0599).
                        // Gate it behind a trace flag — silent by default,
                        // available when actually debugging a ctor skip (matches
                        // the VERUM_TRACE_* convention the panic text references).
                        if std::env::var_os("VERUM_TRACE_CTOR_SKIP").is_some() {
                            let ctor_name = self
                                .state
                                .module
                                .get_function(ctor)
                                .and_then(|d| self.state.module.get_string(d.name))
                                .unwrap_or("<unknown>")
                                .to_string();
                            eprintln!(
                                "[run_global_ctors] TLS init '{}' (fid={}) skipped via lenient-stub ({:?}). Continuing — code not touching its static is unaffected.",
                                ctor_name, ctor.0, e
                            );
                        }
                        continue;
                    }
                    return Err(e);
                }
                self.state.initialized_statics.insert(ctor);
            }
        }
        Ok(())
    }

    /// Calls a function with the given arguments.
    pub fn call(&mut self, func_id: FunctionId, args: &[Value]) -> InterpreterResult<Value> {
        // Single frame-setup authority: delegate to the canonical host-call
        // prologue, which pushes exactly ONE frame (call-stack + register
        // file, kept in sync) and seeds `args` into the callee's parameter
        // registers.  The old body double-pushed — a manual `push_frame` here
        // PLUS `execute_table`'s own — and copied the args into the wrong
        // frame, so the callee never saw them and debug builds tripped the
        // registers `pop_frame` base>top assertion (T0381).
        self.execute_function_with_args(func_id, args)
    }

    /// Returns a reference to the current module.
    pub fn module(&self) -> &VbcModule {
        &self.state.module
    }

    /// Resets the interpreter state.
    pub fn reset(&mut self) {
        self.state.reset();
    }

    // =========================================================================
    // Value Creation API (for host-side value construction)
    // =========================================================================

    /// Reads a Verum `Text` value back into an owned `String`, or `None` if
    /// `value` is not text.
    ///
    /// The inverse of [`alloc_string`](Self::alloc_string): it handles the
    /// inline small-string form, the BYTE_SLICE byte view, and the canonical
    /// heap Text record (`TypeId::TEXT` object whose payload is the
    /// `{ptr, len, cap}` triple — see `Heap::alloc_text`).
    /// Used by the scripting engine to marshal a script's `Text` result out of
    /// the (about-to-be-dropped) script interpreter into the host.
    pub fn read_text(&self, value: Value) -> Option<String> {
        self.state.read_text(value)
    }

    /// Allocates a string on the interpreter heap and returns it as a Value.
    ///
    /// Small strings (<= 6 bytes) are NaN-boxed inline; larger strings
    /// become ONE self-contained canonical heap Text record
    /// `[ObjectHeader(TEXT)]{ptr, len, cap=0}[bytes…]` (ARCH-P5 final
    /// leg — the legacy `TypeId(0x0001)` `[len:u64][bytes…]` form is
    /// retired).
    pub fn alloc_string(&mut self, s: &str) -> InterpreterResult<Value> {
        if let Some(small) = Value::from_small_string(s) {
            return Ok(small);
        }
        let obj = self.state.heap.alloc_text(s.as_bytes())?;
        self.state.record_allocation();
        Ok(Value::from_ptr(obj.as_ptr() as *mut u8))
    }

    /// Allocates a List<Text> from Rust strings and returns it as a Value.
    pub fn alloc_string_list(&mut self, strings: &[impl AsRef<str>]) -> InterpreterResult<Value> {
        let mut elements = verum_common::List::with_capacity(strings.len());
        let result = (|| {
            for string in strings {
                elements.push(self.alloc_string(string.as_ref())?);
            }
            self.alloc_list(&elements)
        })();
        if result.is_err() {
            for value in elements {
                if value.is_regular_ptr() {
                    // SAFETY: alloc_string created this unique heap Text in this call.
                    // The failed list has never taken ownership of the elements.
                    unsafe {
                        if let Some(text) = heap::Object::from_raw(value.as_ptr()) {
                            self.state.heap.free(text);
                        }
                    }
                }
            }
        }
        result
    }

    // =========================================================================
    // Host-side aggregate construction (used by property.rs and test harness)
    // =========================================================================

    /// Allocate a sum-type variant on the heap.
    ///
    /// `tag` = variant discriminant (0 = first constructor, 1 = second, …).
    /// `payload` = ordered field values; pass an empty slice for unit variants
    /// (e.g. `None`, `Less`, `Equal`, `Greater`).
    ///
    /// The legacy synthetic TypeId sentinel matches the `MakeVariant`
    /// opcode path — downstream consumers recognise it as "tag is meaningful
    /// but the parent sum-type id is not available". Composed via
    /// `verum_common::layout::synthetic_variant_type_id` so the formula
    /// is single-sourced with the canonical opcode handler.
    pub fn alloc_variant(&mut self, tag: u32, payload: &[Value]) -> InterpreterResult<Value> {
        let field_count = payload.len() as u32;
        let type_id = crate::types::TypeId(verum_common::layout::synthetic_variant_type_id(tag));
        let obj = self.state.heap.alloc_variant(type_id, tag, field_count)?;
        self.state.record_allocation();
        // Write each payload value into its canonical slot. SAFETY:
        // `obj.as_ptr()` points to the live heap object we just
        // allocated; payload index < `field_count` by `i < payload.len()`.
        let base_ptr = obj.as_ptr() as *mut u8;
        for (i, v) in payload.iter().enumerate() {
            unsafe { *heap::variant_payload_ptr_mut(base_ptr, i) = *v; }
        }
        Ok(Value::from_ptr(base_ptr))
    }

    /// Allocate a `List<T>` from a slice of already-resolved VBC Values.
    ///
    /// Scripting, argument marshalling and bytecode use the same tagged slots
    /// and interpreter-owned backing allocation.
    pub fn alloc_list(&mut self, elements: &[Value]) -> InterpreterResult<Value> {
        dispatch_table::alloc_list_from_values(&mut self.state, elements)
    }

    /// Allocate a Tuple from an ordered slice of VBC Values.
    ///
    /// Layout: `[field_0: Value, field_1: Value, …]` at `data_ptr()`.
    pub fn alloc_tuple(&mut self, fields: &[Value]) -> InterpreterResult<Value> {
        self.state.alloc_tuple(fields)
    }

    // =========================================================================
    // Generator API
    // =========================================================================
    //

    // Generator API: fn* functions produce values lazily via Yield. Each generator
    // maintains saved_pc, saved_registers, saved_contexts, and status (Created/Running/
    // Yielded/Completed). GenCreate allocates a Generator, GenNext resumes it,
    // GenHasNext checks if it can produce more values.

    /// Creates a new generator from a generator function.
    ///
    /// The generator is created in the Created state and must be resumed
    /// to begin execution.
    ///
    /// # Arguments
    /// * `func_id` - The generator function (fn*)
    ///
    /// # Returns
    /// The generator ID that can be used to resume the generator.
    pub fn create_generator(&mut self, func_id: FunctionId) -> InterpreterResult<GeneratorId> {
        let func = self
            .state
            .module
            .get_function(func_id)
            .ok_or(InterpreterError::FunctionNotFound(func_id))?;

        let reg_count = func.register_count;
        let gen_id = self.state.generators.create(func_id, reg_count);

        Ok(gen_id)
    }

    /// Resumes a suspended generator, returning the next yielded value.
    ///
    /// This implements the Iterator::next() protocol:
    /// - Returns `Some(value)` if the generator yields a value
    /// - Returns `None` if the generator is completed
    ///
    /// # Arguments
    /// * `gen_id` - The generator to resume
    ///
    /// # Returns
    /// - `Ok(Some(value))` - Generator yielded a value
    /// - `Ok(None)` - Generator is completed
    /// - `Err(...)` - An error occurred during execution
    pub fn resume_generator(&mut self, gen_id: GeneratorId) -> InterpreterResult<Option<Value>> {
        // Check generator status
        let (func_id, status, reg_count) =
            {
                let generator = self.state.generators.get(gen_id).ok_or(
                    InterpreterError::InvalidGeneratorId {
                        generator_id: gen_id,
                    },
                )?;

                if generator.is_completed() {
                    return Ok(None);
                }

                (generator.func_id, generator.status, generator.reg_count)
            };

        // Set current generator for yield handling
        self.state.current_generator = Some(gen_id);

        match status {
            GeneratorStatus::Created => {
                // First resume - start fresh execution
                let result = self.execute_generator_start(func_id, reg_count);
                self.handle_generator_result(gen_id, result)
            }
            GeneratorStatus::Yielded => {
                // Resume from suspended state
                let result = self.execute_generator_resume(gen_id);
                self.handle_generator_result(gen_id, result)
            }
            GeneratorStatus::Running => {
                // Already running - invalid state
                self.state.current_generator = None;
                Err(InterpreterError::GeneratorNotResumable {
                    generator_id: gen_id,
                    status: "running",
                })
            }
            GeneratorStatus::Completed => {
                // Already completed
                self.state.current_generator = None;
                Ok(None)
            }
        }
    }

    /// Starts a generator from the beginning.
    fn execute_generator_start(
        &mut self,
        func_id: FunctionId,
        reg_count: u16,
    ) -> InterpreterResult<Value> {
        // Push frame for the generator
        let _base =
            self.state
                .call_stack
                .push_frame(func_id, reg_count, 0, crate::instruction::Reg(0))?;

        // Allocate registers
        self.state.registers.push_frame(reg_count);

        // Update generator status to Running
        if let Some(gen_id) = self.state.current_generator
            && let Some(g) = self.state.generators.get_mut(gen_id)
        {
            g.status = GeneratorStatus::Running;
        }

        // Run dispatch loop (will return on yield or completion)
        dispatch_loop_table(&mut self.state)
    }

    /// Resumes a generator from its saved state.
    fn execute_generator_resume(&mut self, gen_id: GeneratorId) -> InterpreterResult<Value> {
        // Restore generator state
        let (func_id, saved_pc, saved_reg_base, saved_registers, saved_contexts) =
            {
                let generator = self.state.generators.get(gen_id).ok_or(
                    InterpreterError::InvalidGeneratorId {
                        generator_id: gen_id,
                    },
                )?;

                (
                    generator.func_id,
                    generator.saved_pc,
                    generator.saved_reg_base,
                    generator.saved_registers.clone(),
                    generator.saved_contexts.clone(),
                )
            };

        // Get function info
        let func = self
            .state
            .module
            .get_function(func_id)
            .ok_or(InterpreterError::FunctionNotFound(func_id))?;

        // Push frame at the saved position
        let _base = self.state.call_stack.push_frame(
            func_id,
            func.register_count,
            0,
            crate::instruction::Reg(0),
        )?;

        // Allocate registers
        self.state.registers.push_frame(func.register_count);

        // Restore register values
        for (i, value) in saved_registers.iter().enumerate() {
            self.state
                .registers
                .set(saved_reg_base, crate::instruction::Reg(i as u16), *value);
        }

        // Restore context entries
        self.state.context_stack.restore_entries(saved_contexts);

        // Set PC to resume point
        self.state.set_pc(saved_pc);

        // Update generator status to Running
        if let Some(g) = self.state.generators.get_mut(gen_id) {
            g.status = GeneratorStatus::Running;
        }

        // Continue dispatch loop
        dispatch_loop_table(&mut self.state)
    }

    /// Handles the result of generator execution.
    fn handle_generator_result(
        &mut self,
        gen_id: GeneratorId,
        result: InterpreterResult<Value>,
    ) -> InterpreterResult<Option<Value>> {
        // Clear current generator
        self.state.current_generator = None;

        match result {
            Ok(value) => {
                // Check if generator yielded or completed
                if let Some(g) = self.state.generators.get(gen_id) {
                    if g.status == GeneratorStatus::Yielded {
                        // Yielded - return the value
                        Ok(Some(value))
                    } else {
                        // Normal return - generator completed
                        self.state.generators.complete(gen_id, Some(value));
                        Ok(None)
                    }
                } else {
                    Ok(Some(value))
                }
            }
            Err(e) => {
                // Mark generator as completed (with error)
                self.state.generators.complete(gen_id, None);
                Err(e)
            }
        }
    }

    /// Returns true if a generator can produce more values.
    pub fn generator_has_next(&self, gen_id: GeneratorId) -> bool {
        self.state
            .generators
            .get(gen_id)
            .map(|g| g.can_resume())
            .unwrap_or(false)
    }

    /// Returns generator statistics.
    pub fn generator_stats(&self) -> GeneratorStats {
        self.state.generators.stats()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_interpreter_creation() {
        let module = Arc::new(VbcModule::new("test".to_string()));
        let interp = Interpreter::new(module);
        assert_eq!(interp.module().name, "test");
    }
}
