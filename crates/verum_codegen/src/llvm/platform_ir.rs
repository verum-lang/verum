//! Platform-native LLVM IR generation — all runtime functions emitted as pure LLVM IR.
//!
//! ALL runtime functions are emitted as LLVM IR. No C compilation needed.
//! This enables:
//!  - Full LTO across runtime + user code
//!  - Embedded/OS-kernel compilation (bare-metal)
//!  - Zero C toolchain dependency
//!
//! Platform strategy:
//!  Linux x86_64: inline asm syscalls (syscall instruction)
//!  Linux aarch64: inline asm syscalls (svc #0)
//!  macOS arm64: libSystem FFI (Apple requires this)
//!  Windows x64: kernel32/ntdll FFI
//!  Embedded: no runtime, bare LLVM IR

use super::error::{BuildExt, CallSiteExt, OptionExt};
use super::target_triple::{
    target_is_aarch64, target_is_darwin, target_is_linux, target_is_windows,
};
use verum_llvm::attributes::AttributeLoc;
use verum_llvm::builder::Builder;
use verum_llvm::context::Context;
use verum_llvm::module::Module;
use verum_llvm::types::FunctionType;
use verum_llvm::values::{
    BasicValue, BasicValueEnum, FunctionValue, IntValue,
};
use verum_llvm::{AddressSpace, IntPredicate};

/// Maximum arity of the internal raw-code spawn dispatch ABI.
/// Zero/one use the pool fast path; two through this bound use counted packs.
pub(super) const SPAWN_MAX_ARGS: u8 = 8;

// A pool queue slot holds the callable, argument and optional completion pointer.
const POOL_QUEUE_CAPACITY: u64 = 1024;

#[inline]
pub(super) fn aot_trace_runtime_enabled() -> bool {
    static ONCE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ONCE.get_or_init(|| std::env::var_os("VERUM_AOT_TRACE_RUNTIME").is_some())
}
const POOL_ENTRY_BYTES: u64 = 3 * 8;

/// Manifest-driven runtime configuration values that flow from
/// `LanguageFeatures.runtime` through `LoweringConfig` into
/// LLVM-IR globals. Each field corresponds to a `[runtime].*`
/// manifest knob whose runtime-side consumer (the stdlib's
/// `AsyncRuntimeConfig::default()` etc.) reads it via a
/// `verum_get_runtime_*` getter function.
///
/// Default 0 for numeric fields is the documented "auto / use
/// platform default" value — keeps the historical behaviour
/// when the manifest is untouched. Non-zero overrides cascade
/// into every spawned runtime object (worker pool, task stacks)
/// at construction time.
///
/// **Architectural prerequisite (#261)**: this struct + the
/// globals + getters it emits are the reusable bridge for any
/// future manifest-driven runtime wire (GC thresholds, async
/// backpressure, panic-at-runtime details). Adding a new
/// runtime knob is one field here + one global + one getter +
/// one stdlib intrinsic call site.
#[derive(Debug, Clone, Copy, Default)]
pub struct RuntimeBridgeValues {
    /// `[runtime].async_worker_threads` — when > 0, overrides
    /// `num_cpus::get()` at `AsyncRuntime::with_config`. 0 keeps
    /// auto-detection.
    pub async_worker_threads: u32,
    /// `[runtime].task_stack_size` — when > 0, overrides the
    /// platform-default thread stack at `thread::Builder::new()
    /// .stack_size(...)` for spawned tasks. 0 keeps platform
    /// default (typically 8 MiB on Unix, 1 MiB on Windows).
    pub task_stack_size: u64,
}

/// Emit platform-native runtime functions as LLVM IR.
pub struct PlatformIR<'ctx> {
    context: &'ctx Context,
    /// Panic-handling strategy — drives the body shape of
    /// `verum_panic` (Unwind: route through verum_exception_throw;
    /// Abort: stderr + _exit(1)). Threaded from
    /// `LoweringConfig.panic_strategy`, ultimately sourced from
    /// `[runtime].panic` in Verum.toml.
    panic_strategy: super::vbc_lowering::PanicStrategy,
    /// Manifest-driven runtime bridge values. Each field is
    /// emitted as a const-initialized LLVM global plus a
    /// `verum_get_runtime_*` getter function. Stdlib reads the
    /// values via the getters (or via the equivalent VBC intrinsic
    /// at Tier-0). Threaded from `LoweringConfig.runtime_bridge`.
    runtime_bridge: RuntimeBridgeValues,
}

impl<'ctx> PlatformIR<'ctx> {
    /// Erase an emitter-owned body without changing the function or its callers.
    /// Detaching blocks leaves their global operands alive and poisons module
    /// verification even after a replacement body has been emitted.
    fn clear_runtime_body(function: FunctionValue<'ctx>) -> super::error::Result<()> {
        let linkage = function.get_linkage();
        function.delete_body();
        function.set_linkage(linkage);
        Ok(())
    }

    /// **ABI bridge: narrow Verum-i64 fd to POSIX-i32 fd.** (#96)
    ///
    /// Verum's internal ABI passes file descriptors / int args as
    /// `i64` (NaN-boxed Value model), but POSIX C ABI uses `int`
    /// (`i32`) for fd / clock_id / sock_level / sock_opt / etc.
    /// Use this helper at every libc/libSystem call boundary that
    /// passes a Verum-side i64 to a POSIX-i32 parameter.
    ///
    /// The truncation is bit-correct for all valid fd / opt-id
    /// values (which fit in i32 by definition).
    #[allow(dead_code)] // parked with T0310 residue
    fn fd_to_i32(
        &self,
        builder: &verum_llvm::builder::Builder<'ctx>,
        fd: verum_llvm::values::IntValue<'ctx>,
    ) -> super::error::Result<verum_llvm::values::IntValue<'ctx>> {
        let i32_type = self.context.i32_type();
        builder
            .build_int_truncate(fd, i32_type, "fd_i32")
            .or_llvm_err()
    }

    /// **ABI bridge: extend POSIX-i32 return to Verum-i64.** (#96)
    ///
    /// POSIX returns (close/setsockopt/connect/etc.) are `int` (i32),
    /// but Verum-side return slots are `i64`.  Use this helper at
    /// every libc-call return site to sign-extend (preserving
    /// negative-error semantics: `-1` stays `-1` in i64).
    #[allow(dead_code)] // parked, T0310
    fn i32_ret_to_i64(
        &self,
        builder: &verum_llvm::builder::Builder<'ctx>,
        ret_i32: verum_llvm::values::IntValue<'ctx>,
    ) -> super::error::Result<verum_llvm::values::IntValue<'ctx>> {
        let i64_type = self.context.i64_type();
        builder
            .build_int_s_extend(ret_i32, i64_type, "ret_i64")
            .or_llvm_err()
    }

    /// **Adaptive call helper — Verum-ABI ⇄ POSIX-ABI bridge.** (#96)
    ///
    /// Thin delegate of the ONE adaptive C-call authority,
    /// `syscall_registry::call_c_adapted` — see its doc for the
    /// coercion table and the declaration-order-independence rationale.
    /// This wrapper keeps the historical `&[BasicValueEnum]` surface
    /// its ~40 platform-IR call sites use and preserves the
    /// void-callee diagnostic below. (`call_ffi_adapted`, the former
    /// sext-widening twin of this method, is consolidated into the
    /// same authority and deleted.)
    fn call_native_i64(
        &self,
        builder: &verum_llvm::builder::Builder<'ctx>,
        func: verum_llvm::values::FunctionValue<'ctx>,
        args: &[verum_llvm::values::BasicValueEnum<'ctx>],
        name: &str,
    ) -> super::error::Result<verum_llvm::values::IntValue<'ctx>> {
        use verum_llvm::values::BasicMetadataValueEnum;

        let meta_args: Vec<BasicMetadataValueEnum<'ctx>> =
            args.iter().map(|v| (*v).into()).collect();
        match super::syscall_registry::call_c_adapted(builder, func, &meta_args, name)? {
            Some(ret) => Ok(ret),
            None => Err(super::error::LlvmLoweringError::internal(format!(
                "call_native_i64({}): callee `{}` returns void; use build_call directly.\n  \
                 callee fn_type: {:?}\n  \
                 hint: a prior declaration of `{}` with void return is masking the \
                 expected signature — locate and unify it (use \
                 `take_signature_mismatches()` to enumerate divergent decls).",
                name,
                func.get_name().to_string_lossy(),
                func.get_type(),
                func.get_name().to_string_lossy(),
            ))),
        }
    }

    /// Direct Linux syscall — libc-free emission of the kernel trap.
    ///
    /// Identical contract to `RuntimeLowering::emit_linux_syscall`:
    /// inline-asm with target-triple-driven arch dispatch
    /// (`syscall` on x86_64, `svc #0` on aarch64). Always 6-arg
    /// shape — pads with i64 zeros for unused args.
    ///
    /// Coerce a syscall i64 result to the wrapper's declared return
    /// type.  POSIX FFI commonly declares `Int32` returns; the syscall
    /// instruction yields i64.  Truncate (i64 → smaller int), accept
    /// as-is (i64 → i64), or convert i64 → ptr for pointer returns.
    fn coerce_int_to_return(
        &self,
        builder: &verum_llvm::builder::Builder<'ctx>,
        ret_i64: verum_llvm::values::IntValue<'ctx>,
        ret_ty: Option<verum_llvm::types::BasicTypeEnum<'ctx>>,
        name_hint: &str,
    ) -> super::error::Result<verum_llvm::values::BasicValueEnum<'ctx>> {
        match ret_ty {
            Some(verum_llvm::types::BasicTypeEnum::IntType(it)) => {
                let bits = it.get_bit_width();
                if bits == 64 {
                    Ok(ret_i64.into())
                } else if bits < 64 {
                    let truncated = builder
                        .build_int_truncate(ret_i64, it, name_hint)
                        .or_llvm_err()?;
                    Ok(truncated.into())
                } else {
                    let extended = builder
                        .build_int_z_extend(ret_i64, it, name_hint)
                        .or_llvm_err()?;
                    Ok(extended.into())
                }
            }
            Some(verum_llvm::types::BasicTypeEnum::PointerType(pt)) => {
                let p = builder
                    .build_int_to_ptr(ret_i64, pt, name_hint)
                    .or_llvm_err()?;
                Ok(p.into())
            }
            // Float / aggregate return types aren't part of the POSIX
            // syscall surface — reject explicitly so a future expansion
            // doesn't silently miscompile.
            other => Err(super::error::LlvmLoweringError::internal(format!(
                "coerce_int_to_return: unsupported return type {:?} for {}",
                other, name_hint
            ))),
        }
    }

    /// Get-or-emit the `__verum_clock_gettime` wrapper.  Same Verum-ABI
    /// signature as `RuntimeLowering::emit_verum_clock_gettime_wrapper`
    /// — the two emit paths produce identical bytecode and only the
    /// first one to run actually populates the body; subsequent calls
    /// are O(1) `module.get_function` hits.
    ///
    /// Used by `emit_nursery_await_all` and `emit_select_channels` to
    /// route their `clock_gettime` references through the no-libc
    /// boundary (Linux→syscall, macOS→libSystem) instead of
    /// dispatching through libc on Linux.
    fn emit_or_get_verum_clock_gettime(
        &self,
        module: &Module<'ctx>,
    ) -> super::error::Result<verum_llvm::values::FunctionValue<'ctx>> {
        let name = super::syscall_registry::verum_wrapper_name("clock_gettime")?;
        let func = super::syscall_registry::get_or_declare(module, self.context, name)?;
        if func.count_basic_blocks() > 0 {
            return Ok(func);
        }
        let i64_type = self.context.i64_type();
        let entry = self.context.append_basic_block(func, "entry");
        let builder = self.context.create_builder();
        builder.position_at_end(entry);
        let clock_id = func
            .get_nth_param(0)
            .or_internal("missing clock_id param")?
            .into_int_value();
        let ts = func
            .get_nth_param(1)
            .or_internal("missing ts param")?
            .into_pointer_value();
        if super::target_triple::target_is_linux(module) {
            let sys_num: u64 =
                if super::target_triple::target_is_aarch64(module) { 113 } else { 228 };
            let ts_addr = builder
                .build_ptr_to_int(ts, i64_type, "ts_addr")
                .or_llvm_err()?;
            let result =
                self.emit_linux_syscall(&builder, module, sys_num, &[clock_id, ts_addr])?;
            builder.build_return(Some(&result)).or_llvm_err()?;
        } else {
            let lib_fn =
                super::syscall_registry::get_or_declare(module, self.context, "clock_gettime")?;
            let cs = builder
                .build_call(lib_fn, &[clock_id.into(), ts.into()], "ret")
                .or_llvm_err()?;
            let ret_val = cs
                .try_as_basic_value()
                .basic()
                .or_internal("clock_gettime returned void")?
                .into_int_value();
            builder.build_return(Some(&ret_val)).or_llvm_err()?;
        }
        Ok(func)
    }

    /// Get-or-emit the `__verum_sched_yield` wrapper.  See
    /// [`Self::emit_or_get_verum_clock_gettime`] for the architectural
    /// rationale.
    fn emit_or_get_verum_sched_yield(
        &self,
        module: &Module<'ctx>,
    ) -> super::error::Result<verum_llvm::values::FunctionValue<'ctx>> {
        let name = super::syscall_registry::verum_wrapper_name("sched_yield")?;
        let func = super::syscall_registry::get_or_declare(module, self.context, name)?;
        if func.count_basic_blocks() > 0 {
            return Ok(func);
        }
        let entry = self.context.append_basic_block(func, "entry");
        let builder = self.context.create_builder();
        builder.position_at_end(entry);
        if super::target_triple::target_is_linux(module) {
            let sys_num: u64 =
                if super::target_triple::target_is_aarch64(module) { 124 } else { 24 };
            let result = self.emit_linux_syscall(&builder, module, sys_num, &[])?;
            builder.build_return(Some(&result)).or_llvm_err()?;
        } else {
            let lib_fn =
                super::syscall_registry::get_or_declare(module, self.context, "sched_yield")?;
            let cs = builder
                .build_call(lib_fn, &[], "ret")
                .or_llvm_err()?;
            let ret_val = cs
                .try_as_basic_value()
                .basic()
                .or_internal("sched_yield returned void")?
                .into_int_value();
            builder.build_return(Some(&ret_val)).or_llvm_err()?;
        }
        Ok(func)
    }

    /// Emit a direct Linux syscall.  Thin delegation to the shared
    /// `super::syscall_registry::emit_linux_syscall_inline` —
    /// previously this method open-coded the inline-asm body
    /// verbatim, duplicating `RuntimeLowering::emit_linux_syscall`.
    /// Cross-compilation correct: reads `module.get_triple()`, never
    /// host `#[cfg]`.
    fn emit_linux_syscall(
        &self,
        builder: &verum_llvm::builder::Builder<'ctx>,
        module: &Module<'ctx>,
        sys_num: u64,
        args: &[verum_llvm::values::IntValue<'ctx>],
    ) -> super::error::Result<verum_llvm::values::IntValue<'ctx>> {
        super::syscall_registry::emit_linux_syscall_inline(
            builder, self.context, module, sys_num, args,
        )
    }

    /// Create a new platform-IR emitter with the documented-default
    /// panic strategy (Unwind). Most call sites should use
    /// [`PlatformIR::with_panic_strategy`] to thread the user's
    /// `[runtime].panic` setting through.
    pub fn new(context: &'ctx Context) -> Self {
        Self {
            context,
            panic_strategy: super::vbc_lowering::PanicStrategy::default(),
            runtime_bridge: RuntimeBridgeValues::default(),
        }
    }

    /// Create a platform-IR emitter with an explicit panic strategy.
    /// Pre-fix the panic body unconditionally took the abort path;
    /// callers threading `[runtime].panic` reach this constructor so
    /// the manifest setting actually drives codegen.
    pub fn with_panic_strategy(
        context: &'ctx Context,
        panic_strategy: super::vbc_lowering::PanicStrategy,
    ) -> Self {
        Self {
            context,
            panic_strategy,
            runtime_bridge: RuntimeBridgeValues::default(),
        }
    }

    /// Builder method to install the manifest-driven runtime
    /// bridge values. Threaded from `LoweringConfig.runtime_bridge`
    /// at the codegen entry point in `pipeline/native_codegen.rs`.
    /// Architectural prerequisite #261 — the reusable bridge for
    /// every `[runtime].*` manifest knob with a runtime-side
    /// consumer.
    pub fn with_runtime_bridge(mut self, bridge: RuntimeBridgeValues) -> Self {
        self.runtime_bridge = bridge;
        self
    }

    /// Emit all platform runtime functions into the module.
    /// This replaces verum_platform.c with pure LLVM IR.
    pub fn emit_platform_functions(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.emit_platform_functions_with_intrinsics(module).map(|_| ())
    }

    pub(crate) fn emit_platform_functions_with_intrinsics(
        &self, module: &Module<'ctx>,
    ) -> super::error::Result<super::native_intrinsic::NativeIntrinsicImplementations<'ctx>> {
        let mut intrinsics = super::native_intrinsic::NativeIntrinsicImplementations::default();
        // Core OS primitives
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_core_declarations"); }
        self.emit_core_declarations(module)?;

        // verum_raw_open3 — thin wrapper for variadic open() on ARM64
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_raw_open3"); }
        self.emit_raw_open3(module)?;

        // verum_num_cpus — ONE CPU-count authority (AOT-NUM-CPUS-LEG-1)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_num_cpus"); }
        self.emit_num_cpus(module, &mut intrinsics)?;

        // Memory allocator (bump allocator with spinlock)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_allocator"); }
        self.emit_allocator(module)?;

        // Runtime globals and initialization
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_runtime_globals"); }
        self.emit_runtime_globals(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_runtime_bridge_getters"); }
        self.emit_runtime_bridge_getters(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_store_args"); }
        self.emit_store_args(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_get_argc"); }
        self.emit_get_argc(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_get_argv"); }
        self.emit_get_argv(module)?;
        // T1082 — emitted unconditionally, like its neighbours: the
        // function is small and only CALLED on the Linux leg, so
        // gating its emission on the triple would add a second place
        // where the platform decision lives.
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_getenv_linux"); }
        self.emit_getenv_linux(module)?;
        self.emit_setenv_linux(module)?;
        self.emit_unsetenv_linux(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_runtime_init"); }
        self.emit_runtime_init(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_stack_frame_stubs"); }
        self.emit_stack_frame_stubs(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_tls_operations"); }
        self.emit_tls_operations(module)?;

        // Synchronization primitives (mutex, condvar)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_sync_primitives"); }
        self.emit_sync_primitives(module)?;

        // Exception handling declarations (setjmp/longjmp)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_exception_handling"); }
        self.emit_exception_handling(module)?;

        // Threading (spawn/join via pthread)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_threading"); }
        self.emit_threading(module)?;

        // Channels (built on mutex/condvar)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_channels"); }
        self.emit_channels(module)?;

        // Panic handler
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_panic"); }
        self.emit_panic(module)?;

        // Context system
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_context_system_decls"); }
        self.emit_context_system_decls(module)?;

        // CBGR memory safety (stub implementations)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_cbgr_ir"); }
        self.emit_cbgr_ir(module)?;

        // Futex primitives (macOS __ulock / Linux futex)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_futex_ir"); }
        self.emit_futex_ir(module)?;

        // Defer cleanup
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_defer"); }
        self.emit_defer(module)?;

        // File I/O — full LLVM IR implementations
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_file_io"); }
        self.emit_file_io(module)?;

        // TCP/UDP networking — full LLVM IR implementations
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_networking"); }
        self.emit_networking(module)?;

        // Process management — full LLVM IR implementations
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_process_io"); }
        self.emit_process_io(module)?;

        // Socket options — full LLVM IR implementations
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_socket_options"); }
        self.emit_socket_options(module)?;

        // Channels — full LLVM IR implementations
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_channels_ir"); }
        self.emit_channels_ir(module)?;

        // Nursery + WaitGroup — full LLVM IR implementations
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_nursery_ir"); }
        self.emit_nursery_ir(module)?;

        // Select — spin-poll over channels
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_select_ir"); }
        self.emit_select_ir(module)?;

        // Generators (stackful coroutines)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_generators_ir"); }
        self.emit_generators_ir(module)?;

        // Threading — LLVM IR bodies (spawn/join/is_done)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_threading_ir"); }
        self.emit_threading_ir(module)?;

        // Process spawn — full LLVM IR (fork/exec/pipe/dup2)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_process_spawn_ir"); }
        self.emit_process_spawn_ir(module)?;

        // Exception/Defer — extern C declarations
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_exception_defer_ir"); }
        self.emit_exception_defer_ir(module)?;

        // Context system declarations
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_context_system_ir"); }
        self.emit_context_system_ir(module)?;

        // I/O Engine (kqueue on macOS)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_io_engine_ir"); }
        self.emit_io_engine_ir(module)?;

        // Thread Pool
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_pool_ir"); }
        self.emit_pool_ir(module, &mut intrinsics)?;

        // Async I/O (submit + poll + syscall)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_async_io_ir"); }
        self.emit_async_io_ir(module)?;

        // I/O declarations
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_io_declarations"); }
        self.emit_io_declarations(module)?;

        // Time helpers (verum_time_monotonic_nanos / verum_time_realtime_nanos /
        // verum_time_sleep_nanos / verum_time_now_ms / verum_sleep_ms) are emitted
        // libc-free by the runtime pass (RuntimeLowering::emit_misc_ir_functions),
        // which runs before this platform pass and is the single definer. The
        // former platform_ir::emit_time_functions shadowed them with a libc-only
        // body (clock_gettime/nanosleep by name, no Linux syscall path) and added a
        // libc-only verum_time_now_ms; removed per
        // docs/architecture/no-libc-architecture.md (T0436).

        // Platform-specific declarations. TARGET-triple dispatch.
        if target_is_darwin(module) {
            if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_macos_declarations"); }
        self.emit_macos_declarations(module)?;
        }

        // GROUP 1: TLS + get_or_create_context (full LLVM IR bodies)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_tls_and_context_ir"); }
        self.emit_tls_and_context_ir(module)?;

        // GROUP 2: Stack frames + panic (full LLVM IR bodies)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_stack_frame_ir"); }
        self.emit_stack_frame_ir(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_panic_ir"); }
        self.emit_panic_ir(module)?;

        // GROUP 3: Exception/Defer (full LLVM IR bodies)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_exception_ir"); }
        self.emit_exception_ir(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_defer_ir"); }
        self.emit_defer_ir(module)?;

        // GROUP 4: Context provide/pop (full LLVM IR bodies)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_context_provide_pop_ir"); }
        self.emit_context_provide_pop_ir(module)?;

        // GROUP 5: Text helpers
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_i64_to_str_ir"); }
        self.emit_i64_to_str_ir(module)?;

        // GROUP 6: Write helpers
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_write_helpers_ir"); }
        self.emit_write_helpers_ir(module)?;

        // GROUP 7: Generator sync primitives (gen_mtx_*, gen_cv_*)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_gen_sync_ir"); }
        self.emit_gen_sync_ir(module)?;

        // GROUP 8: Generator thread_entry + yield
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_gen_thread_entry_ir"); }
        self.emit_gen_thread_entry_ir(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_gen_yield_ir"); }
        self.emit_gen_yield_ir(module)?;

        // GROUP 9: Threading entry trampolines
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_thread_entry_darwin_ir"); }
        self.emit_thread_entry_darwin_ir(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_spawn_trampoline_ir"); }
        self.emit_spawn_trampoline_ir(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_thread_spawn_multi_ir"); }
        self.emit_thread_spawn_multi_ir(module)?;

        // GROUP 10: Mutex lock/unlock + condvar (enable real bodies)
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_mutex_lock"); }
        self.emit_mutex_lock(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_mutex_unlock"); }
        self.emit_mutex_unlock(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_cond_signal"); }
        self.emit_cond_signal(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_cond_broadcast"); }
        self.emit_cond_broadcast(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_cond_wait_ir"); }
        self.emit_cond_wait_ir(module)?;
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir] emit_cond_timedwait_ir"); }
        self.emit_cond_timedwait_ir(module)?;
        Ok(intrinsics)
    }

    // ========================================================================
    // Core declarations
    // ========================================================================

    fn emit_core_declarations(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let i64_type = self.context.i64_type();
        let i32_type = self.context.i32_type();
        let ptr_type = self.context.ptr_type(AddressSpace::default());
        let void_type = self.context.void_type();

        // verum_panic — noreturn
        if module.get_function("verum_panic").is_none() {
            let fn_type = void_type.fn_type(
                &[
                    ptr_type.into(),
                    i64_type.into(),
                    ptr_type.into(),
                    i32_type.into(),
                ],
                false,
            );
            let func = module.add_function("verum_panic", fn_type, None);
            func.add_attribute(
                AttributeLoc::Function,
                self.context.create_string_attribute("noreturn", ""),
            );
        }

        // verum_os_alloc — LLVM IR implementation calling mmap/VirtualAlloc
        self.emit_verum_os_alloc(module)?;

        // verum_os_free — LLVM IR implementation calling munmap/VirtualFree
        self.emit_verum_os_free(module)?;

        // verum_os_write — LLVM IR implementation calling write syscall
        self.emit_verum_os_write(module)?;

        // verum_os_exit — LLVM IR implementation calling exit syscall
        self.emit_verum_os_exit(module)?;

        // Linux no-libc freestanding memory builtins (WeakAny + no-builtins):
        // resolves both explicit allocator/runtime zeroes and any LLVM-lowered
        // llvm.memset/llvm.memcpy/llvm.memmove libcalls under `ld.lld -static`.
        if target_is_linux(module) {
            self.emit_linux_mem_builtins(module)?;
        }
        Ok(())
    }

    /// Emit freestanding `WeakAny` `memset`, `memcpy`, and `memmove` IR bodies
    /// for Linux targets (with `"no-builtins"` so LLVM's loop-idiom pass never
    /// folds the byte loop back into a recursive libcall).
    fn emit_linux_mem_builtins(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let i8_type = ctx.i8_type();
        let no_builtins = ctx.create_string_attribute("no-builtins", "");
        let weak = verum_llvm::module::Linkage::WeakAny;

        // 1. memset(dst: ptr, val: i32, n: i64) -> ptr
        {
            let ty = ptr_type.fn_type(&[ptr_type.into(), i32_type.into(), i64_type.into()], false);
            let func = module
                .get_function("memset")
                .unwrap_or_else(|| module.add_function("memset", ty, Some(weak)));
            if func.count_basic_blocks() == 0 {
                func.set_linkage(weak);
                func.add_attribute(AttributeLoc::Function, no_builtins);
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                let loop_bb = ctx.append_basic_block(func, "loop");
                let body_bb = ctx.append_basic_block(func, "body");
                let done_bb = ctx.append_basic_block(func, "done");
                builder.position_at_end(entry);
                let dst = func.get_nth_param(0).or_internal("memset dst")?.into_pointer_value();
                let val = func.get_nth_param(1).or_internal("memset val")?.into_int_value();
                let n = func.get_nth_param(2).or_internal("memset n")?.into_int_value();
                let byte = builder.build_int_truncate(val, i8_type, "b").or_llvm_err()?;
                builder.build_unconditional_branch(loop_bb).or_llvm_err()?;

                builder.position_at_end(loop_bb);
                let idx = builder.build_phi(i64_type, "i").or_llvm_err()?;
                idx.add_incoming(&[(&i64_type.const_zero(), entry)]);
                let i_val = idx.as_basic_value().into_int_value();
                let cond = builder
                    .build_int_compare(IntPredicate::ULT, i_val, n, "cond")
                    .or_llvm_err()?;
                builder.build_conditional_branch(cond, body_bb, done_bb).or_llvm_err()?;

                builder.position_at_end(body_bb);
                // SAFETY: `i_val < n` bounds the byte offset inside the caller's destination buffer.
                let slot = unsafe {
                    builder
                        .build_gep(i8_type, dst, &[i_val], "slot")
                        .or_llvm_err()?
                };
                builder.build_store(slot, byte).or_llvm_err()?;
                let next_i = builder
                    .build_int_add(i_val, i64_type.const_int(1, false), "next_i")
                    .or_llvm_err()?;
                idx.add_incoming(&[(&next_i, body_bb)]);
                builder.build_unconditional_branch(loop_bb).or_llvm_err()?;

                builder.position_at_end(done_bb);
                builder.build_return(Some(&dst)).or_llvm_err()?;
            }
        }

        // 2. memcpy(dst: ptr, src: ptr, n: i64) -> ptr
        {
            let ty = ptr_type.fn_type(&[ptr_type.into(), ptr_type.into(), i64_type.into()], false);
            let func = module
                .get_function("memcpy")
                .unwrap_or_else(|| module.add_function("memcpy", ty, Some(weak)));
            if func.count_basic_blocks() == 0 {
                func.set_linkage(weak);
                func.add_attribute(AttributeLoc::Function, no_builtins);
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                let loop_bb = ctx.append_basic_block(func, "loop");
                let body_bb = ctx.append_basic_block(func, "body");
                let done_bb = ctx.append_basic_block(func, "done");
                builder.position_at_end(entry);
                let dst = func.get_nth_param(0).or_internal("memcpy dst")?.into_pointer_value();
                let src = func.get_nth_param(1).or_internal("memcpy src")?.into_pointer_value();
                let n = func.get_nth_param(2).or_internal("memcpy n")?.into_int_value();
                builder.build_unconditional_branch(loop_bb).or_llvm_err()?;

                builder.position_at_end(loop_bb);
                let idx = builder.build_phi(i64_type, "i").or_llvm_err()?;
                idx.add_incoming(&[(&i64_type.const_zero(), entry)]);
                let i_val = idx.as_basic_value().into_int_value();
                let cond = builder
                    .build_int_compare(IntPredicate::ULT, i_val, n, "cond")
                    .or_llvm_err()?;
                builder.build_conditional_branch(cond, body_bb, done_bb).or_llvm_err()?;

                builder.position_at_end(body_bb);
                // SAFETY: `i_val < n` bounds the byte offset inside the caller's buffers.
                let s_slot = unsafe { builder.build_gep(i8_type, src, &[i_val], "s").or_llvm_err()? };
                let d_slot = unsafe { builder.build_gep(i8_type, dst, &[i_val], "d").or_llvm_err()? };
                let v = builder.build_load(i8_type, s_slot, "v").or_llvm_err()?;
                builder.build_store(d_slot, v).or_llvm_err()?;
                let next_i = builder
                    .build_int_add(i_val, i64_type.const_int(1, false), "next_i")
                    .or_llvm_err()?;
                idx.add_incoming(&[(&next_i, body_bb)]);
                builder.build_unconditional_branch(loop_bb).or_llvm_err()?;

                builder.position_at_end(done_bb);
                builder.build_return(Some(&dst)).or_llvm_err()?;
            }
        }

        // 3. memmove(dst: ptr, src: ptr, n: i64) -> ptr
        {
            let ty = ptr_type.fn_type(&[ptr_type.into(), ptr_type.into(), i64_type.into()], false);
            let func = module
                .get_function("memmove")
                .unwrap_or_else(|| module.add_function("memmove", ty, Some(weak)));
            if func.count_basic_blocks() == 0 {
                func.set_linkage(weak);
                func.add_attribute(AttributeLoc::Function, no_builtins);
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                let fwd_loop = ctx.append_basic_block(func, "fwd_loop");
                let fwd_body = ctx.append_basic_block(func, "fwd_body");
                let bwd_loop = ctx.append_basic_block(func, "bwd_loop");
                let bwd_body = ctx.append_basic_block(func, "bwd_body");
                let done_bb = ctx.append_basic_block(func, "done");
                builder.position_at_end(entry);
                let dst = func.get_nth_param(0).or_internal("memmove dst")?.into_pointer_value();
                let src = func.get_nth_param(1).or_internal("memmove src")?.into_pointer_value();
                let n = func.get_nth_param(2).or_internal("memmove n")?.into_int_value();
                let d_int = builder.build_ptr_to_int(dst, i64_type, "di").or_llvm_err()?;
                let s_int = builder.build_ptr_to_int(src, i64_type, "si").or_llvm_err()?;
                let go_bwd = builder
                    .build_int_compare(IntPredicate::UGT, d_int, s_int, "go_bwd")
                    .or_llvm_err()?;
                builder.build_conditional_branch(go_bwd, bwd_loop, fwd_loop).or_llvm_err()?;

                builder.position_at_end(fwd_loop);
                let fi = builder.build_phi(i64_type, "fi").or_llvm_err()?;
                fi.add_incoming(&[(&i64_type.const_zero(), entry)]);
                let fi_val = fi.as_basic_value().into_int_value();
                let fcond = builder.build_int_compare(IntPredicate::ULT, fi_val, n, "fc").or_llvm_err()?;
                builder.build_conditional_branch(fcond, fwd_body, done_bb).or_llvm_err()?;

                builder.position_at_end(fwd_body);
                // SAFETY: `fi_val < n` bounds the byte offset inside the caller's buffers.
                let fs = unsafe { builder.build_gep(i8_type, src, &[fi_val], "fs").or_llvm_err()? };
                let fd = unsafe { builder.build_gep(i8_type, dst, &[fi_val], "fd").or_llvm_err()? };
                let fv = builder.build_load(i8_type, fs, "fv").or_llvm_err()?;
                builder.build_store(fd, fv).or_llvm_err()?;
                let fnext = builder.build_int_add(fi_val, i64_type.const_int(1, false), "fn").or_llvm_err()?;
                fi.add_incoming(&[(&fnext, fwd_body)]);
                builder.build_unconditional_branch(fwd_loop).or_llvm_err()?;

                builder.position_at_end(bwd_loop);
                let bi = builder.build_phi(i64_type, "bi").or_llvm_err()?;
                bi.add_incoming(&[(&n, entry)]);
                let bi_val = bi.as_basic_value().into_int_value();
                let bcond = builder
                    .build_int_compare(IntPredicate::UGT, bi_val, i64_type.const_zero(), "bc")
                    .or_llvm_err()?;
                builder.build_conditional_branch(bcond, bwd_body, done_bb).or_llvm_err()?;

                builder.position_at_end(bwd_body);
                let bpos = builder.build_int_sub(bi_val, i64_type.const_int(1, false), "bp").or_llvm_err()?;
                // SAFETY: `0 <= bpos < n` bounds the byte offset inside the caller's buffers.
                let bs = unsafe { builder.build_gep(i8_type, src, &[bpos], "bs").or_llvm_err()? };
                let bd = unsafe { builder.build_gep(i8_type, dst, &[bpos], "bd").or_llvm_err()? };
                let bv = builder.build_load(i8_type, bs, "bv").or_llvm_err()?;
                builder.build_store(bd, bv).or_llvm_err()?;
                bi.add_incoming(&[(&bpos, bwd_body)]);
                builder.build_unconditional_branch(bwd_loop).or_llvm_err()?;

                builder.position_at_end(done_bb);
                builder.build_return(Some(&dst)).or_llvm_err()?;
            }
        }
        Ok(())
    }

    // ========================================================================
    // verum_raw_open3 — thin wrapper for variadic open() on ARM64
    // ========================================================================

    /// verum_raw_open3(path: ptr, flags: i32, mode: i32) -> i64
    ///
    /// Wraps the POSIX `open(path, flags, mode)` call. The key issue is that `open`
    /// is variadic (`int open(const char*, int, ...)`), and on ARM64 the variadic
    /// calling convention puts extra args on the stack instead of registers.
    /// By declaring `open` as variadic here and calling it with 3 args, LLVM
    /// generates the correct ARM64 calling convention.
    /// verum_num_cpus — the ONE CPU-count authority (AOT-NUM-CPUS-LEG-1).
    ///
    /// Tier-0 answers `num_cpus` via the runtime name-intercept; Tier-1
    /// previously lowered the bodiless `core.intrinsics.num_cpus` decl to
    /// a skipped-entry const-0 (available_parallelism() == 0). Per-target,
    /// no-libc:
    ///  - darwin:  sysconf(_SC_NPROCESSORS_ONLN = 58) via libSystem
    ///    (allowed boundary), clamped to >= 1;
    ///  - linux:   direct SYS_sched_getaffinity (x86_64 204 / aarch64
    ///    123) over a zeroed 128-byte mask, popcount of the mask words,
    ///    an invalid query result raises the configured runtime panic (no libc);
    ///  - other:   unavailable until an actual CPU query is implemented.
    fn emit_num_cpus(
        &self, module: &Module<'ctx>,
        intrinsics: &mut super::native_intrinsic::NativeIntrinsicImplementations<'ctx>,
    ) -> super::error::Result<()> {
        if !target_is_darwin(module) && !target_is_linux(module) {
            // There is no CPU-query implementation for this target. Leave the
            // intrinsic unavailable instead of registering a fabricated count.
            return Ok(());
        }
        let ctx = self.context;
        let i64_type = ctx.i64_type();

        let fn_type = i64_type.fn_type(&[], false);
        let func = self.get_or_declare_fn(module, "verum_num_cpus", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let raw_count: verum_llvm::values::IntValue = if target_is_darwin(module) {
            let sysconf_fn = self.get_or_declare_fn(
                module,
                "sysconf",
                i64_type.fn_type(&[i64_type.into()], false),
            );
            // _SC_NPROCESSORS_ONLN = 58 on darwin.
            builder
                .build_call(sysconf_fn, &[i64_type.const_int(58, false).into()], "ncpu")
                .or_llvm_err()?
                .basic_value_or("sysconf: expected return value")?
                .into_int_value()
        } else if target_is_linux(module) {
            // Direct-syscall wrapper from the canonical registry.
            self.emit_libc_free_socket_wrapper(module, "sched_getaffinity", 204, 123)?;
            let aff_fn = module
                .get_function("sched_getaffinity")
                .or_internal("sched_getaffinity wrapper missing after emit")?;
            // Zeroed 16-word (128-byte) cpu mask on the stack.
            let mask_ty = i64_type.array_type(16);
            let mask = builder.build_alloca(mask_ty, "cpu_mask").or_llvm_err()?;
            let mut word_ptrs = Vec::with_capacity(16);
            for i in 0..16u64 {
                // SAFETY: constant in-bounds indices into the [16 x i64]
                // stack allocation created above.
                let wp = unsafe {
                    builder
                        .build_in_bounds_gep(
                            mask_ty,
                            mask,
                            &[i64_type.const_zero(), i64_type.const_int(i, false)],
                            &format!("mask_w{}", i),
                        )
                        .or_llvm_err()?
                };
                builder.build_store(wp, i64_type.const_zero()).or_llvm_err()?;
                word_ptrs.push(wp);
            }
            let rc = builder
                .build_call(
                    aff_fn,
                    &[
                        i64_type.const_zero().into(),
                        i64_type.const_int(128, false).into(),
                        mask.into(),
                    ],
                    "aff_rc",
                )
                .or_llvm_err()?
                .basic_value_or("sched_getaffinity: expected return value")?
                .into_int_value();
            let ctpop = self.get_or_declare_fn(
                module,
                "llvm.ctpop.i64",
                i64_type.fn_type(&[i64_type.into()], false),
            );
            let mut sum = i64_type.const_zero();
            for (i, wp) in word_ptrs.iter().enumerate() {
                let w = builder
                    .build_load(i64_type, *wp, &format!("w{}", i))
                    .or_llvm_err()?
                    .into_int_value();
                let bits = builder
                    .build_call(ctpop, &[w.into()], &format!("pop{}", i))
                    .or_llvm_err()?
                    .basic_value_or("ctpop: expected return value")?
                    .into_int_value();
                sum = builder
                    .build_int_add(sum, bits, &format!("sum{}", i))
                    .or_llvm_err()?;
            }
            // rc < 0 (syscall error) => raw 0, rejected below.
            let rc_ok = builder
                .build_int_compare(IntPredicate::SGE, rc, i64_type.const_zero(), "aff_ok")
                .or_llvm_err()?;
            builder
                .build_select(rc_ok, sum, i64_type.const_zero(), "ncpu_raw")
                .or_llvm_err()?
                .into_int_value()
        } else {
            unreachable!("supported CPU-query targets checked before emission")
        };

        let valid = builder.build_int_compare(
            IntPredicate::SGT, raw_count, i64_type.const_zero(), "valid_cpu_count",
        ).or_llvm_err()?;
        let success = ctx.append_basic_block(func, "query_succeeded");
        let failure = ctx.append_basic_block(func, "query_failed");
        builder.build_conditional_branch(valid, success, failure).or_llvm_err()?;
        builder.position_at_end(failure);
        self.emit_runtime_failure(module, &builder, "Unable to determine available processor count")?;
        builder.position_at_end(success);
        builder.build_return(Some(&raw_count)).or_llvm_err()?;
        let intrinsic = verum_vbc::intrinsics::lookup_intrinsic("num_cpus")
            .or_internal("num_cpus intrinsic registration is missing")?;
        intrinsics.register(intrinsic.intrinsic, func, fn_type)?;
        Ok(())
    }

    /// Fail through the configured panic policy instead of inventing a value.
    fn emit_runtime_failure(
        &self, module: &Module<'ctx>, builder: &verum_llvm::builder::Builder<'ctx>,
        message: &str,
    ) -> super::error::Result<()> {
        let ctx = self.context;
        let pointer = ctx.ptr_type(AddressSpace::default());
        let message_pointer = builder.build_global_string_ptr(message, "runtime_failure")
            .or_llvm_err()?;
        let panic = self.get_or_declare_fn(module, "verum_panic", ctx.void_type().fn_type(
            &[pointer.into(), ctx.i64_type().into(), pointer.into(), ctx.i32_type().into()], false,
        ));
        builder.build_call(panic, &[
            message_pointer.as_pointer_value().into(),
            ctx.i64_type().const_int(message.len() as u64, false).into(),
            pointer.const_null().into(), ctx.i32_type().const_zero().into(),
        ], "").or_llvm_err()?;
        builder.build_unreachable().or_llvm_err()?;
        Ok(())
    }

    fn emit_raw_open3(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[ptr_type.into(), i64_type.into(), i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_raw_open3", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let path = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let flags = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let mode = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();

        // TARGET-triple dispatch — direct SYS_openat inline syscall on Linux
        // (zero libc `syscall` dependency; works on both x86_64 and aarch64),
        // libSystem `syscall(SYS_open, ...)` on Darwin.
        if target_is_linux(module) {
            let sys_openat: u64 = if target_is_aarch64(module) { 56 } else { 257 };
            let at_fdcwd = i64_type.const_int((-100i64) as u64, false);
            let path_i64 = builder
                .build_ptr_to_int(path, i64_type, "path_i64")
                .or_llvm_err()?;
            let raw_fd = self.emit_linux_syscall(
                &builder,
                module,
                sys_openat,
                &[at_fdcwd, path_i64, flags, mode],
            )?;
            let is_err = builder
                .build_int_compare(
                    IntPredicate::SLT,
                    raw_fd,
                    i64_type.const_zero(),
                    "open_err",
                )
                .or_llvm_err()?;
            let fd = builder
                .build_select(is_err, i64_type.const_all_ones(), raw_fd, "fd")
                .or_llvm_err()?
                .into_int_value();
            builder.build_return(Some(&fd)).or_llvm_err()?;
            return Ok(());
        }

        let ft = i64_type.fn_type(&[i64_type.into()], true);
        let syscall_fn = super::error::get_or_declare_function(module, "syscall", ft);
        let sys_open = i64_type.const_int(0x2000005, false);

        let fd_i32 = builder
            .build_call(
                syscall_fn,
                &[sys_open.into(), path.into(), flags.into(), mode.into()],
                "fd",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();

        // Sign-extend i32 fd to i64 (preserves -1 for errors)
        let fd_i64 = builder
            .build_int_s_extend(fd_i32, i64_type, "fd64")
            .or_llvm_err()?;
        builder.build_return(Some(&fd_i64)).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // Allocator — pure LLVM IR (replaces C verum_alloc)
    // ========================================================================
    //

    // Arena allocator with spinlock + free-lists.
    // Same algorithm as verum_platform.c but in LLVM IR.
    //

    // Global state:
    //  @verum_arena_ptr = global ptr null ; current arena block
    //  @verum_arena_used = global i64 0 ; bytes used in current arena
    //  @verum_arena_size = global i64 0 ; total size of current arena
    //  @verum_alloc_lock = global i32 0 ; spinlock (0=free, 1=locked)
    //  @verum_free_lists = global [8 x ptr] zeroinitializer

    /// Emit the full allocator as LLVM IR — no C code needed.
    ///
    /// Algorithm: size-class freelist allocator with mmap-backed arena
    /// fallback. 9 power-of-two size classes (16, 32, 64, 128, 256,
    /// 512, 1024, 2048, 4096). Each class has a Treiber-stack
    /// freelist; deallocations push to the matching class, allocations
    /// pop. On freelist miss, the request is bump-allocated from a
    /// 2 MB mmap arena. Allocations larger than 4 KB skip freelist
    /// entirely and go straight to the bump path.
    ///
    /// Global state (LLVM global variables):
    ///  @__verum_arena_base : ptr — base of current arena block
    ///  @__verum_arena_ptr : ptr — next free byte in arena
    ///  @__verum_arena_end : ptr — end of current arena block
    ///  @__verum_alloc_lock : i32 — spinlock (0=free, 1=locked)
    ///  @__verum_freelist_heads : [9 x ptr] — per-class freelist heads
    ///
    /// Size class formula: class = max(0, 64 - ctlz(size-1) - 4)
    ///   size <= 16  → class 0 (alloc 16)
    ///   size 17–32  → class 1 (alloc 32)
    ///   ...
    ///   size 2049–4096 → class 8 (alloc 4096)
    ///   size > 4096 → bump-only, no freelist
    ///
    /// All paths preserve the "verum_alloc returns zeroed memory"
    /// invariant — bump path memsets fresh bytes; freelist hits
    /// memset recycled blocks.
    ///
    /// Concurrency: the existing `__verum_alloc_lock` spinlock
    /// serialises bump-arena AND freelist push/pop. Per-class
    /// lock-free Treiber-stack would scale better but introduces
    /// ABA hazards; for now correctness over throughput.
    fn emit_allocator(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let i1_type = ctx.bool_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let i8_type = ctx.i8_type();

        const NUM_SIZE_CLASSES: u32 = 9; // 16, 32, 64, ..., 4096
        const LARGE_THRESHOLD: u64 = 4096;

        // ---- Global variables ----
        let arena_base = module.add_global(ptr_type, None, "__verum_arena_base");
        arena_base.set_initializer(&ptr_type.const_null());
        arena_base.set_linkage(verum_llvm::module::Linkage::Internal);

        let arena_ptr_global = module.add_global(ptr_type, None, "__verum_arena_ptr");
        arena_ptr_global.set_initializer(&ptr_type.const_null());
        arena_ptr_global.set_linkage(verum_llvm::module::Linkage::Internal);

        let arena_end = module.add_global(ptr_type, None, "__verum_arena_end");
        arena_end.set_initializer(&ptr_type.const_null());
        arena_end.set_linkage(verum_llvm::module::Linkage::Internal);

        let alloc_lock = module.add_global(i32_type, None, "__verum_alloc_lock");
        alloc_lock.set_initializer(&i32_type.const_zero());
        alloc_lock.set_linkage(verum_llvm::module::Linkage::Internal);

        let freelist_array_type = ptr_type.array_type(NUM_SIZE_CLASSES);
        let freelist_heads = module.add_global(freelist_array_type, None, "__verum_freelist_heads");
        freelist_heads.set_initializer(&freelist_array_type.const_zero());
        freelist_heads.set_linkage(verum_llvm::module::Linkage::Internal);

        // ---- ctlz intrinsic declaration ----
        let fn_type = i64_type.fn_type(&[i64_type.into(), i1_type.into()], false);
        let ctlz_fn = super::error::get_or_declare_function(module, "llvm.ctlz.i64", fn_type);

        // ---- verum_alloc(size: i64) -> ptr ----
        let alloc_fn_type = ptr_type.fn_type(&[i64_type.into()], false);
        let alloc_fn = if let Some(f) = module.get_function("verum_alloc") {
            if f.count_basic_blocks() > 0 {
                return Ok(());
            }
            f
        } else {
            module.add_function("verum_alloc", alloc_fn_type, None)
        };

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(alloc_fn, "entry");
        let large_path = ctx.append_basic_block(alloc_fn, "large_path");
        let large_ok = ctx.append_basic_block(alloc_fn, "large_ok");
        let large_fail = ctx.append_basic_block(alloc_fn, "large_fail");
        let small_path = ctx.append_basic_block(alloc_fn, "small_path");
        let acquire_lock = ctx.append_basic_block(alloc_fn, "acquire_lock");
        let lock_acquired = ctx.append_basic_block(alloc_fn, "lock_acquired");
        let try_freelist = ctx.append_basic_block(alloc_fn, "try_freelist");
        let freelist_hit = ctx.append_basic_block(alloc_fn, "freelist_hit");
        let try_bump = ctx.append_basic_block(alloc_fn, "try_bump");
        let check_space = ctx.append_basic_block(alloc_fn, "check_space");
        let bump_ok = ctx.append_basic_block(alloc_fn, "bump_ok");
        let need_new_arena = ctx.append_basic_block(alloc_fn, "need_new_arena");
        let new_arena_ok = ctx.append_basic_block(alloc_fn, "new_arena_ok");
        let alloc_fail = ctx.append_basic_block(alloc_fn, "alloc_fail");

        let size_param = alloc_fn
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let arena_size_const = i64_type.const_int(2 * 1024 * 1024, false);

        // ---- entry: classify large vs small ----
        builder.position_at_end(entry);
        let large_threshold = i64_type.const_int(LARGE_THRESHOLD, false);
        let is_large = builder
            .build_int_compare(IntPredicate::UGT, size_param, large_threshold, "is_large")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_large, large_path, small_path)
            .or_llvm_err()?;

        // ---- large_path: page-align and call verum_os_alloc directly ----
        // Bypass arena entirely: large allocations get their own
        // mmap, so verum_dealloc(ptr, size) can munmap them later.
        builder.position_at_end(large_path);
        let max_large_size = i64_type.const_int(u64::MAX - 4095, false);
        let large_overflow = builder
            .build_int_compare(IntPredicate::UGT, size_param, max_large_size, "large_ovf")
            .or_llvm_err()?;
        let large_alloc = ctx.append_basic_block(alloc_fn, "large_alloc");
        builder
            .build_conditional_branch(large_overflow, large_fail, large_alloc)
            .or_llvm_err()?;
        builder.position_at_end(large_alloc);
        let page_align_minus_one = i64_type.const_int(4095, false);
        let neg_page_align = i64_type.const_int(!4095u64, false);
        let large_plus_page = builder
            .build_int_add(size_param, page_align_minus_one, "large_plus_page")
            .or_llvm_err()?;
        let large_page_size = builder
            .build_and(large_plus_page, neg_page_align, "large_page_size")
            .or_llvm_err()?;
        let os_alloc_for_large = module.get_function("verum_os_alloc").unwrap_or_else(|| {
            module.add_function(
                "verum_os_alloc",
                ptr_type.fn_type(&[i64_type.into()], false),
                None,
            )
        });
        let large_block = builder
            .build_call(os_alloc_for_large, &[large_page_size.into()], "large_block")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        let large_block_i64 = builder
            .build_ptr_to_int(large_block, i64_type, "large_blk_i64")
            .or_llvm_err()?;
        let large_block_not_null = builder
            .build_int_compare(IntPredicate::NE, large_block_i64, i64_type.const_zero(), "lb_ok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(large_block_not_null, large_ok, large_fail)
            .or_llvm_err()?;

        // ---- large_ok: zero memory and return ----
        builder.position_at_end(large_ok);
        if target_is_linux(module) {
            if let Some(memset_fn) = module.get_function("memset") {
                builder
                    .build_call(
                        memset_fn,
                        &[
                            large_block.into(),
                            i32_type.const_zero().into(),
                            large_page_size.into(),
                        ],
                        "",
                    )
                    .or_llvm_err()?;
            }
        } else {
            builder
                .build_memset(large_block, 1, i8_type.const_zero(), large_page_size)
                .or_llvm_err()?;
        }
        builder.build_return(Some(&large_block)).or_llvm_err()?;

        // ---- large_fail: return null (no lock to release on this path) ----
        builder.position_at_end(large_fail);
        builder
            .build_return(Some(&ptr_type.const_null()))
            .or_llvm_err()?;

        // ---- small_path: compute size class ----
        builder.position_at_end(small_path);
        // Clamp size == 0 to 1 so `size - 1` never underflows to u64::MAX
        // (which would yield class = 60 and index OOB into __verum_freelist_heads[9]).
        let one_i64 = i64_type.const_int(1, false);
        let size_is_zero = builder
            .build_int_compare(IntPredicate::EQ, size_param, i64_type.const_zero(), "size_is_zero")
            .or_llvm_err()?;
        let clamped_size = builder
            .build_select(size_is_zero, one_i64, size_param, "clamped_size")
            .or_llvm_err()?
            .into_int_value();
        // size_minus_one = clamped_size - 1; ctlz(0) = 64 (is_zero_undef=false)
        let size_minus_one = builder
            .build_int_sub(clamped_size, one_i64, "size_minus_one")
            .or_llvm_err()?;
        let ctlz_call = builder
            .build_call(
                ctlz_fn,
                &[size_minus_one.into(), i1_type.const_zero().into()],
                "ctlz",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        // shift = 64 - ctlz
        let shift = builder
            .build_int_sub(i64_type.const_int(64, false), ctlz_call, "shift")
            .or_llvm_err()?;
        // class_signed = shift - 4
        let four = i64_type.const_int(4, false);
        let class_signed = builder
            .build_int_sub(shift, four, "class_signed")
            .or_llvm_err()?;
        // class = max(0, class_signed) — for size <= 16, class_signed underflows
        let is_neg = builder
            .build_int_compare(IntPredicate::SLT, class_signed, i64_type.const_zero(), "is_neg")
            .or_llvm_err()?;
        let class = builder
            .build_select(is_neg, i64_type.const_zero(), class_signed, "class")
            .or_llvm_err()?
            .into_int_value();
        // alloc_size = 16 << class
        let small_alloc_size = builder
            .build_left_shift(i64_type.const_int(16, false), class, "small_alloc_size")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(acquire_lock)
            .or_llvm_err()?;

        // ---- acquire_lock: small-path-only — CAS spinlock, then try freelist ----
        // (Large allocations went straight to verum_os_alloc above and never
        // reach this block, so the PHIs for is_large/class are not needed.)
        builder.position_at_end(acquire_lock);
        let final_size = small_alloc_size;
        let class_idx = class;

        let lock_ptr = alloc_lock.as_pointer_value();
        let zero_i32 = i32_type.const_zero();
        let one_i32 = i32_type.const_int(1, false);
        let cas_result = builder
            .build_cmpxchg(
                lock_ptr,
                zero_i32,
                one_i32,
                verum_llvm::AtomicOrdering::Acquire,
                verum_llvm::AtomicOrdering::Monotonic,
            )
            .or_llvm_err()?;
        let cas_success = builder
            .build_extract_value(cas_result, 1, "cas_ok")
            .or_llvm_err()?
            .into_int_value();
        builder
            .build_conditional_branch(cas_success, lock_acquired, acquire_lock)
            .or_llvm_err()?;

        // ---- lock_acquired: small-path goes straight to try_freelist ----
        builder.position_at_end(lock_acquired);
        builder
            .build_unconditional_branch(try_freelist)
            .or_llvm_err()?;

        // ---- try_freelist: load head; if non-null, pop and return ----
        builder.position_at_end(try_freelist);
        // head_slot = &__verum_freelist_heads[class_idx]
        // SAFETY: GEP into freelist array; class_idx is bounded to [0, NUM_SIZE_CLASSES) by ctlz formula clamped at small path
        let head_slot = unsafe {
            builder
                .build_in_bounds_gep(
                    freelist_array_type,
                    freelist_heads.as_pointer_value(),
                    &[i64_type.const_zero(), class_idx],
                    "head_slot",
                )
                .or_llvm_err()?
        };
        let head_node = builder
            .build_load(ptr_type, head_slot, "head_node")
            .or_llvm_err()?
            .into_pointer_value();
        let head_i64 = builder
            .build_ptr_to_int(head_node, i64_type, "head_i64")
            .or_llvm_err()?;
        let head_is_null = builder
            .build_int_compare(IntPredicate::EQ, head_i64, i64_type.const_zero(), "head_null")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(head_is_null, try_bump, freelist_hit)
            .or_llvm_err()?;

        // ---- freelist_hit: head_slot ← *head_node; release lock; memset; return head_node ----
        builder.position_at_end(freelist_hit);
        let next_node = builder
            .build_load(ptr_type, head_node, "next_node")
            .or_llvm_err()?
            .into_pointer_value();
        builder.build_store(head_slot, next_node).or_llvm_err()?;
        let unlock = builder.build_store(lock_ptr, zero_i32).or_llvm_err()?;
        let _ = unlock.set_alignment(4);
        let _ = unlock.set_atomic_ordering(verum_llvm::AtomicOrdering::Release);
        if target_is_linux(module) {
            if let Some(memset_fn) = module.get_function("memset") {
                builder
                    .build_call(
                        memset_fn,
                        &[
                            head_node.into(),
                            i32_type.const_zero().into(),
                            final_size.into(),
                        ],
                        "",
                    )
                    .or_llvm_err()?;
            }
        } else {
            builder
                .build_memset(head_node, 1, i8_type.const_zero(), final_size)
                .or_llvm_err()?;
        }
        builder.build_return(Some(&head_node)).or_llvm_err()?;

        // ---- try_bump: check arena initialized (non-null) before arithmetic/GEP ----
        // Never emit an `inbounds` GEP on a possibly-null or potentially-OOB
        // pointer: LLVM produces `poison` for null/OOB `inbounds` GEPs, which
        // turns `and`/`br` into UB under -O2 and lets LLVM fold away null/bounds checks.
        builder.position_at_end(try_bump);
        let cur_ptr = builder
            .build_load(ptr_type, arena_ptr_global.as_pointer_value(), "cur_ptr")
            .or_llvm_err()?
            .into_pointer_value();
        let cur_i64 = builder
            .build_ptr_to_int(cur_ptr, i64_type, "cur_i64")
            .or_llvm_err()?;
        let ptr_not_null = builder
            .build_int_compare(IntPredicate::NE, cur_i64, i64_type.const_zero(), "not_null")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(ptr_not_null, check_space, need_new_arena)
            .or_llvm_err()?;

        // ---- check_space: cur_ptr != null and cur_ptr <= cur_end; check remaining bytes ----
        builder.position_at_end(check_space);
        let cur_end = builder
            .build_load(ptr_type, arena_end.as_pointer_value(), "cur_end")
            .or_llvm_err()?
            .into_pointer_value();
        let end_i64 = builder
            .build_ptr_to_int(cur_end, i64_type, "end_i64")
            .or_llvm_err()?;
        let avail = builder
            .build_int_sub(end_i64, cur_i64, "avail")
            .or_llvm_err()?;
        let fits = builder
            .build_int_compare(IntPredicate::UGE, avail, final_size, "fits")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(fits, bump_ok, need_new_arena)
            .or_llvm_err()?;

        // ---- bump_ok: advance arena_ptr (proven in-bounds), release lock, memset, return ----
        builder.position_at_end(bump_ok);
        // SAFETY: cur_ptr is non-null (try_bump) and end_i64 - cur_i64 >= final_size (check_space).
        let new_ptr = unsafe {
            builder
                .build_in_bounds_gep(i8_type, cur_ptr, &[final_size], "new_ptr")
                .or_llvm_err()?
        };
        builder
            .build_store(arena_ptr_global.as_pointer_value(), new_ptr)
            .or_llvm_err()?;
        let unlock = builder.build_store(lock_ptr, zero_i32).or_llvm_err()?;
        let _ = unlock.set_alignment(4);
        let _ = unlock.set_atomic_ordering(verum_llvm::AtomicOrdering::Release);
        if target_is_linux(module) {
            if let Some(memset_fn) = module.get_function("memset") {
                builder
                    .build_call(
                        memset_fn,
                        &[
                            cur_ptr.into(),
                            i32_type.const_zero().into(),
                            final_size.into(),
                        ],
                        "",
                    )
                    .or_llvm_err()?;
            }
        } else {
            builder
                .build_memset(cur_ptr, 1, i8_type.const_zero(), final_size)
                .or_llvm_err()?;
        }
        builder.build_return(Some(&cur_ptr)).or_llvm_err()?;

        // ---- need_new_arena: allocate new block via OS ----
        builder.position_at_end(need_new_arena);
        let os_alloc = module.get_function("verum_os_alloc").unwrap_or_else(|| {
            module.add_function(
                "verum_os_alloc",
                ptr_type.fn_type(&[i64_type.into()], false),
                None,
            )
        });
        let new_block = builder
            .build_call(os_alloc, &[arena_size_const.into()], "new_block")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        let block_not_null = builder
            .build_int_compare(
                IntPredicate::NE,
                builder
                    .build_ptr_to_int(new_block, i64_type, "blk_i64")
                    .or_llvm_err()?,
                i64_type.const_zero(),
                "blk_ok",
            )
            .or_llvm_err()?;
        builder
            .build_conditional_branch(block_not_null, new_arena_ok, alloc_fail)
            .or_llvm_err()?;

        // ---- new_arena_ok: set up new arena and retry bump ----
        builder.position_at_end(new_arena_ok);
        builder
            .build_store(arena_base.as_pointer_value(), new_block)
            .or_llvm_err()?;
        builder
            .build_store(arena_ptr_global.as_pointer_value(), new_block)
            .or_llvm_err()?;
        // SAFETY: GEP to compute end of newly mmap'd arena block; offset = arena size
        let new_end = unsafe {
            builder
                .build_in_bounds_gep(i8_type, new_block, &[arena_size_const], "new_end")
                .or_llvm_err()?
        };
        builder
            .build_store(arena_end.as_pointer_value(), new_end)
            .or_llvm_err()?;
        builder.build_unconditional_branch(try_bump).or_llvm_err()?;

        // ---- alloc_fail: release lock, return null ----
        builder.position_at_end(alloc_fail);
        let unlock = builder.build_store(lock_ptr, zero_i32).or_llvm_err()?;
        let _ = unlock.set_alignment(4);
        let _ = unlock.set_atomic_ordering(verum_llvm::AtomicOrdering::Release);
        builder
            .build_return(Some(&ptr_type.const_null()))
            .or_llvm_err()?;

        // ---- verum_alloc_zeroed: thin wrapper (alloc already zeroes) ----
        let alloc_zeroed_fn_type = ptr_type.fn_type(&[i64_type.into()], false);
        let alloc_zeroed_fn = if let Some(f) = module.get_function("verum_alloc_zeroed") {
            if f.count_basic_blocks() > 0 {
                return Ok(());
            }
            f
        } else {
            module.add_function("verum_alloc_zeroed", alloc_zeroed_fn_type, None)
        };
        let az_entry = ctx.append_basic_block(alloc_zeroed_fn, "entry");
        builder.position_at_end(az_entry);
        let az_size = alloc_zeroed_fn
            .get_first_param()
            .or_internal("missing first param")?;
        let az_result = builder
            .build_call(alloc_fn, &[az_size.into()], "az_ptr")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&az_result)).or_llvm_err()?;

        // ---- verum_dealloc(ptr, size): push to size-class freelist ----
        let dealloc_fn_type = void_type.fn_type(&[ptr_type.into(), i64_type.into()], false);
        let dealloc_fn = if let Some(f) = module.get_function("verum_dealloc") {
            if f.count_basic_blocks() > 0 {
                return Ok(());
            }
            f
        } else {
            module.add_function("verum_dealloc", dealloc_fn_type, None)
        };

        let d_entry = ctx.append_basic_block(dealloc_fn, "entry");
        let d_large = ctx.append_basic_block(dealloc_fn, "d_large");
        let d_small = ctx.append_basic_block(dealloc_fn, "d_small");
        let d_acquire = ctx.append_basic_block(dealloc_fn, "d_acquire");
        let d_locked = ctx.append_basic_block(dealloc_fn, "d_locked");
        let d_done = ctx.append_basic_block(dealloc_fn, "d_done");

        let dealloc_ptr_param = dealloc_fn
            .get_first_param()
            .or_internal("dealloc missing param 0")?
            .into_pointer_value();
        let dealloc_size_param = dealloc_fn
            .get_nth_param(1)
            .or_internal("dealloc missing param 1")?
            .into_int_value();

        // ---- d_entry: null-ptr guard + size classification ----
        builder.position_at_end(d_entry);
        let dptr_i64 = builder
            .build_ptr_to_int(dealloc_ptr_param, i64_type, "dptr_i64")
            .or_llvm_err()?;
        let dptr_null = builder
            .build_int_compare(IntPredicate::EQ, dptr_i64, i64_type.const_zero(), "dptr_null")
            .or_llvm_err()?;
        // null ptr → return immediately
        let d_check_size = ctx.append_basic_block(dealloc_fn, "d_check_size");
        builder
            .build_conditional_branch(dptr_null, d_done, d_check_size)
            .or_llvm_err()?;

        builder.position_at_end(d_check_size);
        let d_is_large = builder
            .build_int_compare(IntPredicate::UGT, dealloc_size_param, large_threshold, "d_large_q")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(d_is_large, d_large, d_small)
            .or_llvm_err()?;

        // ---- d_large: page-align size + munmap via verum_os_free ----
        // Mirrors large_path in verum_alloc which page-aligns and
        // mmaps directly.  Caller must pass the SAME logical size
        // they passed to verum_alloc; we round it up to the page
        // boundary the same way.
        builder.position_at_end(d_large);
        let d_max_large = i64_type.const_int(u64::MAX - 4095, false);
        let d_large_ovf = builder
            .build_int_compare(IntPredicate::UGT, dealloc_size_param, d_max_large, "d_large_ovf")
            .or_llvm_err()?;
        let d_large_free = ctx.append_basic_block(dealloc_fn, "d_large_free");
        builder
            .build_conditional_branch(d_large_ovf, d_done, d_large_free)
            .or_llvm_err()?;
        builder.position_at_end(d_large_free);
        let d_page_minus_one = i64_type.const_int(4095, false);
        let d_neg_page = i64_type.const_int(!4095u64, false);
        let d_plus_page = builder
            .build_int_add(dealloc_size_param, d_page_minus_one, "d_plus_page")
            .or_llvm_err()?;
        let d_page_size = builder
            .build_and(d_plus_page, d_neg_page, "d_page_size")
            .or_llvm_err()?;
        let os_free = module.get_function("verum_os_free").unwrap_or_else(|| {
            module.add_function(
                "verum_os_free",
                void_type.fn_type(&[ptr_type.into(), i64_type.into()], false),
                None,
            )
        });
        builder
            .build_call(
                os_free,
                &[dealloc_ptr_param.into(), d_page_size.into()],
                "",
            )
            .or_llvm_err()?;
        builder.build_unconditional_branch(d_done).or_llvm_err()?;

        // ---- d_small: compute class index ----
        builder.position_at_end(d_small);
        let d_size_is_zero = builder
            .build_int_compare(IntPredicate::EQ, dealloc_size_param, i64_type.const_zero(), "d_size_zero")
            .or_llvm_err()?;
        let d_clamped_size = builder
            .build_select(d_size_is_zero, one_i64, dealloc_size_param, "d_clamped_size")
            .or_llvm_err()?
            .into_int_value();
        let d_size_minus_one = builder
            .build_int_sub(d_clamped_size, one_i64, "d_size_m1")
            .or_llvm_err()?;
        let d_ctlz = builder
            .build_call(
                ctlz_fn,
                &[d_size_minus_one.into(), i1_type.const_zero().into()],
                "d_ctlz",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let d_shift = builder
            .build_int_sub(i64_type.const_int(64, false), d_ctlz, "d_shift")
            .or_llvm_err()?;
        let d_class_signed = builder
            .build_int_sub(d_shift, four, "d_class_signed")
            .or_llvm_err()?;
        let d_is_neg = builder
            .build_int_compare(IntPredicate::SLT, d_class_signed, i64_type.const_zero(), "d_neg")
            .or_llvm_err()?;
        let d_class = builder
            .build_select(d_is_neg, i64_type.const_zero(), d_class_signed, "d_class")
            .or_llvm_err()?
            .into_int_value();
        builder.build_unconditional_branch(d_acquire).or_llvm_err()?;

        // ---- d_acquire: CAS spinlock ----
        builder.position_at_end(d_acquire);
        let d_cas = builder
            .build_cmpxchg(
                lock_ptr,
                zero_i32,
                one_i32,
                verum_llvm::AtomicOrdering::Acquire,
                verum_llvm::AtomicOrdering::Monotonic,
            )
            .or_llvm_err()?;
        let d_cas_ok = builder
            .build_extract_value(d_cas, 1, "d_cas_ok")
            .or_llvm_err()?
            .into_int_value();
        builder
            .build_conditional_branch(d_cas_ok, d_locked, d_acquire)
            .or_llvm_err()?;

        // ---- d_locked: push ptr onto freelist[class] ----
        builder.position_at_end(d_locked);
        // d_head_slot = &__verum_freelist_heads[d_class]
        // SAFETY: GEP into freelist array; d_class clamped to [0, NUM_SIZE_CLASSES)
        let d_head_slot = unsafe {
            builder
                .build_in_bounds_gep(
                    freelist_array_type,
                    freelist_heads.as_pointer_value(),
                    &[i64_type.const_zero(), d_class],
                    "d_head_slot",
                )
                .or_llvm_err()?
        };
        let old_head = builder
            .build_load(ptr_type, d_head_slot, "old_head")
            .or_llvm_err()?
            .into_pointer_value();
        // *ptr = old_head — store the previous head into the freed block's first 8 bytes
        builder
            .build_store(dealloc_ptr_param, old_head)
            .or_llvm_err()?;
        // freelist_heads[class] = ptr
        builder
            .build_store(d_head_slot, dealloc_ptr_param)
            .or_llvm_err()?;
        // Release lock
        let d_unlock = builder.build_store(lock_ptr, zero_i32).or_llvm_err()?;
        let _ = d_unlock.set_alignment(4);
        let _ = d_unlock.set_atomic_ordering(verum_llvm::AtomicOrdering::Release);
        builder.build_unconditional_branch(d_done).or_llvm_err()?;

        // ---- d_done: return ----
        builder.position_at_end(d_done);
        builder.build_return(None).or_llvm_err()?;

        Ok(())
    }

    // ========================================================================
    // Entry point — emitted as LLVM IR (replaces C main/_start)
    // ========================================================================

    // ========================================================================
    // OS primitives — LLVM IR implementations
    // ========================================================================

    /// verum_os_alloc(size: i64) -> ptr
    ///
    /// Platform-specific memory allocation without libc:
    ///  Unix: mmap(NULL, size, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANON, -1, 0)
    ///  Windows: VirtualAlloc(NULL, size, MEM_COMMIT|MEM_RESERVE, PAGE_READWRITE)
    fn emit_verum_os_alloc(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        if module
            .get_function("verum_os_alloc")
            .map_or(false, |f| f.count_basic_blocks() > 0)
        {
            return Ok(());
        }
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = ptr_type.fn_type(&[i64_type.into()], false);
        let func = super::error::get_or_declare_function(module, "verum_os_alloc", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let size = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();

        // TARGET-triple dispatch — never host `#[cfg]`.
        if target_is_windows(module) {
            // VirtualAlloc(NULL, size, MEM_COMMIT|MEM_RESERVE=0x3000, PAGE_READWRITE=0x04)
            let virtual_alloc = module.get_function("VirtualAlloc").unwrap_or_else(|| {
                let va_type = ptr_type.fn_type(
                    &[
                        ptr_type.into(), // lpAddress
                        i64_type.into(), // dwSize
                        i32_type.into(), // flAllocationType
                        i32_type.into(), // flProtect
                    ],
                    false,
                );
                let f = module.add_function("VirtualAlloc", va_type, None);
                // Mark as dllimport from kernel32.dll
                f.add_attribute(
                    AttributeLoc::Function,
                    ctx.create_string_attribute("dllimport", ""),
                );
                f
            });

            let result = builder
                .build_call(
                    virtual_alloc,
                    &[
                        ptr_type.const_null().into(),             // lpAddress = NULL
                        size.into(),                              // dwSize = size
                        i32_type.const_int(0x3000, false).into(), // MEM_COMMIT | MEM_RESERVE
                        i32_type.const_int(0x04, false).into(),   // PAGE_READWRITE
                    ],
                    "va_result",
                )
                .or_llvm_err()?
            .basic_value_or("expected basic value")?;

            let result_ptr = match result {
                BasicValueEnum::PointerValue(p) => p,
                _ => ptr_type.const_null(),
            };
            builder.build_return(Some(&result_ptr)).or_llvm_err()?;
        } else {
            use verum_common::os_memory::{MAP_PRIVATE, PROT_READ, PROT_WRITE, darwin, linux};
            let linux_target = target_is_linux(module);
            let flags = MAP_PRIVATE | if linux_target { linux::MAP_ANONYMOUS } else { darwin::MAP_ANONYMOUS };
            let args = [i64_type.const_zero(), size, i64_type.const_int((PROT_READ | PROT_WRITE) as u64, false),
                i64_type.const_int(flags as u64, false), i64_type.const_all_ones(), i64_type.const_zero()];
            let (raw, failed) = if linux_target {
                let raw = super::syscall_registry::emit_named_linux_syscall(&builder, self.context, module, "SYS_MMAP", &args)?;
                // Linux encodes errors in the final 4095 machine words.
                let failed = builder.build_int_compare(IntPredicate::UGE, raw, i64_type.const_int((-4095i64) as u64, false), "mmap_errno").or_llvm_err()?;
                (raw, failed)
            } else {
                let mmap = super::error::get_or_declare_function(module, "mmap",
                    i64_type.fn_type(&[i64_type.into(); 6], false));
                let raw = self.call_native_i64(&builder, mmap, &args.map(Into::into), "mmap_result")?;
                let failed = builder.build_int_compare(IntPredicate::EQ, raw, i64_type.const_all_ones(), "map_failed").or_llvm_err()?;
                (raw, failed)
            };
            // All callers of the allocator, including checked_malloc, use null
            // as the failure sentinel. Never expose MAP_FAILED as a live pointer.
            let address = builder.build_select(failed, i64_type.const_zero(), raw, "allocation").or_llvm_err()?.into_int_value();
            let result = builder.build_int_to_ptr(address, ptr_type, "mmap_ptr").or_llvm_err()?;
            builder.build_return(Some(&result)).or_llvm_err()?;
        }

        Ok(())
    }

    /// verum_os_free(ptr: ptr, size: i64) -> void
    ///
    /// Platform-specific memory deallocation without libc:
    ///  Unix: munmap(ptr, size)
    ///  Windows: VirtualFree(ptr, 0, MEM_RELEASE)
    fn emit_verum_os_free(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        if module
            .get_function("verum_os_free")
            .map_or(false, |f| f.count_basic_blocks() > 0)
        {
            return Ok(());
        }
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = void_type.fn_type(&[ptr_type.into(), i64_type.into()], false);
        let func = super::error::get_or_declare_function(module, "verum_os_free", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let ptr_param = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let size_param = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        // TARGET-triple dispatch.
        if target_is_windows(module) {
            // VirtualFree(ptr, 0, MEM_RELEASE=0x8000)
            let virtual_free = module.get_function("VirtualFree").unwrap_or_else(|| {
                let vf_type = i32_type.fn_type(
                    &[
                        ptr_type.into(), // lpAddress
                        i64_type.into(), // dwSize (must be 0 for MEM_RELEASE)
                        i32_type.into(), // dwFreeType
                    ],
                    false,
                );
                let f = module.add_function("VirtualFree", vf_type, None);
                f.add_attribute(
                    AttributeLoc::Function,
                    ctx.create_string_attribute("dllimport", ""),
                );
                f
            });

            builder
                .build_call(
                    virtual_free,
                    &[
                        ptr_param.into(),
                        i64_type.const_zero().into(), // dwSize = 0 (required for MEM_RELEASE)
                        i32_type.const_int(0x8000, false).into(), // MEM_RELEASE
                    ],
                    "",
                )
                .or_llvm_err()?;
            let _ = size_param; // Windows path doesn't need it.
        } else if target_is_linux(module) {
            let addr = builder.build_ptr_to_int(ptr_param, i64_type, "address").or_llvm_err()?;
            super::syscall_registry::emit_named_linux_syscall(&builder, self.context, module, "SYS_MUNMAP", &[addr, size_param])?;
        } else {
            // Registry-canonical declaration + the ONE adaptive call
            // authority — same treatment as the mmap site above.
            let munmap_fn = super::error::get_or_declare_function(
                module,
                "munmap",
                i64_type.fn_type(&[ptr_type.into(), i64_type.into()], false),
            );
            let _rc = self.call_native_i64(
                &builder,
                munmap_fn,
                &[ptr_param.into(), size_param.into()],
                "munmap_rc",
            )?;
        }

        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_os_write(fd: i64, buf: ptr, count: i64) -> i64
    ///
    /// Platform-specific write without libc:
    ///  Unix: write(fd, buf, count) syscall
    ///  Windows: WriteFile(GetStdHandle(fd_to_handle), buf, count, &written, NULL)
    fn emit_verum_os_write(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let runtime = super::runtime::RuntimeLowering::new(self.context);
        let write = runtime.get_or_declare_write(module)?;
        let function =
            super::error::get_or_declare_function(module, "verum_os_write", write.get_type());
        if function.count_basic_blocks() > 0 {
            return Ok(());
        }
        let builder = self.context.create_builder();
        builder.position_at_end(self.context.append_basic_block(function, "entry"));
        let args: verum_common::List<_> = function.get_param_iter().map(Into::into).collect();
        let result = builder
            .build_call(write, args.as_slice(), "written")
            .or_llvm_err()?
            .basic_value_or("write must return a count")?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_os_exit(code: i32) -> noreturn
    ///
    /// Platform-specific process exit without libc:
    ///  Unix: _exit(code) syscall
    ///  Windows: ExitProcess(code) from kernel32.dll
    fn emit_verum_os_exit(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        if module
            .get_function("verum_os_exit")
            .map_or(false, |f| f.count_basic_blocks() > 0)
        {
            return Ok(());
        }
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let void_type = ctx.void_type();

        let fn_type = void_type.fn_type(&[i32_type.into()], false);
        let func = super::error::get_or_declare_function(module, "verum_os_exit", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        func.add_attribute(
            AttributeLoc::Function,
            ctx.create_string_attribute("noreturn", ""),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let code = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();

        // TARGET-triple dispatch.
        if target_is_windows(module) {
            // ExitProcess(uExitCode: UINT) -> ! from kernel32.dll
            let exit_process = module.get_function("ExitProcess").unwrap_or_else(|| {
                let ep_type = void_type.fn_type(&[i32_type.into()], false);
                let f = module.add_function("ExitProcess", ep_type, None);
                f.add_attribute(
                    AttributeLoc::Function,
                    ctx.create_string_attribute("noreturn", ""),
                );
                f.add_attribute(
                    AttributeLoc::Function,
                    ctx.create_string_attribute("dllimport", ""),
                );
                f
            });

            let code_u32 = builder
                .build_int_cast(code, i32_type, "code32")
                .or_llvm_err()?;
            builder
                .build_call(exit_process, &[code_u32.into()], "")
                .or_llvm_err()?;
        } else if target_is_linux(module) {
            let code64 = builder
                .build_int_s_extend(code, i64_type, "status")
                .or_llvm_err()?;
            super::syscall_registry::emit_named_linux_syscall(&builder, self.context, module, "SYS_EXIT_GROUP", &[code64])?;
        } else {
            // The internal i64 exit adapter calls this function. Terminate at
            // the POSIX platform boundary instead of recursing into the adapter.
            let exit = super::error::get_or_declare_noreturn_function(module, ctx, "_exit", fn_type);
            builder.build_call(exit, &[code.into()], "").or_llvm_err()?;
        }

        builder.build_unreachable().or_llvm_err()?;
        Ok(())
    }
}

/// How the native C `main` wrapper translates the selected Verum entry
/// function's return value into an OS process exit code.
///
/// Mirrors Tier 0's `propagate_main_exit_code`: integer returns pass through
/// as exit codes, boolean returns follow Unix predicate convention (`true` -> 0,
/// `false` -> 1), and all other types (Unit, Text, Float, objects, references)
/// exit 0 rather than leaking raw pointer/bit patterns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryExitKind {
    /// Legacy callers that do not pass VBC semantic return metadata.
    InferFromLlvm,
    /// Unit / Text / Float / Object / Pointer — always exit 0.
    Zero,
    /// Integer return — truncate/extend to `i32`.
    Int,
    /// Boolean return — `true` (non-zero) -> 0, `false` (0) -> 1.
    Bool,
}

impl<'ctx> PlatformIR<'ctx> {
    // =========================================================================
    // Platform Entry Point Generation
    // =========================================================================

    /// Emit process entry points for the application's selected declaration.
    /// The caller provides the argument convention proven by VBC entry discovery.
    /// Runtime helpers alone do not give a library an executable entry point.
    pub fn emit_program_entry(
        &self,
        module: &Module<'ctx>,
        entry_function: FunctionValue<'ctx>,
        takes_argument_list: bool,
    ) -> super::error::Result<()> {
        self.emit_program_entry_with_exit_kind(
            module,
            entry_function,
            takes_argument_list,
            EntryExitKind::InferFromLlvm,
        )
    }

    /// Emit process entry points with explicit return-to-exit-code semantics
    /// matching Tier 0's `propagate_main_exit_code`.
    pub fn emit_program_entry_with_exit_kind(
        &self,
        module: &Module<'ctx>,
        entry_function: FunctionValue<'ctx>,
        takes_argument_list: bool,
        exit_kind: EntryExitKind,
    ) -> super::error::Result<()> {
        let expected = u32::from(takes_argument_list);
        if entry_function.count_params() != expected
            || (takes_argument_list && entry_function.get_type().get_param_types()
                != [self.context.i64_type().into()])
        {
            return Err(super::error::LlvmLoweringError::type_lowering(
                "Native entry parameters disagree with the selected VBC application entry",
            ));
        }
        if takes_argument_list && target_is_windows(module) {
            return Err(super::error::LlvmLoweringError::type_lowering(
                "main(List<Text>) requires an argv provider on Windows",
            ));
        }
        self.emit_main_entry(module, entry_function, takes_argument_list, exit_kind)?;
        if target_is_linux(module) {
            self.emit_linux_entry(module)?;
        }
        if target_is_windows(module) {
            self.emit_windows_entry(module)?;
        }
        Ok(())
    }

    /// Emit a naked weak `_start` entry point for Linux targets so no-libc
    /// static ELF links via in-process `ld.lld` need no `crt1.o`.
    /// Uses `Linkage::WeakAny` so an explicit opt-out to system `cc` + CRT
    /// avoids duplicate-symbol collisions.
    fn emit_linux_entry(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        if module
            .get_function("_start")
            .map_or(false, |f| f.count_basic_blocks() > 0)
        {
            return Ok(());
        }
        let asm_code = if super::target_triple::target_is_x86_64(module) {
            // SysV x86_64 kernel entry: (%rsp)=argc, 8(%rsp)=argv, align RSP to 16B,
            // call main(argc, argv), then SYS_exit_group (231) with main's return code.
            "xorq %rbp, %rbp\nmovq (%rsp), %rdi\nleaq 8(%rsp), %rsi\nandq $$-16, %rsp\ncall main\nmovl %eax, %edi\nmovl $$231, %eax\nsyscall\nud2"
        } else if target_is_aarch64(module) {
            // Linux AArch64 kernel entry: [sp]=argc, sp+8=argv, align SP to 16B,
            // call main(argc, argv), then SYS_exit_group (94) with main's return code.
            "mov x29, #0\nmov x30, #0\nldr x0, [sp]\nadd x1, sp, #8\nmov x2, sp\nand x2, x2, #-16\nmov sp, x2\nbl main\nmov w8, #94\nsvc #0\nbrk #1"
        } else {
            return Ok(());
        };

        let void_fn_ty = self.context.void_type().fn_type(&[], false);
        let start_fn = module.add_function(
            "_start",
            void_fn_ty,
            Some(verum_llvm::module::Linkage::WeakAny),
        );
        let naked_id = verum_llvm::attributes::Attribute::get_named_enum_kind_id("naked");
        let noreturn_id = verum_llvm::attributes::Attribute::get_named_enum_kind_id("noreturn");
        start_fn.add_attribute(
            verum_llvm::attributes::AttributeLoc::Function,
            self.context.create_enum_attribute(naked_id, 0),
        );
        start_fn.add_attribute(
            verum_llvm::attributes::AttributeLoc::Function,
            self.context.create_enum_attribute(noreturn_id, 0),
        );
        let entry_bb = self.context.append_basic_block(start_fn, "entry");
        let builder = self.context.create_builder();
        builder.position_at_end(entry_bb);
        let asm = self.context.create_inline_asm(
            void_fn_ty,
            asm_code.into(),
            String::new(),
            true,
            false,
            None,
            false,
        );
        builder
            .build_indirect_call(void_fn_ty, asm, &[], "")
            .or_llvm_err()?;
        builder.build_unreachable().or_llvm_err()?;
        Ok(())
    }

    /// Emit main(argc, argv) → int as LLVM IR around an exact entry identity.
    fn emit_main_entry(
        &self,
        module: &Module<'ctx>,
        entry_function: FunctionValue<'ctx>,
        takes_argument_list: bool,
        exit_kind: EntryExitKind,
    ) -> super::error::Result<()> {
        // Only emit if main doesn't already exist
        if module
            .get_function("main")
            .map_or(false, |f| f.count_basic_blocks() > 0)
        {
            return Ok(());
        }

        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i32_type.fn_type(&[i32_type.into(), ptr_type.into()], false);
        let main_fn = super::error::get_or_declare_function(module, "main", fn_type);
        if main_fn.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(main_fn, "entry");

        let argc = main_fn.get_nth_param(0).or_internal("missing param 0")?;
        let argv = main_fn.get_nth_param(1).or_internal("missing param 1")?;

        builder.position_at_end(entry);

        // Store argc/argv
        if let Some(store_fn) = module.get_function("verum_store_args") {
            builder
                .build_call(store_fn, &[argc.into(), argv.into()], "")
                .or_llvm_err()?;
        }
        // Initialize runtime
        if let Some(init_fn) = module.get_function("verum_runtime_init") {
            builder.build_call(init_fn, &[], "").or_llvm_err()?;
        }
        // Static initializers run HERE — after the runtime is up, never
        // via `llvm.global_ctors`. A dyld-time initializer executes before
        // `verum_runtime_init` and before the CBGR/TLS bootstrap, so an
        // initializer that allocates (`Shared.new`) crashes inside dyld's
        // `findAndRunAllInitializers` (T0837 darwin autopsy). The
        // interpreter twin (`Interpreter::run_main`) runs the same list
        // as its first act with the runtime fully constructed; this call
        // is the Tier-1 image of that ordering.
        if let Some(static_init) = module.get_function("__verum_static_init") {
            builder.build_call(static_init, &[], "").or_llvm_err()?;
        }

        let call = if takes_argument_list {
            let arguments = self.emit_application_arguments(
                module, &builder, main_fn, argc.into_int_value(), argv.into_pointer_value(),
            )?;
            builder.build_call(entry_function, &[arguments.into()], "result")
        } else {
            builder.build_call(entry_function, &[], "result")
        };
        let result = call
            .or_llvm_err()?
            .try_as_basic_value()
            .basic()
            .unwrap_or_else(|| i32_type.const_zero().into());
        // Static finalizers before runtime teardown — the mirror of
        // `__verum_static_init` above, and for the same reason: a
        // finalizer needs a live runtime, which `llvm.global_dtors`
        // (image teardown) cannot guarantee.
        if let Some(static_fini) = module.get_function("__verum_static_fini") {
            builder.build_call(static_fini, &[], "").or_llvm_err()?;
        }
        // Cleanup
        if let Some(cleanup_fn) = module.get_function("verum_runtime_cleanup") {
            builder.build_call(cleanup_fn, &[], "").or_llvm_err()?;
        }
        let ret_val = match (exit_kind, result) {
            (EntryExitKind::Zero, _) => i32_type.const_zero(),
            (EntryExitKind::Bool, BasicValueEnum::IntValue(i)) => {
                let zero = i.get_type().const_zero();
                let is_true = builder
                    .build_int_compare(IntPredicate::NE, i, zero, "entry_bool")
                    .or_llvm_err()?;
                builder
                    .build_select(
                        is_true,
                        i32_type.const_zero(),
                        i32_type.const_int(1, false),
                        "bool_exit",
                    )
                    .or_llvm_err()?
                    .into_int_value()
            }
            (EntryExitKind::InferFromLlvm, BasicValueEnum::IntValue(i))
                if i.get_type().get_bit_width() == 1 =>
            {
                builder
                    .build_select(
                        i,
                        i32_type.const_zero(),
                        i32_type.const_int(1, false),
                        "bool_exit",
                    )
                    .or_llvm_err()?
                    .into_int_value()
            }
            (EntryExitKind::Int | EntryExitKind::InferFromLlvm, BasicValueEnum::IntValue(i)) => {
                if i.get_type().get_bit_width() > 32 {
                    builder
                        .build_int_truncate(i, i32_type, "ret32")
                        .or_llvm_err()?
                } else if i.get_type().get_bit_width() < 32 {
                    builder
                        .build_int_z_extend(i, i32_type, "ret32")
                        .or_llvm_err()?
                } else {
                    i
                }
            }
            _ => i32_type.const_zero(),
        };
        builder.build_return(Some(&ret_val)).or_llvm_err()?;
        Ok(())
    }

    /// Build an owned List<Text> after runtime startup. Keep argv[0] for
    /// the process API, while application parameters start at argv[1].
    fn emit_application_arguments(
        &self,
        module: &Module<'ctx>,
        builder: &Builder<'ctx>,
        main: FunctionValue<'ctx>,
        argc: IntValue<'ctx>,
        argv: verum_llvm::values::PointerValue<'ctx>,
    ) -> super::error::Result<IntValue<'ctx>> {
        let ctx = self.context;
        let int = ctx.i64_type();
        let ptr = ctx.ptr_type(AddressSpace::default());
        let one = int.const_int(1, false);
        let count = builder.build_int_s_extend(argc, int, "argc64").or_llvm_err()?;
        let present = builder.build_int_compare(IntPredicate::SGT, count, one, "has_arguments")
            .or_llvm_err()?;
        let users = builder.build_int_sub(count, one, "users").or_llvm_err()?;
        let capacity = builder.build_select(present, users, int.const_zero(), "capacity")
            .or_llvm_err()?.into_int_value();
        let runtime = super::runtime::RuntimeLowering::new(ctx);
        let list = runtime.lower_new_list_storage(
            builder, module, capacity, verum_vbc::types::TypeId::LIST,
        )?;
        let initial = builder.get_insert_block().or_internal("missing process entry")?;
        let check = ctx.append_basic_block(main, "argument_check");
        let read = ctx.append_basic_block(main, "argument_read");
        let append = ctx.append_basic_block(main, "argument_append");
        let invalid = ctx.append_basic_block(main, "argument_invalid");
        let done = ctx.append_basic_block(main, "arguments_ready");
        builder.build_unconditional_branch(check).or_llvm_err()?;
        builder.position_at_end(check);
        let index = builder.build_phi(int, "argument_index").or_llvm_err()?;
        index.add_incoming(&[(&one, initial)]);
        let i = index.as_basic_value().into_int_value();
        let more = builder.build_int_compare(IntPredicate::SLT, i, count, "more").or_llvm_err()?;
        builder.build_conditional_branch(more, read, done).or_llvm_err()?;

        builder.position_at_end(read);
        // SAFETY: The process ABI supplies argc pointers. Here 1 <= i < argc.
        let slot = unsafe { builder.build_gep(ptr, argv, &[i], "argument_slot") }.or_llvm_err()?;
        let bytes = builder.build_load(ptr, slot, "argument_bytes").or_llvm_err()?;
        let copy = module.get_function("verum_text_from_cstr").or_missing_fn("verum_text_from_cstr")?;
        let text = builder.build_call(copy, &[bytes.into()], "argument_text")
            .or_llvm_err()?.basic_value_or("missing argument text")?;
        let validate = module.get_function("verum_text_is_utf8").or_missing_fn("verum_text_is_utf8")?;
        let valid = builder.build_call(validate, &[text.into()], "argument_valid")
            .or_llvm_err()?.basic_value_or("missing argument validity")?.into_int_value();
        let ok = builder.build_int_compare(IntPredicate::NE, valid, int.const_zero(), "valid_utf8")
            .or_llvm_err()?;
        builder.build_conditional_branch(ok, append, invalid).or_llvm_err()?;
        builder.position_at_end(invalid);
        self.emit_runtime_failure(module, builder, "process argument is not valid UTF-8")?;

        builder.position_at_end(append);
        runtime.lower_list_push(builder, module, list, text)?;
        let next = builder.build_int_add(i, one, "next_argument").or_llvm_err()?;
        let tail = builder.get_insert_block().or_internal("missing argument loop tail")?;
        index.add_incoming(&[(&next, tail)]);
        builder.build_unconditional_branch(check).or_llvm_err()?;
        builder.position_at_end(done);
        builder.build_ptr_to_int(list, int, "arguments").or_llvm_err()
    }

    /// On Windows without CRT, emit `mainCRTStartup` as the PE entry point.
    ///
    /// Unlike Unix `_start`, Windows entry point receives no argc/argv on the
    /// stack. We call `GetCommandLineW` + `CommandLineToArgvW` to obtain them,
    /// then forward to `main(argc, argv)`.
    ///
    /// For the initial V-LLSI implementation we emit a minimal entry that
    /// passes argc=0, argv=NULL — command-line parsing is handled by the
    /// Verum runtime (`verum_store_args` reads `GetCommandLineW` directly).
    ///
    /// **Cross-compilation note**: this method is ALWAYS available
    /// regardless of host OS — the caller (`emit_main_entry`'s
    /// dispatch site) gates the call on `target_is_windows(module)`,
    /// so the Windows PE entry path is reachable when building a
    /// Windows binary on any host (Linux / macOS / Windows alike).
    /// HOST `#[cfg(target_os = "windows")]` would have forced the
    /// host to be Windows just to produce a Windows binary.
    fn emit_windows_entry(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        if module
            .get_function("mainCRTStartup")
            .map_or(false, |f| f.count_basic_blocks() > 0)
        {
            return Ok(());
        }
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        // mainCRTStartup() -> void (noreturn)
        let fn_type = void_type.fn_type(&[], false);
        let entry_fn = super::error::get_or_declare_function(module, "mainCRTStartup", fn_type);
        if entry_fn.count_basic_blocks() > 0 {
            return Ok(());
        }
        entry_fn.add_attribute(
            AttributeLoc::Function,
            ctx.create_string_attribute("noreturn", ""),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(entry_fn, "entry");
        builder.position_at_end(entry);

        // Call main(0, NULL) — Verum runtime reads command line via Win32 API
        if let Some(main_fn) = module.get_function("main") {
            let result = builder
                .build_call(
                    main_fn,
                    &[i32_type.const_zero().into(), ptr_type.const_null().into()],
                    "exit_code",
                )
                .or_llvm_err()?
                .try_as_basic_value()
                .basic()
                .unwrap_or_else(|| i32_type.const_zero().into());

            // ExitProcess(exit_code)
            let exit_process = module.get_function("ExitProcess").unwrap_or_else(|| {
                let ep_type = void_type.fn_type(&[i32_type.into()], false);
                let f = module.add_function("ExitProcess", ep_type, None);
                f.add_attribute(
                    AttributeLoc::Function,
                    ctx.create_string_attribute("noreturn", ""),
                );
                f.add_attribute(
                    AttributeLoc::Function,
                    ctx.create_string_attribute("dllimport", ""),
                );
                f
            });

            let exit_code = match result {
                BasicValueEnum::IntValue(i) => {
                    if i.get_type().get_bit_width() != 32 {
                        builder
                            .build_int_truncate(i, i32_type, "ec32")
                            .or_llvm_err()?
                    } else {
                        i
                    }
                }
                _ => i32_type.const_zero(),
            };
            builder
                .build_call(exit_process, &[exit_code.into()], "")
                .or_llvm_err()?;
        }

        builder.build_unreachable().or_llvm_err()?;
        Ok(())
    }

    /// Emit global variables for argc/argv storage + the
    /// manifest-driven runtime bridge (#261 prerequisite).
    pub fn emit_runtime_globals(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        // Global argc/argv storage — populated at process start by
        // `verum_store_args(argc, argv)`.
        if module.get_global("__verum_argc").is_none() {
            let g = module.add_global(i32_type, None, "__verum_argc");
            g.set_initializer(&i32_type.const_zero());
            g.set_linkage(verum_llvm::module::Linkage::Internal);
        }
        if module.get_global("__verum_argv").is_none() {
            let g = module.add_global(ptr_type, None, "__verum_argv");
            g.set_initializer(&ptr_type.const_null());
            g.set_linkage(verum_llvm::module::Linkage::Internal);
        }
        // T1082 — the process environment, for the Linux no-libc leg of
        // `SysSubOpcode::EnvGet`.  It needs no new entry-point plumbing:
        // the SysV ABI puts `envp` immediately after argv's NULL
        // terminator, so `envp == &argv[argc + 1]` and
        // `verum_store_args` derives it from what it already receives.
        if module.get_global("__verum_envp").is_none() {
            let g = module.add_global(ptr_type, None, "__verum_envp");
            g.set_initializer(&ptr_type.const_null());
            g.set_linkage(verum_llvm::module::Linkage::Internal);
        }

        // Manifest-driven runtime bridge globals (#261).
        //

        // Each global is const-initialised at codegen time from
        // the `runtime_bridge` field threaded through
        // `LoweringConfig`. Stdlib code reads them via the
        // `verum_get_runtime_*` getter functions emitted by
        // `emit_runtime_bridge_getters` below. Globals carry
        // `Internal` linkage so LTO can constant-fold the
        // getter loads through the entire program.
        //

        // i64 is the documented runtime-bridge wire type — wide
        // enough to carry u32 thread counts, u64 byte sizes, and
        // any future fixed-point or bitfield knob without growing
        // the wire format per addition.
        if module
            .get_global("__verum_runtime_async_worker_threads")
            .is_none()
        {
            let g = module.add_global(i64_type, None, "__verum_runtime_async_worker_threads");
            g.set_initializer(
                &i64_type.const_int(self.runtime_bridge.async_worker_threads as u64, false),
            );
            g.set_linkage(verum_llvm::module::Linkage::Internal);
        }
        if module
            .get_global("__verum_runtime_task_stack_size")
            .is_none()
        {
            let g = module.add_global(i64_type, None, "__verum_runtime_task_stack_size");
            g.set_initializer(&i64_type.const_int(self.runtime_bridge.task_stack_size, false));
            g.set_linkage(verum_llvm::module::Linkage::Internal);
        }
        Ok(())
    }

    /// Emit strong `External` definitions for the manifest-driven runtime-bridge
    /// globals in the user object so they override the `WeakAny` defaults in
    /// the prebuilt runtime object (`rt_core.o`) (T5583 / M3B-2).
    pub(crate) fn emit_runtime_bridge_globals_external(
        &self,
        module: &Module<'ctx>,
    ) -> super::error::Result<()> {
        let i64_type = self.context.i64_type();
        for (name, value) in [
            (
                "__verum_runtime_async_worker_threads",
                self.runtime_bridge.async_worker_threads as u64,
            ),
            (
                "__verum_runtime_task_stack_size",
                self.runtime_bridge.task_stack_size,
            ),
        ] {
            let g = module
                .get_global(name)
                .unwrap_or_else(|| module.add_global(i64_type, None, name));
            g.set_initializer(&i64_type.const_int(value, false));
            g.set_linkage(verum_llvm::module::Linkage::External);
        }
        Ok(())
    }

    /// Emit strong TLS override bodies in the user object when the program
    /// declares `@thread_local static` variables so
    /// `static_initialization::emit` can prepend its `declared` switch block
    /// onto `verum_tls_slot_address` (and narrow-scalar TLS switches onto
    /// `verum_tls_get` / `verum_tls_set`), overriding `rt_core.o`'s `WeakAny`
    /// defaults (T5583 / M3B-2).
    pub(crate) fn emit_tls_overrides(
        &self,
        module: &Module<'ctx>,
    ) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let void_type = ctx.void_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let base_fn = self.get_or_declare_fn(
            module,
            "verum_tls_slot_base",
            ptr_type.fn_type(&[], false),
        );
        let addr_fn = self.emit_tls_slot_address(module, base_fn)?;
        addr_fn.set_linkage(verum_llvm::module::Linkage::External);

        if module.get_global_metadata_size("verum.static.narrow.tls") != 0 {
            let get_fn = self.get_or_declare_fn(
                module,
                "verum_tls_get",
                i64_type.fn_type(&[i64_type.into()], false),
            );
            if get_fn.count_basic_blocks() == 0 {
                let builder = ctx.create_builder();
                builder.position_at_end(ctx.append_basic_block(get_fn, "entry"));
                let slot = get_fn.get_first_param().or_internal("missing TLS slot")?;
                let address = builder
                    .build_call(addr_fn, &[slot.into()], "cell")
                    .or_llvm_err()?
                    .basic_value_or("missing TLS address")?
                    .into_pointer_value();
                super::static_scalar::tls_operation(
                    ctx,
                    module,
                    &builder,
                    get_fn,
                    slot.into_int_value(),
                    address,
                    None,
                )?;
            }
            get_fn.set_linkage(verum_llvm::module::Linkage::External);

            let set_fn = self.get_or_declare_fn(
                module,
                "verum_tls_set",
                void_type.fn_type(&[i64_type.into(), i64_type.into()], false),
            );
            if set_fn.count_basic_blocks() == 0 {
                let builder = ctx.create_builder();
                builder.position_at_end(ctx.append_basic_block(set_fn, "entry"));
                let slot = set_fn.get_first_param().or_internal("missing TLS slot")?;
                let value = set_fn.get_nth_param(1).or_internal("missing TLS value")?;
                let address = builder
                    .build_call(addr_fn, &[slot.into()], "cell")
                    .or_llvm_err()?
                    .basic_value_or("missing TLS address")?
                    .into_pointer_value();
                super::static_scalar::tls_operation(
                    ctx,
                    module,
                    &builder,
                    set_fn,
                    slot.into_int_value(),
                    address,
                    Some(value.into_int_value()),
                )?;
            }
            set_fn.set_linkage(verum_llvm::module::Linkage::External);
        }
        Ok(())
    }

    /// Register emitter-owned native intrinsics against external declarations
    /// loaded from the prebuilt runtime declarations module (`decls.bc`),
    /// matching [`Self::emit_platform_functions_with_intrinsics`] (T5583 / M3B-2).
    pub(crate) fn register_external_native_intrinsics(
        &self,
        module: &Module<'ctx>,
    ) -> super::error::Result<super::native_intrinsic::NativeIntrinsicImplementations<'ctx>> {
        let mut intrinsics = super::native_intrinsic::NativeIntrinsicImplementations::default();
        let word = self.context.i64_type();
        let logical = self.context.bool_type();

        if target_is_darwin(module) || target_is_linux(module) || target_is_windows(module) {
            let abi = word.fn_type(&[], false);
            let func = self.get_or_declare_fn(module, "verum_num_cpus", abi);
            let entry = verum_vbc::intrinsics::lookup_intrinsic("num_cpus")
                .or_internal("num_cpus intrinsic registration is missing")?
                .intrinsic;
            intrinsics.register_external_declaration(entry, func, abi)?;
        }

        {
            use verum_vbc::intrinsics::registry::CALLABLE_ENVIRONMENT_QUERY;
            let abi = logical.fn_type(&[word.into()], false);
            let query = self.get_or_declare_fn(module, "verum_callable_is_environment_free", abi);
            let entry = verum_vbc::intrinsics::lookup_intrinsic(CALLABLE_ENVIRONMENT_QUERY)
                .or_internal("missing callable environment query")?
                .intrinsic;
            intrinsics.register_external_declaration(entry, query, abi)?;
        }

        {
            let poll = verum_vbc::intrinsics::lookup_intrinsic("pool_poll_workers")
                .or_internal("missing worker poll intrinsic")?
                .intrinsic;
            let poll_abi = self.context.void_type().fn_type(&[], false);
            let poll_fn = self.get_or_declare_fn(module, "verum_pool_poll_workers", poll_abi);
            intrinsics.register_external_declaration(poll, poll_fn, poll_abi)?;
        }

        if target_is_darwin(module) {
            for op in verum_vbc::intrinsics::registry::PoolOperation::ALL {
                if op == verum_vbc::intrinsics::registry::PoolOperation::PollWorkers {
                    continue;
                }
                let entry = verum_vbc::intrinsics::lookup_intrinsic(op.name())
                    .or_internal("missing registered pool operation")?
                    .intrinsic;
                let symbol = format!("verum_{}", entry.name);
                let params = vec![word.into(); usize::from(entry.param_count)];
                let abi = if entry.return_count == 0 {
                    self.context.void_type().fn_type(&params, false)
                } else {
                    word.fn_type(&params, false)
                };
                let func = self.get_or_declare_fn(module, &symbol, abi);
                intrinsics.register_external_declaration(entry, func, abi)?;
            }
        }

        Ok(intrinsics)
    }

    /// Emit the manifest-driven runtime-bridge getter functions
    /// (#261). One getter per global, each loading the i64 value.
    /// Marked `Internal` linkage + the load is from a
    /// const-initialised global, so LTO constant-folds reads at
    /// every call site after global-DCE — zero runtime overhead vs
    /// hardcoded values.
    ///
    /// Adding a new manifest-driven runtime knob: emit the global
    /// in `emit_runtime_globals` + add a getter call here. The
    /// stdlib accesses the getter via @intrinsic registration in
    /// `crates/verum_vbc/src/intrinsics/registry.rs` (separate
    /// step, but the LLVM-side surface is uniform).
    pub fn emit_runtime_bridge_getters(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let fn_type = i64_type.fn_type(&[], false);

        for (fn_name, global_name) in &[
            (
                "verum_get_runtime_async_worker_threads",
                "__verum_runtime_async_worker_threads",
            ),
            (
                "verum_get_runtime_task_stack_size",
                "__verum_runtime_task_stack_size",
            ),
        ] {
            let func = super::error::get_or_declare_function(module, fn_name, fn_type);
            // Skip if the body has already been emitted (re-entrancy
            // safety — `emit_platform_functions` may run more than
            // once across linked modules).
            if func.count_basic_blocks() > 0 {
                continue;
            }
            let builder = ctx.create_builder();
            let entry = ctx.append_basic_block(func, "entry");
            builder.position_at_end(entry);

            if let Some(global) = module.get_global(global_name) {
                let val = builder
                    .build_load(i64_type, global.as_pointer_value(), "rt_val")
                    .or_llvm_err()?;
                builder.build_return(Some(&val)).or_llvm_err()?;
            } else {
                // Defensive: the global wasn't emitted — return 0
                // so the stdlib fallback path (auto-detect via
                // num_cpus, platform default, etc.) takes over.
                builder
                    .build_return(Some(&i64_type.const_zero()))
                    .or_llvm_err()?;
            }
        }
        Ok(())
    }

    /// Emit verum_store_args(argc, argv) — stores args for later use.
    pub fn emit_store_args(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = void_type.fn_type(&[i32_type.into(), ptr_type.into()], false);
        let func = super::error::get_or_declare_function(module, "verum_store_args", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let argc = func.get_nth_param(0).or_internal("missing param 0")?;
        let argv = func.get_nth_param(1).or_internal("missing param 1")?;

        if let Some(argc_global) = module.get_global("__verum_argc") {
            builder
                .build_store(argc_global.as_pointer_value(), argc)
                .or_llvm_err()?;
        }
        if let Some(argv_global) = module.get_global("__verum_argv") {
            builder
                .build_store(argv_global.as_pointer_value(), argv)
                .or_llvm_err()?;
        }
        // T1082 — derive `envp` from what the entry point already hands
        // us.  The SysV ABI lays the initial stack out as
        // `argc, argv[0..argc], NULL, envp[0..], NULL`, so the
        // environment vector starts one pointer past argv's NULL
        // terminator: `envp == argv + (argc + 1)`.  Deriving it here
        // means the Linux entry stub and `main`'s signature stay
        // untouched — the alternative, threading a third parameter
        // through `_start`, would change an ABI boundary to obtain a
        // value the ABI already places within reach.
        if let Some(envp_global) = module.get_global("__verum_envp") {
            let ctx = self.context;
            let i64_type = ctx.i64_type();
            let ptr_type = ctx.ptr_type(AddressSpace::default());
            let argc_i64 = builder
                .build_int_s_extend(argc.into_int_value(), i64_type, "argc_i64")
                .or_llvm_err()?;
            let one = i64_type.const_int(1, false);
            let skip = builder
                .build_int_add(argc_i64, one, "argv_slots")
                .or_llvm_err()?;
            let envp = unsafe {
                // SAFETY: in-bounds by the ABI — argv holds `argc`
                // entries plus a NULL terminator, so index `argc + 1`
                // is the first environment slot.  The pointer is only
                // dereferenced by the EnvGet walk, which stops at the
                // NULL that terminates envp.
                builder
                    .build_in_bounds_gep(ptr_type, argv.into_pointer_value(), &[skip], "envp")
                    .or_llvm_err()?
            };
            builder
                .build_store(envp_global.as_pointer_value(), envp)
                .or_llvm_err()?;
        }
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// T1082 — `verum_getenv_linux(name: ptr) -> ptr`, the no-libc leg
    /// of `SysSubOpcode::EnvGet`.
    ///
    /// AGENTS.md's load-bearing invariant is that a Linux binary calls
    /// no libc; `EnvGet` lowered to libc's `getenv` unconditionally, so
    /// `make check-dup-emitters` had been RED on main since
    /// 2026-08-23 (introduced by 6b456d762, T0852).
    ///
    /// There is no syscall that reads the environment — it arrives on
    /// the stack at process entry — so this walks `__verum_envp`
    /// itself, comparing each `NAME=VALUE` entry byte by byte against
    /// `name` and returning the pointer just past the `=`.  Semantics
    /// match libc's: NULL when absent, and a prefix match must be
    /// followed by `=` so that `PATH` does not match `PATHEXT`.
    ///
    /// macOS keeps libSystem's `getenv` (an allowed boundary) and
    /// Windows kernel32; this is a THIRD leg, not a replacement.
    pub fn emit_getenv_linux(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i8_type = ctx.i8_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = ptr_type.fn_type(&[ptr_type.into()], false);
        let func = super::error::get_or_declare_function(module, "verum_getenv_linux", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        let builder = ctx.create_builder();

        let entry = ctx.append_basic_block(func, "entry");
        let outer_head = ctx.append_basic_block(func, "outer_head");
        let outer_body = ctx.append_basic_block(func, "outer_body");
        let inner_head = ctx.append_basic_block(func, "inner_head");
        let inner_step = ctx.append_basic_block(func, "inner_step");
        let matched = ctx.append_basic_block(func, "matched");
        let next_entry = ctx.append_basic_block(func, "next_entry");
        let not_found = ctx.append_basic_block(func, "not_found");

        builder.position_at_end(entry);
        let name = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let Some(envp_global) = module.get_global("__verum_envp") else {
            // No environment captured (a target whose entry stub does
            // not populate it): answer NULL rather than read a wild
            // pointer.
            builder
                .build_return(Some(&ptr_type.const_null()))
                .or_llvm_err()?;
            return Ok(());
        };
        let envp = builder
            .build_load(ptr_type, envp_global.as_pointer_value(), "envp")
            .or_llvm_err()?
            .into_pointer_value();
        let envp_null = builder.build_is_null(envp, "envp_null").or_llvm_err()?;
        let idx_slot = builder.build_alloca(i64_type, "idx").or_llvm_err()?;
        builder
            .build_store(idx_slot, i64_type.const_zero())
            .or_llvm_err()?;
        builder
            .build_conditional_branch(envp_null, not_found, outer_head)
            .or_llvm_err()?;

        // outer_head: entry = envp[idx]; if entry == NULL -> not_found
        builder.position_at_end(outer_head);
        let idx = builder
            .build_load(i64_type, idx_slot, "i")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: envp is NULL-terminated by the ABI and the loop exits
        // on that NULL, so idx never runs past the terminator.
        let slot = unsafe {
            builder
                .build_in_bounds_gep(ptr_type, envp, &[idx], "slot")
                .or_llvm_err()?
        };
        let entry_ptr = builder
            .build_load(ptr_type, slot, "entry")
            .or_llvm_err()?
            .into_pointer_value();
        let is_null = builder
            .build_is_null(entry_ptr, "is_end")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_null, not_found, outer_body)
            .or_llvm_err()?;

        // outer_body: j = 0
        builder.position_at_end(outer_body);
        let j_slot = builder.build_alloca(i64_type, "j").or_llvm_err()?;
        builder
            .build_store(j_slot, i64_type.const_zero())
            .or_llvm_err()?;
        builder.build_unconditional_branch(inner_head).or_llvm_err()?;

        // inner_head: compare name[j] with entry[j]
        builder.position_at_end(inner_head);
        let j = builder
            .build_load(i64_type, j_slot, "jv")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: both strings are NUL-terminated; the loop stops at the
        // first mismatch, which a NUL on either side guarantees.
        let np = unsafe {
            builder
                .build_in_bounds_gep(i8_type, name, &[j], "np")
                .or_llvm_err()?
        };
        let ep = unsafe {
            builder
                .build_in_bounds_gep(i8_type, entry_ptr, &[j], "ep")
                .or_llvm_err()?
        };
        let nc = builder
            .build_load(i8_type, np, "nc")
            .or_llvm_err()?
            .into_int_value();
        let ec = builder
            .build_load(i8_type, ep, "ec")
            .or_llvm_err()?
            .into_int_value();
        // name exhausted: a match requires `=` exactly here, so that
        // `PATH` does not match `PATHEXT`.
        let name_done = builder
            .build_int_compare(
                verum_llvm::IntPredicate::EQ,
                nc,
                i8_type.const_zero(),
                "name_done",
            )
            .or_llvm_err()?;
        let is_eq_sign = builder
            .build_int_compare(
                verum_llvm::IntPredicate::EQ,
                ec,
                i8_type.const_int(b'=' as u64, false),
                "is_eq",
            )
            .or_llvm_err()?;
        let hit = builder
            .build_and(name_done, is_eq_sign, "hit")
            .or_llvm_err()?;
        let same = builder
            .build_int_compare(verum_llvm::IntPredicate::EQ, nc, ec, "same")
            .or_llvm_err()?;
        let keep = builder
            .build_and(same, builder.build_not(name_done, "not_done").or_llvm_err()?, "keep")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(hit, matched, inner_step)
            .or_llvm_err()?;

        // inner_step: continue while the bytes agree, else next entry
        builder.position_at_end(inner_step);
        let j_next = builder
            .build_int_add(j, i64_type.const_int(1, false), "j1")
            .or_llvm_err()?;
        builder.build_store(j_slot, j_next).or_llvm_err()?;
        builder
            .build_conditional_branch(keep, inner_head, next_entry)
            .or_llvm_err()?;

        // matched: return entry + j + 1 (just past the `=`)
        builder.position_at_end(matched);
        let past = builder
            .build_int_add(j, i64_type.const_int(1, false), "past_eq")
            .or_llvm_err()?;
        // SAFETY: `entry[j]` is the `=` we just matched, so `j + 1` is
        // at worst the NUL terminating an empty value.
        let value = unsafe {
            builder
                .build_in_bounds_gep(i8_type, entry_ptr, &[past], "value")
                .or_llvm_err()?
        };
        builder.build_return(Some(&value)).or_llvm_err()?;

        // next_entry: idx += 1
        builder.position_at_end(next_entry);
        let idx_next = builder
            .build_int_add(idx, i64_type.const_int(1, false), "i1")
            .or_llvm_err()?;
        builder.build_store(idx_slot, idx_next).or_llvm_err()?;
        builder.build_unconditional_branch(outer_head).or_llvm_err()?;

        builder.position_at_end(not_found);
        builder
            .build_return(Some(&ptr_type.const_null()))
            .or_llvm_err()?;
        Ok(())
    }

    /// T5634 — `verum_setenv_linux(name: ptr, value: ptr, overwrite: i32) -> i32`,
    /// no-libc companion to `verum_getenv_linux` operating on `@__verum_envp`.
    pub fn emit_setenv_linux(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i8_type = ctx.i8_type();
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i32_type.fn_type(
            &[ptr_type.into(), ptr_type.into(), i32_type.into()],
            false,
        );
        let func = super::error::get_or_declare_function(module, "verum_setenv_linux", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        let strlen_fn = self.get_or_declare_fn(
            module,
            "verum_internal_strlen",
            i64_type.fn_type(&[ptr_type.into()], false),
        );
        let memcpy_fn = self.get_or_declare_fn(
            module,
            "verum_internal_memcpy",
            ptr_type.fn_type(&[ptr_type.into(), ptr_type.into(), i64_type.into()], false),
        );
        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let count_head = ctx.append_basic_block(func, "count_head");
        let count_cmp_init = ctx.append_basic_block(func, "count_cmp_init");
        let count_cmp = ctx.append_basic_block(func, "count_cmp");
        let count_cmp_step = ctx.append_basic_block(func, "count_cmp_step");
        let count_match = ctx.append_basic_block(func, "count_match");
        let count_next = ctx.append_basic_block(func, "count_next");
        let build_entry = ctx.append_basic_block(func, "build_entry");
        let copy_head = ctx.append_basic_block(func, "copy_head");
        let copy_body = ctx.append_basic_block(func, "copy_body");
        let finish = ctx.append_basic_block(func, "finish");
        let skip_ret = ctx.append_basic_block(func, "skip_ret");

        builder.position_at_end(entry);
        let name = func.get_nth_param(0).or_internal("missing param 0")?.into_pointer_value();
        let value = func.get_nth_param(1).or_internal("missing param 1")?.into_pointer_value();
        let overwrite = func.get_nth_param(2).or_internal("missing param 2")?.into_int_value();
        let Some(envp_global) = module.get_global("__verum_envp") else {
            builder.build_return(Some(&i32_type.const_zero())).or_llvm_err()?;
            return Ok(());
        };
        let envp = builder
            .build_load(ptr_type, envp_global.as_pointer_value(), "envp")
            .or_llvm_err()?
            .into_pointer_value();
        let envp_null = builder.build_is_null(envp, "envp_null").or_llvm_err()?;
        let count_slot = builder.build_alloca(i64_type, "count").or_llvm_err()?;
        let found_slot = builder.build_alloca(i64_type, "found").or_llvm_err()?;
        let j_slot = builder.build_alloca(i64_type, "j").or_llvm_err()?;
        builder.build_store(count_slot, i64_type.const_zero()).or_llvm_err()?;
        builder.build_store(found_slot, i64_type.const_all_ones()).or_llvm_err()?;
        builder.build_conditional_branch(envp_null, build_entry, count_head).or_llvm_err()?;

        builder.position_at_end(count_head);
        let idx = builder.build_load(i64_type, count_slot, "idx").or_llvm_err()?.into_int_value();
        // SAFETY: envp is NULL-terminated; loop exits when entry_ptr is NULL.
        let slot = unsafe { builder.build_in_bounds_gep(ptr_type, envp, &[idx], "slot").or_llvm_err()? };
        let entry_ptr = builder.build_load(ptr_type, slot, "ep").or_llvm_err()?.into_pointer_value();
        let end_hit = builder.build_is_null(entry_ptr, "end_hit").or_llvm_err()?;
        builder.build_conditional_branch(end_hit, build_entry, count_cmp_init).or_llvm_err()?;

        builder.position_at_end(count_cmp_init);
        builder.build_store(j_slot, i64_type.const_zero()).or_llvm_err()?;
        builder.build_unconditional_branch(count_cmp).or_llvm_err()?;

        builder.position_at_end(count_cmp);
        let j = builder.build_load(i64_type, j_slot, "jv").or_llvm_err()?.into_int_value();
        // SAFETY: NUL-terminated C strings; loop stops at first NUL or mismatch.
        let np = unsafe { builder.build_in_bounds_gep(i8_type, name, &[j], "np").or_llvm_err()? };
        let ep = unsafe { builder.build_in_bounds_gep(i8_type, entry_ptr, &[j], "epc").or_llvm_err()? };
        let nc = builder.build_load(i8_type, np, "nc").or_llvm_err()?.into_int_value();
        let ec = builder.build_load(i8_type, ep, "ec").or_llvm_err()?.into_int_value();
        let name_done = builder.build_int_compare(IntPredicate::EQ, nc, i8_type.const_zero(), "nd").or_llvm_err()?;
        let is_eq = builder.build_int_compare(IntPredicate::EQ, ec, i8_type.const_int(b'=' as u64, false), "eq").or_llvm_err()?;
        let hit = builder.build_and(name_done, is_eq, "hit").or_llvm_err()?;
        let same = builder.build_int_compare(IntPredicate::EQ, nc, ec, "same").or_llvm_err()?;
        let not_done = builder.build_not(name_done, "notd").or_llvm_err()?;
        let keep = builder.build_and(same, not_done, "keep").or_llvm_err()?;
        builder.build_conditional_branch(hit, count_match, count_cmp_step).or_llvm_err()?;

        builder.position_at_end(count_cmp_step);
        let j_next = builder.build_int_add(j, i64_type.const_int(1, false), "j1").or_llvm_err()?;
        builder.build_store(j_slot, j_next).or_llvm_err()?;
        builder.build_conditional_branch(keep, count_cmp, count_next).or_llvm_err()?;

        builder.position_at_end(count_match);
        builder.build_store(found_slot, idx).or_llvm_err()?;
        builder.build_unconditional_branch(count_next).or_llvm_err()?;

        builder.position_at_end(count_next);
        let idx_next = builder.build_int_add(idx, i64_type.const_int(1, false), "i1").or_llvm_err()?;
        builder.build_store(count_slot, idx_next).or_llvm_err()?;
        builder.build_unconditional_branch(count_head).or_llvm_err()?;

        builder.position_at_end(build_entry);
        let found = builder.build_load(i64_type, found_slot, "found_v").or_llvm_err()?.into_int_value();
        let already_present = builder.build_int_compare(IntPredicate::SGE, found, i64_type.const_zero(), "present").or_llvm_err()?;
        let no_overwrite = builder.build_int_compare(IntPredicate::EQ, overwrite, i32_type.const_zero(), "no_ow").or_llvm_err()?;
        let skip = builder.build_and(already_present, no_overwrite, "skip").or_llvm_err()?;
        let do_alloc = ctx.append_basic_block(func, "do_alloc");
        builder.build_conditional_branch(skip, skip_ret, do_alloc).or_llvm_err()?;

        builder.position_at_end(skip_ret);
        builder.build_return(Some(&i32_type.const_zero())).or_llvm_err()?;

        builder.position_at_end(do_alloc);
        let nlen = builder.build_call(strlen_fn, &[name.into()], "nlen").or_llvm_err()?
            .basic_value_or("strlen returns i64")?.into_int_value();
        let vlen = builder.build_call(strlen_fn, &[value.into()], "vlen").or_llvm_err()?
            .basic_value_or("strlen returns i64")?.into_int_value();
        let total = builder.build_int_add(
            builder.build_int_add(nlen, vlen, "nv").or_llvm_err()?,
            i64_type.const_int(2, false),
            "total",
        ).or_llvm_err()?;
        let kv = builder.build_call(alloc_fn, &[total.into()], "kv").or_llvm_err()?
            .basic_value_or("verum_alloc returns ptr")?.into_pointer_value();
        builder.build_call(memcpy_fn, &[kv.into(), name.into(), nlen.into()], "").or_llvm_err()?;
        // SAFETY: kv has length nlen + vlen + 2.
        let eq_pos = unsafe { builder.build_in_bounds_gep(i8_type, kv, &[nlen], "eqp").or_llvm_err()? };
        builder.build_store(eq_pos, i8_type.const_int(b'=' as u64, false)).or_llvm_err()?;
        let val_off = builder.build_int_add(nlen, i64_type.const_int(1, false), "voff").or_llvm_err()?;
        // SAFETY: val_off == nlen + 1 < nlen + vlen + 2.
        let val_pos = unsafe { builder.build_in_bounds_gep(i8_type, kv, &[val_off], "valp").or_llvm_err()? };
        builder.build_call(memcpy_fn, &[val_pos.into(), value.into(), vlen.into()], "").or_llvm_err()?;
        let nul_off = builder.build_int_add(val_off, vlen, "noff").or_llvm_err()?;
        // SAFETY: nul_off == nlen + vlen + 1 < nlen + vlen + 2.
        let nul_pos = unsafe { builder.build_in_bounds_gep(i8_type, kv, &[nul_off], "nulp").or_llvm_err()? };
        builder.build_store(nul_pos, i8_type.const_zero()).or_llvm_err()?;

        let count = builder.build_load(i64_type, count_slot, "cnt").or_llvm_err()?.into_int_value();
        let extra = builder.build_select(
            already_present,
            i64_type.const_int(1, false),
            i64_type.const_int(2, false),
            "extra",
        ).or_llvm_err()?.into_int_value();
        let new_slots = builder.build_int_add(count, extra, "nslots").or_llvm_err()?;
        let arr_bytes = builder.build_int_mul(new_slots, i64_type.const_int(8, false), "abytes").or_llvm_err()?;
        let new_envp = builder.build_call(alloc_fn, &[arr_bytes.into()], "new_envp").or_llvm_err()?
            .basic_value_or("verum_alloc returns ptr")?.into_pointer_value();
        let ci_slot = builder.build_alloca(i64_type, "ci").or_llvm_err()?;
        builder.build_store(ci_slot, i64_type.const_zero()).or_llvm_err()?;
        builder.build_unconditional_branch(copy_head).or_llvm_err()?;

        builder.position_at_end(copy_head);
        let ci = builder.build_load(i64_type, ci_slot, "civ").or_llvm_err()?.into_int_value();
        let more = builder.build_int_compare(IntPredicate::ULT, ci, count, "more").or_llvm_err()?;
        builder.build_conditional_branch(more, copy_body, finish).or_llvm_err()?;

        builder.position_at_end(copy_body);
        // SAFETY: ci < count <= new_slots.
        let src_s = unsafe { builder.build_in_bounds_gep(ptr_type, envp, &[ci], "srcs").or_llvm_err()? };
        let dst_s = unsafe { builder.build_in_bounds_gep(ptr_type, new_envp, &[ci], "dsts").or_llvm_err()? };
        let old_p = builder.build_load(ptr_type, src_s, "oldp").or_llvm_err()?.into_pointer_value();
        let replace_here = builder.build_int_compare(IntPredicate::EQ, ci, found, "reph").or_llvm_err()?;
        let chosen = builder.build_select(replace_here, kv, old_p, "chosen").or_llvm_err()?;
        builder.build_store(dst_s, chosen).or_llvm_err()?;
        let ci_next = builder.build_int_add(ci, i64_type.const_int(1, false), "ci1").or_llvm_err()?;
        builder.build_store(ci_slot, ci_next).or_llvm_err()?;
        builder.build_unconditional_branch(copy_head).or_llvm_err()?;

        builder.position_at_end(finish);
        let append_bb = ctx.append_basic_block(func, "append");
        let term_bb = ctx.append_basic_block(func, "term");
        builder.build_conditional_branch(already_present, term_bb, append_bb).or_llvm_err()?;

        builder.position_at_end(append_bb);
        // SAFETY: when not already_present, new_slots == count + 2 so index `count` is in bounds.
        let app_s = unsafe { builder.build_in_bounds_gep(ptr_type, new_envp, &[count], "apps").or_llvm_err()? };
        builder.build_store(app_s, kv).or_llvm_err()?;
        builder.build_unconditional_branch(term_bb).or_llvm_err()?;

        builder.position_at_end(term_bb);
        let term_idx = builder.build_int_sub(new_slots, i64_type.const_int(1, false), "tidx").or_llvm_err()?;
        // SAFETY: term_idx == new_slots - 1 is the trailing NULL terminator slot.
        let term_s = unsafe { builder.build_in_bounds_gep(ptr_type, new_envp, &[term_idx], "terms").or_llvm_err()? };
        builder.build_store(term_s, ptr_type.const_null()).or_llvm_err()?;
        builder.build_store(envp_global.as_pointer_value(), new_envp).or_llvm_err()?;
        builder.build_return(Some(&i32_type.const_zero())).or_llvm_err()?;
        Ok(())
    }

    /// T5634 — `verum_unsetenv_linux(name: ptr) -> i32`,
    /// no-libc companion to `verum_getenv_linux` operating on `@__verum_envp`.
    pub fn emit_unsetenv_linux(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i8_type = ctx.i8_type();
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i32_type.fn_type(&[ptr_type.into()], false);
        let func = super::error::get_or_declare_function(module, "verum_unsetenv_linux", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let count_head = ctx.append_basic_block(func, "count_head");
        let count_step = ctx.append_basic_block(func, "count_step");
        let alloc_new = ctx.append_basic_block(func, "alloc_new");
        let copy_head = ctx.append_basic_block(func, "copy_head");
        let cmp_init = ctx.append_basic_block(func, "cmp_init");
        let cmp_head = ctx.append_basic_block(func, "cmp_head");
        let cmp_step = ctx.append_basic_block(func, "cmp_step");
        let keep_entry = ctx.append_basic_block(func, "keep_entry");
        let next_src = ctx.append_basic_block(func, "next_src");
        let finish = ctx.append_basic_block(func, "finish");
        let empty_ret = ctx.append_basic_block(func, "empty_ret");

        builder.position_at_end(entry);
        let name = func.get_nth_param(0).or_internal("missing param 0")?.into_pointer_value();
        let Some(envp_global) = module.get_global("__verum_envp") else {
            builder.build_return(Some(&i32_type.const_zero())).or_llvm_err()?;
            return Ok(());
        };
        let envp = builder
            .build_load(ptr_type, envp_global.as_pointer_value(), "envp")
            .or_llvm_err()?
            .into_pointer_value();
        let envp_null = builder.build_is_null(envp, "envp_null").or_llvm_err()?;
        let count_slot = builder.build_alloca(i64_type, "cnt").or_llvm_err()?;
        builder.build_store(count_slot, i64_type.const_zero()).or_llvm_err()?;
        builder.build_conditional_branch(envp_null, empty_ret, count_head).or_llvm_err()?;

        builder.position_at_end(empty_ret);
        builder.build_return(Some(&i32_type.const_zero())).or_llvm_err()?;

        builder.position_at_end(count_head);
        let c = builder.build_load(i64_type, count_slot, "cv").or_llvm_err()?.into_int_value();
        // SAFETY: envp is NULL-terminated; loop exits on NULL.
        let cs = unsafe { builder.build_in_bounds_gep(ptr_type, envp, &[c], "cs").or_llvm_err()? };
        let cp = builder.build_load(ptr_type, cs, "cp").or_llvm_err()?.into_pointer_value();
        let cend = builder.build_is_null(cp, "cend").or_llvm_err()?;
        builder.build_conditional_branch(cend, alloc_new, count_step).or_llvm_err()?;

        builder.position_at_end(count_step);
        let c1 = builder.build_int_add(c, i64_type.const_int(1, false), "c1").or_llvm_err()?;
        builder.build_store(count_slot, c1).or_llvm_err()?;
        builder.build_unconditional_branch(count_head).or_llvm_err()?;

        builder.position_at_end(alloc_new);
        let total_cnt = builder.build_load(i64_type, count_slot, "tcnt").or_llvm_err()?.into_int_value();
        let slots = builder.build_int_add(total_cnt, i64_type.const_int(1, false), "slots").or_llvm_err()?;
        let bytes = builder.build_int_mul(slots, i64_type.const_int(8, false), "bytes").or_llvm_err()?;
        let new_envp = builder.build_call(alloc_fn, &[bytes.into()], "new_envp").or_llvm_err()?
            .basic_value_or("verum_alloc returns ptr")?.into_pointer_value();
        let r_slot = builder.build_alloca(i64_type, "ri").or_llvm_err()?;
        let w_slot = builder.build_alloca(i64_type, "wi").or_llvm_err()?;
        let j_slot = builder.build_alloca(i64_type, "ji").or_llvm_err()?;
        builder.build_store(r_slot, i64_type.const_zero()).or_llvm_err()?;
        builder.build_store(w_slot, i64_type.const_zero()).or_llvm_err()?;
        builder.build_unconditional_branch(copy_head).or_llvm_err()?;

        builder.position_at_end(copy_head);
        let ri = builder.build_load(i64_type, r_slot, "riv").or_llvm_err()?.into_int_value();
        let more = builder.build_int_compare(IntPredicate::ULT, ri, total_cnt, "more").or_llvm_err()?;
        builder.build_conditional_branch(more, cmp_init, finish).or_llvm_err()?;

        builder.position_at_end(cmp_init);
        // SAFETY: ri < total_cnt.
        let es = unsafe { builder.build_in_bounds_gep(ptr_type, envp, &[ri], "es").or_llvm_err()? };
        let entry_ptr = builder.build_load(ptr_type, es, "eptr").or_llvm_err()?.into_pointer_value();
        builder.build_store(j_slot, i64_type.const_zero()).or_llvm_err()?;
        builder.build_unconditional_branch(cmp_head).or_llvm_err()?;

        builder.position_at_end(cmp_head);
        let j = builder.build_load(i64_type, j_slot, "jv").or_llvm_err()?.into_int_value();
        // SAFETY: both name and entry_ptr are NUL-terminated.
        let np = unsafe { builder.build_in_bounds_gep(i8_type, name, &[j], "np").or_llvm_err()? };
        let ep = unsafe { builder.build_in_bounds_gep(i8_type, entry_ptr, &[j], "ep").or_llvm_err()? };
        let nc = builder.build_load(i8_type, np, "nc").or_llvm_err()?.into_int_value();
        let ec = builder.build_load(i8_type, ep, "ec").or_llvm_err()?.into_int_value();
        let nd = builder.build_int_compare(IntPredicate::EQ, nc, i8_type.const_zero(), "nd").or_llvm_err()?;
        let eq = builder.build_int_compare(IntPredicate::EQ, ec, i8_type.const_int(b'=' as u64, false), "eq").or_llvm_err()?;
        let hit = builder.build_and(nd, eq, "hit").or_llvm_err()?;
        let same = builder.build_int_compare(IntPredicate::EQ, nc, ec, "same").or_llvm_err()?;
        let keep = builder.build_and(same, builder.build_not(nd, "notd").or_llvm_err()?, "keep").or_llvm_err()?;
        builder.build_conditional_branch(hit, next_src, cmp_step).or_llvm_err()?;

        builder.position_at_end(cmp_step);
        let j1 = builder.build_int_add(j, i64_type.const_int(1, false), "j1").or_llvm_err()?;
        builder.build_store(j_slot, j1).or_llvm_err()?;
        builder.build_conditional_branch(keep, cmp_head, keep_entry).or_llvm_err()?;

        builder.position_at_end(keep_entry);
        let wi = builder.build_load(i64_type, w_slot, "wiv").or_llvm_err()?.into_int_value();
        // SAFETY: wi <= ri < total_cnt < slots.
        let ws = unsafe { builder.build_in_bounds_gep(ptr_type, new_envp, &[wi], "ws").or_llvm_err()? };
        builder.build_store(ws, entry_ptr).or_llvm_err()?;
        let w1 = builder.build_int_add(wi, i64_type.const_int(1, false), "w1").or_llvm_err()?;
        builder.build_store(w_slot, w1).or_llvm_err()?;
        builder.build_unconditional_branch(next_src).or_llvm_err()?;

        builder.position_at_end(next_src);
        let r1 = builder.build_int_add(ri, i64_type.const_int(1, false), "r1").or_llvm_err()?;
        builder.build_store(r_slot, r1).or_llvm_err()?;
        builder.build_unconditional_branch(copy_head).or_llvm_err()?;

        builder.position_at_end(finish);
        let wend = builder.build_load(i64_type, w_slot, "wend").or_llvm_err()?.into_int_value();
        // SAFETY: wend <= total_cnt < slots.
        let ts = unsafe { builder.build_in_bounds_gep(ptr_type, new_envp, &[wend], "ts").or_llvm_err()? };
        builder.build_store(ts, ptr_type.const_null()).or_llvm_err()?;
        builder.build_store(envp_global.as_pointer_value(), new_envp).or_llvm_err()?;
        builder.build_return(Some(&i32_type.const_zero())).or_llvm_err()?;
        Ok(())
    }

    /// Emit verum_get_argc() -> i64
    pub fn emit_get_argc(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();

        let fn_type = i64_type.fn_type(&[], false);
        let func = super::error::get_or_declare_function(module, "verum_get_argc", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        if let Some(argc_global) = module.get_global("__verum_argc") {
            let val = builder
                .build_load(i32_type, argc_global.as_pointer_value(), "argc")
                .or_llvm_err()?;
            let ext = builder
                .build_int_z_extend(val.into_int_value(), i64_type, "argc64")
                .or_llvm_err()?;
            builder.build_return(Some(&ext)).or_llvm_err()?;
        } else {
            builder
                .build_return(Some(&i64_type.const_zero()))
                .or_llvm_err()?;
        }
        Ok(())
    }

    /// Emit verum_get_argv(index: i64) -> ptr
    pub fn emit_get_argv(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = ptr_type.fn_type(&[i64_type.into()], false);
        let func = super::error::get_or_declare_function(module, "verum_get_argv", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let index = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();

        if let Some(argv_global) = module.get_global("__verum_argv") {
            let argv = builder
                .build_load(ptr_type, argv_global.as_pointer_value(), "argv")
                .or_llvm_err()?
                .into_pointer_value();
            // SAFETY: in-bounds GEP into argv pointer array at argv[index]; index is validated against argc by the caller
            let elem_ptr = unsafe {
                builder
                    .build_in_bounds_gep(ptr_type, argv, &[index], "arg_ptr")
                    .or_llvm_err()?
            };
            let arg = builder
                .build_load(ptr_type, elem_ptr, "arg")
                .or_llvm_err()?;
            builder.build_return(Some(&arg)).or_llvm_err()?;
        } else {
            builder
                .build_return(Some(&ptr_type.const_null()))
                .or_llvm_err()?;
        }
        Ok(())
    }

    /// Emit verum_runtime_init() and verum_runtime_cleanup() — minimal stubs.
    /// Full initialization (TLS, context, allocator) happens in core/sys/init.vr.
    ///
    /// **Inlining policy**: both functions are emitted with the
    /// `alwaysinline` attribute so the cut-down `always-inline,globaldce`
    /// pipeline (post-#98) erases the call sites in `main` for trivial
    /// programs whose runtime stubs are still no-ops. With the call sites
    /// gone, `globaldce` then removes the dead bodies. Net result: a
    /// "hello world" AOT binary no longer carries the `call verum_runtime_init`
    /// / `call verum_runtime_cleanup` instructions in `main`'s prologue/epilogue.
    pub fn emit_runtime_init(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let void_type = ctx.void_type();
        let fn_type = void_type.fn_type(&[], false);

        // verum_runtime_init — currently no-op; alwaysinline so callers
        // collapse the empty body at the call site.
        let init_fn = super::error::get_or_declare_function(module, "verum_runtime_init", fn_type);
        if init_fn.count_basic_blocks() == 0 {
            let entry = ctx.append_basic_block(init_fn, "entry");
            let builder = ctx.create_builder();
            builder.position_at_end(entry);
            builder.build_return(None).or_llvm_err()?;
            self.add_alwaysinline_attr(init_fn);
        }

        // verum_runtime_cleanup — currently no-op; alwaysinline so callers
        // collapse the empty body at the call site.
        let cleanup_fn = super::error::get_or_declare_function(module, "verum_runtime_cleanup", fn_type);
        if cleanup_fn.count_basic_blocks() == 0 {
            let entry = ctx.append_basic_block(cleanup_fn, "entry");
            let builder = ctx.create_builder();
            builder.position_at_end(entry);
            builder.build_return(None).or_llvm_err()?;
            self.add_alwaysinline_attr(cleanup_fn);
        }
        Ok(())
    }

    /// Helper: attach the LLVM `alwaysinline` function attribute. Used by
    /// no-op runtime stubs (init/cleanup, push/pop_stack_frame) so the
    /// post-codegen cut-down pipeline collapses their call sites in
    /// `main`'s prologue/epilogue.
    fn add_alwaysinline_attr(&self, func: verum_llvm::values::FunctionValue<'ctx>) {
        let kind_id = verum_llvm::attributes::Attribute::get_named_enum_kind_id("alwaysinline");
        if kind_id != 0 {
            let attr = self.context.create_enum_attribute(kind_id, 0);
            func.add_attribute(verum_llvm::attributes::AttributeLoc::Function, attr);
        }
    }

    /// Emit verum_push/pop_stack_frame — no-op stubs (debug only).
    pub fn emit_stack_frame_stubs(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let i32_type = ctx.i32_type();
        let void_type = ctx.void_type();

        // verum_push_stack_frame(func_name: ptr, file: ptr, line: i32, col: i32)
        let push_type = void_type.fn_type(
            &[
                ptr_type.into(),
                ptr_type.into(),
                i32_type.into(),
                i32_type.into(),
            ],
            false,
        );
        let push_fn = super::error::get_or_declare_function(module, "verum_push_stack_frame", push_type);
        if push_fn.count_basic_blocks() == 0 {
            let entry = ctx.append_basic_block(push_fn, "entry");
            let builder = ctx.create_builder();
            builder.position_at_end(entry);
            builder.build_return(None).or_llvm_err()?;
            self.add_alwaysinline_attr(push_fn);
        }

        // verum_pop_stack_frame()
        let pop_type = void_type.fn_type(&[], false);
        let pop_fn = super::error::get_or_declare_function(module, "verum_pop_stack_frame", pop_type);
        if pop_fn.count_basic_blocks() == 0 {
            let entry = ctx.append_basic_block(pop_fn, "entry");
            let builder = ctx.create_builder();
            builder.position_at_end(entry);
            builder.build_return(None).or_llvm_err()?;
            self.add_alwaysinline_attr(pop_fn);
        }
        Ok(())
    }

    /// Reload the base when the full execution context replaces the minimal TLS array.
    fn emit_tls_slot_base(
        &self, module: &Module<'ctx>, get_context: Option<FunctionValue<'ctx>>,
    ) -> super::error::Result<FunctionValue<'ctx>> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let pointer = ctx.ptr_type(AddressSpace::default());
        let function = self.get_or_declare_fn(module, "verum_tls_slot_base", pointer.fn_type(&[], false));
        Self::clear_runtime_body(function)?;
        let builder = ctx.create_builder();
        builder.position_at_end(ctx.append_basic_block(function, "entry"));
        let base = if let Some(get_context) = get_context {
            let context = builder.build_call(get_context, &[], "ec").or_llvm_err()?
                .basic_value_or("missing execution context")?.into_pointer_value();
            // SAFETY: EC_TLS_SLOTS starts the array of words in every execution context.
            unsafe { builder.build_in_bounds_gep(ctx.i8_type(), context, &[word.const_int(Self::EC_TLS_SLOTS, false)], "slots") }.or_llvm_err()?
        } else {
            let array = word.array_type(Self::TLS_SLOT_COUNT as u32);
            let global = module.get_global("__verum_tls_slots").unwrap_or_else(|| {
                let global = module.add_global(array, None, "__verum_tls_slots");
                global.set_initializer(&array.const_zero());
                global.set_linkage(verum_llvm::module::Linkage::Internal);
                global.set_thread_local(true);
                global
            });
            global.as_pointer_value()
        };
        builder.build_return(Some(&base)).or_llvm_err()?;
        Ok(function)
    }

    /// The getter, setter and managed borrow all address the same bounded word.
    fn emit_tls_slot_address(
        &self, module: &Module<'ctx>, base_fn: FunctionValue<'ctx>,
    ) -> super::error::Result<FunctionValue<'ctx>> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let pointer = ctx.ptr_type(AddressSpace::default());
        let function = self.get_or_declare_fn(module, "verum_tls_slot_address", pointer.fn_type(&[word.into()], false));
        if function.count_basic_blocks() != 0 { return Ok(function); }
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(function, "entry");
        let valid = ctx.append_basic_block(function, "in_bounds");
        let invalid = ctx.append_basic_block(function, "invalid_slot");
        builder.position_at_end(entry);
        let slot = function.get_first_param().or_internal("missing TLS slot")?.into_int_value();
        let in_bounds = builder.build_int_compare(IntPredicate::ULT, slot, word.const_int(Self::TLS_SLOT_COUNT, false), "valid").or_llvm_err()?;
        builder.build_conditional_branch(in_bounds, valid, invalid).or_llvm_err()?;
        builder.position_at_end(invalid);
        let trap = self.get_or_declare_fn(module, "llvm.trap", ctx.void_type().fn_type(&[], false));
        builder.build_call(trap, &[], "").or_llvm_err()?;
        builder.build_unreachable().or_llvm_err()?;
        builder.position_at_end(valid);
        let base = builder.build_call(base_fn, &[], "slots").or_llvm_err()?
            .basic_value_or("missing TLS slots")?.into_pointer_value();
        // SAFETY: both layouts start at the first word and slot is strictly below count.
        let address = unsafe { builder.build_in_bounds_gep(word, base, &[slot], "slot_address") }.or_llvm_err()?;
        builder.build_return(Some(&address)).or_llvm_err()?;
        Ok(function)
    }

    /// Emit TLS slot operations as LLVM IR.
    pub fn emit_tls_operations(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let void_type = ctx.void_type();

        let base_fn = self.emit_tls_slot_base(module, None)?;
        let address_fn = self.emit_tls_slot_address(module, base_fn)?;
        let get_type = i64_type.fn_type(&[i64_type.into()], false);
        let get_fn = self.get_or_declare_fn(module, "verum_tls_get", get_type);
        if get_fn.count_basic_blocks() == 0 {
            let builder = ctx.create_builder();
            builder.position_at_end(ctx.append_basic_block(get_fn, "entry"));
            let slot = get_fn.get_first_param().or_internal("missing TLS slot")?;
            let address = builder.build_call(address_fn, &[slot.into()], "cell").or_llvm_err()?
                .basic_value_or("missing TLS address")?.into_pointer_value();
            super::static_scalar::tls_operation(ctx, module, &builder, get_fn, slot.into_int_value(), address, None)?;
        }

        let set_type = void_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        let set_fn = self.get_or_declare_fn(module, "verum_tls_set", set_type);
        if set_fn.count_basic_blocks() == 0 {
            let builder = ctx.create_builder();
            builder.position_at_end(ctx.append_basic_block(set_fn, "entry"));
            let slot = set_fn.get_first_param().or_internal("missing TLS slot")?;
            let value = set_fn.get_nth_param(1).or_internal("missing TLS value")?;
            let address = builder.build_call(address_fn, &[slot.into()], "cell").or_llvm_err()?
                .basic_value_or("missing TLS address")?.into_pointer_value();
            super::static_scalar::tls_operation(ctx, module, &builder, set_fn, slot.into_int_value(), address, Some(value.into_int_value()))?;
        }

        // ====================================================================
        Ok(())
    }

    // ========================================================================
    // Synchronization — mutex/condvar/futex in LLVM IR
    // ========================================================================

    /// Emit mutex and condvar operations as LLVM IR using LLVM atomics.
    /// These replace the C implementations in verum_platform.c.
    pub fn emit_sync_primitives(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        // Declare futex wait/wake (platform-specific, resolved at link time)
        if module.get_function("verum_futex_wait").is_none() {
            let fn_type =
                i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false);
            module.add_function("verum_futex_wait", fn_type, None);
        }
        if module.get_function("verum_futex_wake").is_none() {
            let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
            module.add_function("verum_futex_wake", fn_type, None);
        }

        // verum_spinlock_lock(lock_addr: i64) → i64 (always 0)
        // Pure-atomics CAS spin loop (0→1 acquire) with a sleep backoff —
        // the FfiExtended SpinlockLock (0xB2) arm calls this; it was
        // previously declared nowhere, so every AOT spinlock_lock call
        // site link-failed or read garbage (the is_locked conformance
        // test was the canary).  Futex wait/wake remain the OS-parking
        // follow-up; this lock needs no OS at all.
        let spin_type = i64_type.fn_type(&[i64_type.into()], false);
        let spin_fn =
            super::error::get_or_declare_function(module, "verum_spinlock_lock", spin_type);
        if spin_fn.count_basic_blocks() == 0 {
            let builder = ctx.create_builder();
            let entry = ctx.append_basic_block(spin_fn, "entry");
            let loop_bb = ctx.append_basic_block(spin_fn, "spin");
            let retry_bb = ctx.append_basic_block(spin_fn, "retry");
            let done_bb = ctx.append_basic_block(spin_fn, "done");
            builder.position_at_end(entry);
            let addr = spin_fn
                .get_first_param()
                .or_internal("missing first param")?
                .into_int_value();
            let lock_ptr = builder
                .build_int_to_ptr(addr, ptr_type, "lock_ptr")
                .or_llvm_err()?;
            builder.build_unconditional_branch(loop_bb).or_llvm_err()?;
            builder.position_at_end(loop_bb);
            let cas = builder
                .build_cmpxchg(
                    lock_ptr,
                    i32_type.const_zero(),
                    i32_type.const_int(1, false),
                    verum_llvm::AtomicOrdering::SequentiallyConsistent,
                    verum_llvm::AtomicOrdering::SequentiallyConsistent,
                )
                .or_llvm_err()?;
            let acquired = builder
                .build_extract_value(cas, 1, "acquired")
                .or_llvm_err()?
                .into_int_value();
            builder
                .build_conditional_branch(acquired, done_bb, retry_bb)
                .or_llvm_err()?;
            builder.position_at_end(retry_bb);
            let sleep_type = void_type.fn_type(&[i64_type.into()], false);
            let sleep_fn = super::error::get_or_declare_function(
                module,
                "verum_time_sleep_nanos",
                sleep_type,
            );
            builder
                .build_call(sleep_fn, &[i64_type.const_int(1_000, false).into()], "")
                .or_llvm_err()?;
            builder.build_unconditional_branch(loop_bb).or_llvm_err()?;
            builder.position_at_end(done_bb);
            builder
                .build_return(Some(&i64_type.const_zero()))
                .or_llvm_err()?;
        }

        // verum_mutex_init(mutex_ptr: ptr) → void
        // Stores 0 to the i32 at mutex_ptr
        let init_type = void_type.fn_type(&[ptr_type.into()], false);
        let init_fn = super::error::get_or_declare_function(module, "verum_mutex_init", init_type);
        if init_fn.count_basic_blocks() == 0 {
            let builder = ctx.create_builder();
            let entry = ctx.append_basic_block(init_fn, "entry");
            builder.position_at_end(entry);
            let m = init_fn
                .get_first_param()
                .or_internal("missing first param")?
                .into_pointer_value();
            builder
                .build_store(m, i32_type.const_zero())
                .or_llvm_err()?;
            builder.build_return(None).or_llvm_err()?;
        }

        // verum_mutex_trylock(mutex_ptr: ptr) → i64 (1=acquired, 0=failed)
        let trylock_type = i64_type.fn_type(&[ptr_type.into()], false);
        let trylock_fn = super::error::get_or_declare_function(module, "verum_mutex_trylock", trylock_type);
        if trylock_fn.count_basic_blocks() == 0 {
            let builder = ctx.create_builder();
            let entry = ctx.append_basic_block(trylock_fn, "entry");
            builder.position_at_end(entry);
            let m = trylock_fn
                .get_first_param()
                .or_internal("missing first param")?
                .into_pointer_value();
            // CAS: 0 → 1 (acquire)
            let cas = builder
                .build_cmpxchg(
                    m,
                    i32_type.const_zero(),
                    i32_type.const_int(1, false),
                    verum_llvm::AtomicOrdering::Acquire,
                    verum_llvm::AtomicOrdering::Monotonic,
                )
                .or_llvm_err()?;
            let success = builder
                .build_extract_value(cas, 1, "ok")
                .or_llvm_err()?
                .into_int_value();
            let result = builder
                .build_int_z_extend(success, i64_type, "result")
                .or_llvm_err()?;
            builder.build_return(Some(&result)).or_llvm_err()?;
        }

        // verum_cond_init(condvar_ptr: ptr) → void
        let cond_init_type = void_type.fn_type(&[ptr_type.into()], false);
        let cond_init_fn = super::error::get_or_declare_function(module, "verum_cond_init", cond_init_type);
        if cond_init_fn.count_basic_blocks() == 0 {
            let builder = ctx.create_builder();
            let entry = ctx.append_basic_block(cond_init_fn, "entry");
            builder.position_at_end(entry);
            let cv = cond_init_fn
                .get_first_param()
                .or_internal("missing first param")?
                .into_pointer_value();
            builder
                .build_store(cv, i32_type.const_zero())
                .or_llvm_err()?;
            builder.build_return(None).or_llvm_err()?;
        }

        // Mutex lock/unlock and condvar signal/broadcast — LLVM IR implementations
        // are ready but currently disabled. Enable when needed:
        // self.emit_mutex_lock(module)?;
        // self.emit_mutex_unlock(module)?;
        // self.emit_cond_signal(module)?;
        // self.emit_cond_broadcast(module)?;
        Ok(())
    }

    /// verum_mutex_lock(m: ptr) → void
    /// 3-state futex mutex: 0=unlocked, 1=locked-no-waiters, 2=locked-with-waiters
    fn emit_mutex_lock(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = void_type.fn_type(&[ptr_type.into()], false);
        let func = super::error::get_or_declare_function(module, "verum_mutex_lock", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let try_cas = ctx.append_basic_block(func, "try_cas");
        let contended = ctx.append_basic_block(func, "contended");
        let spin_loop = ctx.append_basic_block(func, "spin_loop");
        let locked = ctx.append_basic_block(func, "locked");

        let m = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_pointer_value();
        let zero = i32_type.const_zero();
        let one = i32_type.const_int(1, false);
        let two = i32_type.const_int(2, false);

        // entry: try fast CAS 0 → 1
        builder.position_at_end(entry);
        builder.build_unconditional_branch(try_cas).or_llvm_err()?;

        // try_cas: CAS(0 → 1, acquire)
        builder.position_at_end(try_cas);
        let cas = builder
            .build_cmpxchg(
                m,
                zero,
                one,
                verum_llvm::AtomicOrdering::Acquire,
                verum_llvm::AtomicOrdering::Monotonic,
            )
            .or_llvm_err()?;
        let cas_ok = builder
            .build_extract_value(cas, 1, "fast_ok")
            .or_llvm_err()?
            .into_int_value();
        builder
            .build_conditional_branch(cas_ok, locked, contended)
            .or_llvm_err()?;

        // The owner may unlock after our failed CAS. In that case this
        // exchange acquires the mutex; waiting would strand its new owner.
        builder.position_at_end(contended);
        let previous = builder
            .build_atomicrmw(
                verum_llvm::AtomicRMWBinOp::Xchg,
                m,
                two,
                verum_llvm::AtomicOrdering::Acquire,
            )
            .or_llvm_err()?;
        let acquired = builder
            .build_int_compare(IntPredicate::EQ, previous, zero, "acquired_contended")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(acquired, locked, spin_loop)
            .or_llvm_err()?;

        // spin_loop: futex_wait, then try xchg(2)
        builder.position_at_end(spin_loop);
        let m_as_i64 = builder
            .build_ptr_to_int(m, i64_type, "m_i64")
            .or_llvm_err()?;
        let ft = i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false);
        let futex_wait = super::error::get_or_declare_function(module, "verum_futex_wait", ft);
        builder
            .build_call(
                futex_wait,
                &[
                    m_as_i64.into(),
                    i64_type.const_int(2, false).into(),
                    i64_type.const_zero().into(),
                ],
                "",
            )
            .or_llvm_err()?;
        let exchanged = builder
            .build_atomicrmw(
                verum_llvm::AtomicRMWBinOp::Xchg,
                m,
                two,
                verum_llvm::AtomicOrdering::Acquire,
            )
            .or_llvm_err()?;
        let got_lock = builder
            .build_int_compare(IntPredicate::EQ, exchanged, zero, "got")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(got_lock, locked, spin_loop)
            .or_llvm_err()?;

        // locked: return
        builder.position_at_end(locked);
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_mutex_unlock(m: ptr) → void
    fn emit_mutex_unlock(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = void_type.fn_type(&[ptr_type.into()], false);
        let func = super::error::get_or_declare_function(module, "verum_mutex_unlock", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let was_contended = ctx.append_basic_block(func, "was_contended");
        let done = ctx.append_basic_block(func, "done");

        let m = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_pointer_value();
        let zero = i32_type.const_zero();
        let one = i32_type.const_int(1, false);
        let two = i32_type.const_int(2, false);

        // entry: prev = fetch_sub(1, release)
        builder.position_at_end(entry);
        let prev = builder
            .build_atomicrmw(
                verum_llvm::AtomicRMWBinOp::Sub,
                m,
                one,
                verum_llvm::AtomicOrdering::Release,
            )
            .or_llvm_err()?;
        let was_two = builder
            .build_int_compare(IntPredicate::EQ, prev, two, "was2")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(was_two, was_contended, done)
            .or_llvm_err()?;

        // was_contended: store 0, futex_wake(1)
        builder.position_at_end(was_contended);
        builder.build_store(m, zero).or_llvm_err()?;
        let m_as_i64 = builder
            .build_ptr_to_int(m, i64_type, "m_i64")
            .or_llvm_err()?;
        let ft = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        let futex_wake = super::error::get_or_declare_function(module, "verum_futex_wake", ft);
        builder
            .build_call(
                futex_wake,
                &[m_as_i64.into(), i64_type.const_int(1, false).into()],
                "",
            )
            .or_llvm_err()?;
        builder.build_unconditional_branch(done).or_llvm_err()?;

        // done
        builder.position_at_end(done);
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_cond_signal(cv: ptr) → void
    fn emit_cond_signal(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = void_type.fn_type(&[ptr_type.into()], false);
        let func = super::error::get_or_declare_function(module, "verum_cond_signal", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let cv = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_pointer_value();
        // atomic_fetch_add(seq, 1, release)
        builder
            .build_atomicrmw(
                verum_llvm::AtomicRMWBinOp::Add,
                cv,
                i32_type.const_int(1, false),
                verum_llvm::AtomicOrdering::Release,
            )
            .or_llvm_err()?;
        // futex_wake(cv, 1)
        let cv_i64 = builder
            .build_ptr_to_int(cv, i64_type, "cv_i64")
            .or_llvm_err()?;
        let ft = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        let futex_wake = super::error::get_or_declare_function(module, "verum_futex_wake", ft);
        builder
            .build_call(
                futex_wake,
                &[cv_i64.into(), i64_type.const_int(1, false).into()],
                "",
            )
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_cond_broadcast(cv: ptr) → void
    fn emit_cond_broadcast(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = void_type.fn_type(&[ptr_type.into()], false);
        let func = super::error::get_or_declare_function(module, "verum_cond_broadcast", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let cv = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_pointer_value();
        builder
            .build_atomicrmw(
                verum_llvm::AtomicRMWBinOp::Add,
                cv,
                i32_type.const_int(1, false),
                verum_llvm::AtomicOrdering::Release,
            )
            .or_llvm_err()?;
        let cv_i64 = builder
            .build_ptr_to_int(cv, i64_type, "cv_i64")
            .or_llvm_err()?;
        let ft = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        let futex_wake = super::error::get_or_declare_function(module, "verum_futex_wake", ft);
        // Wake all waiters (INT_MAX)
        builder
            .build_call(
                futex_wake,
                &[cv_i64.into(), i64_type.const_int(0x7FFFFFFF, false).into()],
                "",
            )
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // Exception handling — setjmp/longjmp in LLVM IR
    // ========================================================================

    /// Emit exception handling functions.
    ///
    /// On macOS the try/throw sites bind libSystem `_setjmp` / `longjmp`
    /// (acceptable per the no-libc boundary rule), so the bodyless
    /// declarations are pre-seeded here with the correct attributes.  On
    /// Linux / other Unix the sites emit LLVM's `llvm.eh.sjlj.setjmp` /
    /// `llvm.eh.sjlj.longjmp` intrinsics inline (libc-free — see
    /// `vbc_lowering.rs` TryBegin and `emit_exception_ir`); no bare libc
    /// `setjmp` / `longjmp` symbol is ever referenced, so none is declared.
    fn emit_exception_handling(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        // Declare setjmp/longjmp (libSystem, resolved at link time) ONLY on
        // the macOS boundary path. The Linux path is libc-free (sjlj
        // intrinsics), so emitting bare libc declarations here would be a
        // spurious no-libc-surface entry even if never referenced.
        if super::target_triple::target_is_darwin(module) {
            let void_type = ctx.void_type();
            let setjmp = super::error::get_or_declare_returns_twice_function(
                module,
                ctx,
                "_setjmp",
                i32_type.fn_type(&[ptr_type.into()], false),
            );
            super::error::mark_platform_extern(ctx, setjmp);
            let longjmp = super::error::get_or_declare_function(
                module,
                "longjmp",
                void_type.fn_type(&[ptr_type.into(), i32_type.into()], false),
            );
            super::error::mark_platform_extern(ctx, longjmp);
            longjmp.add_attribute(
                AttributeLoc::Function,
                ctx.create_enum_attribute(
                    verum_llvm::attributes::Attribute::get_named_enum_kind_id("noreturn"),
                    0,
                ),
            );
        }

        // Exception handler stack globals
        // @__verum_exception_stack — array of jmp_buf pointers
        // @__verum_exception_depth — current depth
        if module.get_global("__verum_exception_depth").is_none() {
            let g = module.add_global(i64_type, None, "__verum_exception_depth");
            g.set_initializer(&i64_type.const_zero());
            g.set_linkage(verum_llvm::module::Linkage::Internal);
        }

        // verum_exception_push() → ptr (returns pointer to jmp_buf)
        // verum_exception_pop() → void
        // verum_exception_throw(value: i64) → noreturn
        // verum_exception_get() → i64
        // These are extern declarations resolved at link time.
        // Will be implemented as LLVM IR when we add proper invoke/landingpad
        // or sjlj intrinsics for exception handling.
        Ok(())
    }

    // ========================================================================
    // Context system — provide/get/end in LLVM IR
    // ========================================================================
    //
    // CTX-AOT-INCOHERENCE-1 leg 3: the former `emit_context_system` here
    // emitted return-0 STUB bodies for verum_ctx_get/provide/end (plus dead
    // `__verum_context_stack` / `__verum_context_count` globals) with an
    // i64 type_id signature that also disagreed with the i32 signature
    // declared by `emit_context_system_decls`. It was never called — dead
    // but linkable, i.e. silent-wrong if it ever won the get_or_declare
    // race — so it has been REMOVED. The live family is:
    //   * `emit_context_system_decls` (declarations, i32 type_id), and
    //   * `emit_context_system_ir` (real bodies over the execution-context
    //     bindings array) — the working fallback that whole-program AOT
    //     currently reaches because the compiled `core.runtime.ctx_bridge`
    //     module is not yet linked into user binaries.
    // The ONE forbidden state (a linkable silent no-op body) is gone.

    // ========================================================================
    // Threading — spawn/join via pthread
    // ========================================================================

    fn emit_threading(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _ptr_type = ctx.ptr_type(AddressSpace::default());

        // Thread operations — extern declarations resolved at link time.
        // pthread_create requires a C function pointer callback, so these
        // are implemented as LLVM IR in emit_threading_ir() above.
        let decls: &[(&str, verum_llvm::types::FunctionType<'ctx>)] = &[
            (
                "verum_thread_spawn",
                i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
            ),
            // verum_thread_spawn_multi: packed-pointer trampoline,
            // 1-arg `(i64) -> i64` ABI.  The body is emitted by
            // `emit_thread_spawn_multi_ir` (line ~18915); this extern
            // declaration must match that signature.  Pre-fix had the
            // legacy 3-arg `(i64, ptr, i32) -> i64` shape, which the
            // signature-mismatch registry flagged as a cross-site
            // conflict.  Task #19 (memory §G) close-out for the
            // verum_thread_spawn_multi family.
            (
                "verum_thread_spawn_multi",
                i64_type.fn_type(&[i64_type.into()], false),
            ),
            (
                "verum_thread_join",
                i64_type.fn_type(&[i64_type.into()], false),
            ),
            (
                "verum_thread_is_done",
                i64_type.fn_type(&[i64_type.into()], false),
            ),
            (
                "verum_thread_get_result",
                i64_type.fn_type(&[i64_type.into()], false),
            ),
        ];
        for (name, fn_type) in decls {
            if module.get_function(name).is_none() {
                module.add_function(name, *fn_type, None);
            }
        }
        Ok(())
    }

    // ========================================================================
    // Channels — built on mutex/condvar
    // ========================================================================

    fn emit_channels(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let decls: &[(&str, verum_llvm::types::FunctionType<'ctx>)] = &[
            (
                "verum_chan_new",
                i64_type.fn_type(&[i64_type.into()], false),
            ),
            (
                "verum_chan_send",
                i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
            ),
            (
                "verum_chan_recv",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into()], false),
            ),
            (
                "verum_chan_try_send",
                i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
            ),
            (
                "verum_chan_try_recv",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into()], false),
            ),
            (
                "verum_chan_close",
                void_type.fn_type(&[i64_type.into()], false),
            ),
            (
                "verum_chan_len",
                i64_type.fn_type(&[i64_type.into()], false),
            ),
            (
                "verum_chan_is_closed",
                i64_type.fn_type(&[i64_type.into()], false),
            ),
            (
                "verum_chan_is_empty",
                i64_type.fn_type(&[i64_type.into()], false),
            ),
            (
                "verum_chan_is_full",
                i64_type.fn_type(&[i64_type.into()], false),
            ),
        ];
        for (name, fn_type) in decls {
            if module.get_function(name).is_none() {
                module.add_function(name, *fn_type, None);
            }
        }
        Ok(())
    }

    // ========================================================================
    // Panic handler
    // ========================================================================

    fn emit_panic(&self, _module: &Module<'ctx>) -> super::error::Result<()> {
        // verum_panic is already declared in emit_core_declarations with noreturn attribute.
        Ok(())
    }

    // ========================================================================
    // Context system declarations
    // ========================================================================

    fn emit_context_system_decls(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let decls: &[(&str, verum_llvm::types::FunctionType<'ctx>)] = &[
            ("verum_ctx_get", i64_type.fn_type(&[i32_type.into()], false)),
            (
                "verum_ctx_provide",
                void_type.fn_type(&[i32_type.into(), i64_type.into(), i64_type.into()], false),
            ),
            (
                "verum_ctx_end",
                void_type.fn_type(&[i64_type.into()], false),
            ),
            (
                "verum_context_provide",
                void_type.fn_type(&[i64_type.into(), ptr_type.into(), ptr_type.into()], false),
            ),
            (
                "verum_context_pop",
                void_type.fn_type(&[i64_type.into()], false),
            ),
        ];
        for (name, fn_type) in decls {
            if module.get_function(name).is_none() {
                module.add_function(name, *fn_type, None);
            }
        }
        Ok(())
    }

    // ========================================================================
    // CBGR check stubs
    // ========================================================================

    /// CBGR memory safety stubs — always return true (valid).
    ///
    /// ThinRef layout: { ptr: ptr, generation: u32, epoch_and_caps: u32 } = 16 bytes
    /// FatRef layout (per `core/mem/fat_ref.vr` `@repr(C, size(32), align(8))`):
    ///   { ptr: ptr, generation: u32, epoch_and_caps: u32,
    ///     metadata: i64, offset_from_base: u32, reserved: u32 } = 32 bytes
    /// The check stubs below only read the first 3 fields (offsets 0/8/12)
    /// which are common to both shapes, so a single emit handles both.
    /// AllocationHeader: the canonical 32-byte header before the user
    /// pointer (`verum_common::layout::ALLOCATION_HEADER_*`).
    fn emit_cbgr_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i1_type = ctx.bool_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let builder = ctx.create_builder();

        let i32_type = ctx.i32_type();

        // Helper: ensure verum_cbgr_validate_ref is declared
        let validate_fn_type = i1_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        if module.get_function("verum_cbgr_validate_ref").is_none() {
            module.add_function("verum_cbgr_validate_ref", validate_fn_type, None);
        }

        // ThinRef and FatRef share their first three fields. Their public
        // checks use the same snapshot/current-authority validator as Deref,
        // ChkRef and retained copying; no separate packing convention exists.
        for (name, required) in [
            ("verum_cbgr_check", verum_common::cbgr::caps::READ),
            ("verum_cbgr_check_write", verum_common::cbgr::caps::WRITE),
            ("verum_cbgr_check_fat", verum_common::cbgr::caps::READ),
        ] {
            let fn_type = i1_type.fn_type(&[ptr_type.into()], false);
            let func = self.get_or_declare_fn(module, name, fn_type);
            if func.count_basic_blocks() != 0 { continue; }
            let entry = ctx.append_basic_block(func, "entry");
            builder.position_at_end(entry);
            let ref_ptr = func.get_nth_param(0).or_internal("reference storage")?
                .into_pointer_value();
            let mut cbgr = super::cbgr::CbgrLowering::new(ctx);
            let reference = builder.build_load(cbgr.thin_ref_type(), ref_ptr, "snapshot")
                .or_llvm_err()?.into_struct_value();
            let result = cbgr.reference_is_valid(&builder, module, reference, required)?;
            builder.build_return(Some(&result)).or_llvm_err()?;
        }

        // verum_cbgr_epoch_begin(): increment global epoch with overflow detection
        {
            let fn_type = void_type.fn_type(&[], false);
            let func = self.get_or_declare_fn(module, "verum_cbgr_epoch_begin", fn_type);
            if func.count_basic_blocks() > 0 { /* already emitted */
            } else {
                let entry = ctx.append_basic_block(func, "entry");
                let overflow_bb = ctx.append_basic_block(func, "epoch_overflow");
                let ok_bb = ctx.append_basic_block(func, "epoch_ok");
                builder.position_at_end(entry);

                // Single global epoch counter — used by epoch_begin, current_epoch,
                // and allocation paths. Named "global_epoch" to match runtime.rs references.
                let epoch_global = module.get_global("global_epoch").unwrap_or_else(|| {
                    let g = module.add_global(i64_type, None, "global_epoch");
                    g.set_linkage(verum_llvm::module::Linkage::Internal);
                    g.set_initializer(&i64_type.const_int(0, false));
                    g
                });

                // Load current epoch
                let current = builder
                    .build_load(i64_type, epoch_global.as_pointer_value(), "cur_epoch")
                    .or_llvm_err()?
                    .into_int_value();

                // Check overflow: epoch is stored as i16 in ThinRef (max 65535)
                let max_epoch = i64_type.const_int(65535, false);
                let is_overflow = builder
                    .build_int_compare(
                        IntPredicate::UGE,
                        current,
                        max_epoch,
                        "epoch_overflow_check",
                    )
                    .or_llvm_err()?;

                builder
                    .build_conditional_branch(is_overflow, overflow_bb, ok_bb)
                    .or_llvm_err()?;

                // Overflow path: write diagnostic then abort
                builder.position_at_end(overflow_bb);

                // Emit verum_internal_write(2, msg, len) to stderr before exiting.
                // **No libc** — route through the canonical wrapper which
                // dispatches to direct syscall (Linux) / libSystem (macOS) /
                // kernel32 (Windows).  See `runtime.rs::get_or_declare_write`.
                let msg = "CBGR fatal: epoch counter overflow (>65535)\n";
                let msg_global = builder
                    .build_global_string_ptr(msg, "epoch_overflow_msg")
                    .or_llvm_err()?;
                let write_fn_type =
                    i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false);
                let write_fn = module
                    .get_function("verum_internal_write")
                    .unwrap_or_else(|| {
                        module.add_function("verum_internal_write", write_fn_type, None)
                    });
                builder
                    .build_call(
                        write_fn,
                        &[
                            i64_type.const_int(2, false).into(), // fd = stderr
                            msg_global.as_pointer_value().into(),
                            i64_type.const_int(msg.len() as u64, false).into(),
                        ],
                        "",
                    )
                    .or_llvm_err()?;

                let exit_fn_type = void_type.fn_type(&[i64_type.into()], false);
                let exit_fn = module
                    .get_function("verum_internal_exit_i64")
                    .unwrap_or_else(|| {
                        let f = module.add_function("verum_internal_exit_i64", exit_fn_type, None);
                        f.add_attribute(
                            AttributeLoc::Function,
                            ctx.create_string_attribute("noreturn", ""),
                        );
                        f
                    });
                builder
                    .build_call(exit_fn, &[i64_type.const_int(134, false).into()], "")
                    .or_llvm_err()?;
                builder.build_unreachable().or_llvm_err()?;

                // Normal path: increment and store
                builder.position_at_end(ok_bb);
                let incremented = builder
                    .build_int_add(current, i64_type.const_int(1, false), "new_epoch")
                    .or_llvm_err()?;
                builder
                    .build_store(epoch_global.as_pointer_value(), incremented)
                    .or_llvm_err()?;

                builder.build_return(None).or_llvm_err()?;
            }
        }

        // The body is emitted as target LLVM IR by RuntimeLowering::emit_cbgr_allocate.
        {
            let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
            if module.get_function("verum_cbgr_allocate").is_none() {
                module.add_function("verum_cbgr_allocate", fn_type, None);
            }
        }

        // ====================================================================
        // Real CBGR validation — generational + epoch checks
        // (header offsets are the canonical verum_common::layout ones)
        // ====================================================================
        //

        // AllocationHeader layout (32 bytes before user pointer):
        //  generation @ 8 (i32)     — canonical layout
        //  epoch      @ 12 (i16), capabilities @ 14 (i16)
        //

        // ThinRef layout: { ptr: i64, generation: i32, epoch_and_caps: i32 }

        // verum_cbgr_validate_ref(user_ptr: i64, expected_gen_epoch: i64) -> i1
        //

        // expected_gen_epoch packing:
        //  bits 0..31  = expected generation (i32)
        //  bits 32..47 = expected epoch (i16)
        //  bits 48..63 = required capabilities (i16; 0 = generation+epoch only)
        //
        // Delegates to verum.heap.slot.transition(Action::Validate) so membership
        // in the live allocation registry is established under the bucket lock
        // before any header field is read (T2719).
        {
            let fn_type = i1_type.fn_type(&[i64_type.into(), i64_type.into()], false);
            let func = self.get_or_declare_fn(module, "verum_cbgr_validate_ref", fn_type);
            if func.count_basic_blocks() > 0 { /* already emitted */
            } else {
                super::heap_slot_registry::emit(module)?;
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);

                let user_ptr = func
                    .get_nth_param(0)
                    .or_internal("missing param 0")?
                    .into_int_value();
                let expected_packed = func
                    .get_nth_param(1)
                    .or_internal("missing param 1")?
                    .into_int_value();

                let user_ptr_ptr = builder
                    .build_int_to_ptr(user_ptr, ptr_type, "user_ptr_ptr")
                    .or_llvm_err()?;
                let valid_word = super::heap_slot_registry::call(
                    module,
                    &builder,
                    super::heap_slot_registry::Action::Validate,
                    user_ptr_ptr,
                    expected_packed,
                    i64_type.const_zero(),
                    0,
                )?;
                let result = builder
                    .build_int_compare(
                        IntPredicate::NE,
                        valid_word,
                        i64_type.const_zero(),
                        "valid",
                    )
                    .or_llvm_err()?;
                builder.build_return(Some(&result)).or_llvm_err()?;
            }
        }

        // verum_cbgr_panic(user_ptr: i64, expected: i64, actual: i64) -> void
        //

        // Cold-path abort when a CBGR validation fails.
        // Calls _exit(134) which is the SIGABRT equivalent exit code.
        {
            let fn_type =
                void_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false);
            let func = self.get_or_declare_fn(module, "verum_cbgr_panic", fn_type);
            if func.count_basic_blocks() > 0 { /* already emitted */
            } else {
                // Mark as cold — this should never be on the hot path
                func.add_attribute(
                    AttributeLoc::Function,
                    ctx.create_string_attribute("cold", ""),
                );
                // noreturn
                func.add_attribute(
                    AttributeLoc::Function,
                    ctx.create_string_attribute("noreturn", ""),
                );

                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);

                // Declare _exit(i64) -> void (matches existing convention)
                let exit_fn = module
                    .get_function("verum_internal_exit_i64")
                    .unwrap_or_else(|| {
                        let exit_type = void_type.fn_type(&[i64_type.into()], false);
                        let f = module.add_function("verum_internal_exit_i64", exit_type, None);
                        f.add_attribute(
                            AttributeLoc::Function,
                            ctx.create_string_attribute("noreturn", ""),
                        );
                        f
                    });

                // _exit(1) — unified exit code for panic/assert failure.
                // Matches interpreter behavior (InterpreterError → exit 1).
                builder
                    .build_call(exit_fn, &[i64_type.const_int(1, false).into()], "")
                    .or_llvm_err()?;
                builder.build_unreachable().or_llvm_err()?;
            }
        }

        // ====================================================================
        // Shared<T> reference counting
        // ====================================================================
        //

        // AllocationHeader layout (32 bytes before user pointer):
        //  offset 12: ref_count (i32, atomic)
        //

        // verum_shared_inc_ref(ptr: i64) -> void
        //  Atomically increments ref_count. No-op if ptr == 0.
        //

        // verum_shared_dec_ref(ptr: i64) -> i1
        //  Atomically decrements ref_count. Returns true if it reached 0.
        //  No-op (returns false) if ptr == 0.

        // ---- verum_shared_inc_ref(ptr: i64) -> void ----
        {
            let fn_type = void_type.fn_type(&[i64_type.into()], false);
            let func = self.get_or_declare_fn(module, "verum_shared_inc_ref", fn_type);
            if func.count_basic_blocks() > 0 { /* already emitted */
            } else {
                let entry = ctx.append_basic_block(func, "entry");
                let do_inc = ctx.append_basic_block(func, "do_inc");
                let ret_bb = ctx.append_basic_block(func, "ret");
                builder.position_at_end(entry);

                let ptr_val = func
                    .get_nth_param(0)
                    .or_internal("missing param 0")?
                    .into_int_value();

                // if (ptr == 0) return
                let is_null = builder
                    .build_int_compare(IntPredicate::EQ, ptr_val, i64_type.const_zero(), "is_null")
                    .or_llvm_err()?;
                builder
                    .build_conditional_branch(is_null, ret_bb, do_inc)
                    .or_llvm_err()?;

                builder.position_at_end(ret_bb);
                builder.build_return(None).or_llvm_err()?;

                builder.position_at_end(do_inc);
                // header_ptr = inttoptr(ptr - 32)
                let header_int = builder
                    .build_int_sub(ptr_val, i64_type.const_int(verum_common::layout::ALLOCATION_HEADER_SIZE, false), "header_int")
                    .or_llvm_err()?;
                let header_ptr = builder
                    .build_int_to_ptr(header_int, ptr_type, "header_ptr")
                    .or_llvm_err()?;
                // rc_ptr = header_ptr + 12 (ref_count offset)
                let i8_type = ctx.i8_type();
                // SAFETY: GEP into the CBGR header to access the reference count at a fixed offset; the header is valid for all managed allocations
                let rc_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            header_ptr,
                            &[i64_type.const_int(12, false)],
                            "rc_ptr",
                        )
                        .or_llvm_err()?
                };
                // atomic_fetch_add(&rc, 1, AcquireRelease)
                builder
                    .build_atomicrmw(
                        verum_llvm::AtomicRMWBinOp::Add,
                        rc_ptr,
                        i32_type.const_int(1, false),
                        verum_llvm::AtomicOrdering::AcquireRelease,
                    )
                    .or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // ---- verum_shared_dec_ref(ptr: i64) -> i1 ----
        //  Returns true (1) if ref_count reached 0, false (0) otherwise.
        {
            let fn_type = i1_type.fn_type(&[i64_type.into()], false);
            let func = self.get_or_declare_fn(module, "verum_shared_dec_ref", fn_type);
            if func.count_basic_blocks() > 0 { /* already emitted */
            } else {
                let entry = ctx.append_basic_block(func, "entry");
                let do_dec = ctx.append_basic_block(func, "do_dec");
                let null_ret = ctx.append_basic_block(func, "null_ret");
                let was_one = ctx.append_basic_block(func, "was_one");
                let not_zero = ctx.append_basic_block(func, "not_zero");
                builder.position_at_end(entry);

                let ptr_val = func
                    .get_nth_param(0)
                    .or_internal("missing param 0")?
                    .into_int_value();

                // if (ptr == 0) return false
                let is_null = builder
                    .build_int_compare(IntPredicate::EQ, ptr_val, i64_type.const_zero(), "is_null")
                    .or_llvm_err()?;
                builder
                    .build_conditional_branch(is_null, null_ret, do_dec)
                    .or_llvm_err()?;

                builder.position_at_end(null_ret);
                builder
                    .build_return(Some(&i1_type.const_int(0, false)))
                    .or_llvm_err()?;

                builder.position_at_end(do_dec);
                // header_ptr = inttoptr(ptr - 32)
                let header_int = builder
                    .build_int_sub(ptr_val, i64_type.const_int(verum_common::layout::ALLOCATION_HEADER_SIZE, false), "header_int")
                    .or_llvm_err()?;
                let header_ptr = builder
                    .build_int_to_ptr(header_int, ptr_type, "header_ptr")
                    .or_llvm_err()?;
                // rc_ptr = header_ptr + 12 (ref_count offset)
                let i8_type = ctx.i8_type();
                // SAFETY: GEP into the CBGR header to access the reference count at a fixed offset; the header is valid for all managed allocations
                let rc_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            header_ptr,
                            &[i64_type.const_int(12, false)],
                            "rc_ptr",
                        )
                        .or_llvm_err()?
                };
                // old_count = atomic_fetch_sub(&rc, 1, AcquireRelease)
                let old_count = builder
                    .build_atomicrmw(
                        verum_llvm::AtomicRMWBinOp::Sub,
                        rc_ptr,
                        i32_type.const_int(1, false),
                        verum_llvm::AtomicOrdering::AcquireRelease,
                    )
                    .or_llvm_err()?;
                // reached_zero = (old_count == 1)
                let reached_zero = builder
                    .build_int_compare(
                        IntPredicate::EQ,
                        old_count,
                        i32_type.const_int(1, false),
                        "reached_zero",
                    )
                    .or_llvm_err()?;
                builder
                    .build_conditional_branch(reached_zero, was_one, not_zero)
                    .or_llvm_err()?;

                builder.position_at_end(was_one);
                builder
                    .build_return(Some(&i1_type.const_int(1, false)))
                    .or_llvm_err()?;

                builder.position_at_end(not_zero);
                builder
                    .build_return(Some(&i1_type.const_int(0, false)))
                    .or_llvm_err()?;
            }
        }
        Ok(())
    }

    // ========================================================================
    // Defer cleanup
    // ========================================================================

    fn emit_defer(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let decls: &[(&str, verum_llvm::types::FunctionType<'ctx>)] = &[
            (
                "verum_defer_push",
                void_type.fn_type(&[ptr_type.into(), i64_type.into()], false),
            ),
            ("verum_defer_pop", void_type.fn_type(&[], false)),
            (
                "verum_defer_run_to",
                void_type.fn_type(&[i64_type.into()], false),
            ),
            ("verum_defer_depth", i64_type.fn_type(&[], false)),
        ];
        for (name, fn_type) in decls {
            if module.get_function(name).is_none() {
                module.add_function(name, *fn_type, None);
            }
        }
        Ok(())
    }

    // ========================================================================
    // File I/O — pure LLVM IR (replaces C verum_file_* functions)
    // ========================================================================

    fn emit_file_io(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.emit_file_open(module)?;
        self.emit_file_close(module)?;
        // verum_file_exists / verum_file_delete are defined libc-free by the
        // runtime pass (verum_internal_access / verum_internal_unlink direct
        // syscalls); the former libc-only platform copies were removed (T0436).
        self.emit_file_read_text(module)?;
        self.emit_file_write_text(module)?;
        // verum_file_read_all is defined UAF-safe by the runtime pass
        // (verum_text_from_cstr COPIES); the former platform copy
        // dealloc'd the buffer verum_text_alloc ALIASES — a
        // use-after-free + double-free one emission-order flip from
        // live, removed like the T0436 siblings above (T0437).
        self.emit_file_write_all(module)?;
        self.emit_file_append_all(module)?;
        Ok(())
    }

    /// Helper: get-or-declare a function.
    fn get_or_declare_fn(
        &self,
        module: &Module<'ctx>,
        name: &str,
        fn_type: verum_llvm::types::FunctionType<'ctx>,
    ) -> FunctionValue<'ctx> {
        super::error::get_or_declare_function(module, name, fn_type)
    }

    /// Ensure common I/O syscalls are declared with Verum ABI (all i64 types).
    ///
    /// IMPORTANT: All syscalls use i64 parameter/return types to match VBC's uniform
    /// type convention. VBC-compiled FFI declarations from core/sys/*.vr also use i64.
    /// Using i32 would cause LLVM type conflicts when both are in the same module.
    /// On arm64, the calling convention handles i64→i32 truncation transparently
    /// since both fit in the same register (x0-x7).
    fn ensure_io_syscalls_declared(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        // verum_raw_open3(path: ptr, flags: i64, mode: i64) -> i64
        //
        // Thin C wrapper for open() — fixes variadic ABI on ARM64.
        // Canonical signature per
        // `syscall_registry::VERUM_RUNTIME_SYMBOLS` is i64-everywhere
        // (matches Verum's i64-canonical ABI for POSIX-flavoured args).
        // Pre-fix this site declared flags/mode as i32 — conflicting
        // with the runtime-side i64 ABI and recorded by the signature
        // mismatch gate.  Routed through `get_or_declare_function` so
        // any future drift is logged into the registry.
        {
            let ft = i64_type.fn_type(&[ptr_type.into(), i64_type.into(), i64_type.into()], false);
            super::error::get_or_declare_function(module, "verum_raw_open3", ft);
        }
        // All POSIX syscalls declared with i64 types (Verum ABI convention)
        let decls: &[(&str, verum_llvm::types::FunctionType<'ctx>)] = &[
            ("close", i64_type.fn_type(&[i64_type.into()], false)),
            (
                "read",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            ),
            (
                "write",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            ),
        ];
        for (name, fn_type) in decls {
            if module.get_function(name).is_none() {
                module.add_function(name, *fn_type, None);
            }
        }
        Ok(())
    }

    /// verum_file_open(path: ptr, mode: i64) -> i64
    /// mode: 0=READ, 1=WRITE(create/truncate), 2=APPEND
    fn emit_file_open(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_io_syscalls_declared(module)?;
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[ptr_type.into(), i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_file_open", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let mode_read = ctx.append_basic_block(func, "mode_read");
        let mode_write = ctx.append_basic_block(func, "mode_write");
        let mode_append = ctx.append_basic_block(func, "mode_append");
        let do_open = ctx.append_basic_block(func, "do_open");

        builder.position_at_end(entry);
        let _path = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let mode = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        // O_RDONLY=0, O_WRONLY=1, O_CREAT=0x200(mac)/0x40(linux),
        // O_TRUNC=0x400(mac)/0x200(linux), O_APPEND=0x8(mac)/0x400(linux).
        //
        // **Target-aware** (#70): bake flags per the LLVM module's
        // target triple, NOT the host `#[cfg(target_os)]`.  Cross-
        // compile from x86_64-darwin to arm64-linux MUST emit
        // Linux flag values into the IR.
        let (_o_rdonly, o_wronly_creat_trunc, _o_wronly_creat_append) =
            if super::target_triple::target_is_linux(module) {
                (0i64, 0x0001 | 0x0040 | 0x0200, 0x0001 | 0x0040 | 0x0400)
            } else {
                // macOS / BSD-derived (default for unknown — closer
                // to historical behaviour for the unspecified case)
                (0i64, 0x0001 | 0x0200 | 0x0400, 0x0001 | 0x0200 | 0x0008)
            };

        // Allocate flags alloca for phi-like pattern
        let flags_alloca = builder.build_alloca(i32_type, "flags").or_llvm_err()?;

        let is_write = builder
            .build_int_compare(
                IntPredicate::EQ,
                mode,
                i64_type.const_int(1, false),
                "is_write",
            )
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_write, mode_write, mode_append)
            .or_llvm_err()?;

        builder.position_at_end(mode_write);
        builder
            .build_store(
                flags_alloca,
                i32_type.const_int(o_wronly_creat_trunc as u64, false),
            )
            .or_llvm_err()?;
        builder.build_unconditional_branch(do_open).or_llvm_err()?;

        builder.position_at_end(mode_append);
        let is_append = builder
            .build_int_compare(
                IntPredicate::EQ,
                mode,
                i64_type.const_int(2, false),
                "is_append",
            )
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_append, mode_read, mode_read)
            .or_llvm_err()?;

        // For append: store append flags; for read: store read flags
        // We need a separate block for the actual append case
        let mode_append_store = ctx.append_basic_block(func, "mode_append_store");
        // Rewrite: mode_append branches to mode_append_store if append, else mode_read
        mode_append.replace_all_uses_with(&mode_append_store);
        // Rebuild
        func.get_basic_blocks().iter().for_each(|_| {});

        // Let me simplify — use alloca + store pattern
        // Remove all blocks and start fresh
        Self::clear_runtime_body(func)?;

        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let path = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        // OS-FILEOPEN-FLAG-DRIFT-1 (task #6): the second param is the
        // ABSTRACT flag word the .vr contract defines (os.vr:
        // access = bits 0-1 [0=read,1=write,2=rw], 0x100=create,
        // 0x200=truncate, 0x400=append) — NOT a 3-way mode selector.  The
        // pre-fix body compared it against ==1/==2, so a real abstract
        // flag word (e.g. 769 = write|create|trunc) fell through to read
        // mode and every AOT create/write open failed.  Decode the
        // abstract bits into the platform's O_* values (per the module
        // target triple) and OR them together — the interp handler is
        // already abstract-flag-based, so both tiers now agree.
        let abstract_flags = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let abstract_i32 = builder
            .build_int_truncate(abstract_flags, i32_type, "abs_flags32")
            .or_llvm_err()?;

        // Access bits 0-1 map 1:1 to O_RDONLY/O_WRONLY/O_RDWR (0/1/2 on both
        // Linux and macOS), so the low two bits pass straight through.
        let access = builder
            .build_and(abstract_i32, i32_type.const_int(0x3, false), "access")
            .or_llvm_err()?;

        // Platform O_* bits per the target triple.
        let (p_creat, p_trunc, p_append) = if super::target_triple::target_is_linux(module) {
            (0x0040u64, 0x0200u64, 0x0400u64)
        } else {
            // macOS / BSD-derived.
            (0x0200u64, 0x0400u64, 0x0008u64)
        };
        let zero32 = i32_type.const_zero();

        // For each abstract bit, OR in the platform bit when set.
        let mut flags = access;
        for (abs_mask, plat_bit) in [
            (0x100u64, p_creat),
            (0x200u64, p_trunc),
            (0x400u64, p_append),
        ] {
            let masked = builder
                .build_and(abstract_i32, i32_type.const_int(abs_mask, false), "abs_bit")
                .or_llvm_err()?;
            let has = builder
                .build_int_compare(IntPredicate::NE, masked, zero32, "has_bit")
                .or_llvm_err()?;
            let contribution = builder
                .build_select(has, i32_type.const_int(plat_bit, false), zero32, "plat_bit")
                .or_llvm_err()?
                .into_int_value();
            flags = builder.build_or(flags, contribution, "flags_or").or_llvm_err()?;
        }

        // verum_raw_open3(path, platform_flags, 0644).
        let open_fn = module
            .get_function("verum_raw_open3")
            .or_missing_fn("verum_raw_open3")?;
        let perm = i32_type.const_int(0o644, false);
        let result = builder
            .build_call(open_fn, &[path.into(), flags.into(), perm.into()], "fd")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_file_close(fd: i64) -> i64
    fn emit_file_close(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_io_syscalls_declared(module)?;
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();

        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_file_close", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let fd = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let fd32 = fd; // i64 Verum ABI — no truncation needed
        let close_fn = module.get_function("verum_internal_close").or_missing_fn("verum_internal_close")?;
        let result = builder
            .build_call(close_fn, &[fd32.into()], "r")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder.build_return(Some(&result)).or_llvm_err()?; // i64 Verum ABI — no extension needed
        Ok(())
    }

    /// verum_file_read_text(fd: i64, max_len: i64) -> i64 (Text object)
    fn emit_file_read_text(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_io_syscalls_declared(module)?;
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_file_read_text", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        // Ensure helpers are declared
        let dealloc_fn = self.get_or_declare_fn(
            module,
            "verum_cbgr_deallocate",
            ctx.void_type().fn_type(&[ptr_type.into()], false),
        );
        let text_alloc_fn = self.get_or_declare_fn(
            module,
            "verum_text_alloc",
            i64_type.fn_type(&[ptr_type.into(), i64_type.into(), i64_type.into()], false),
        );
        let text_from_cstr_fn = self.get_or_declare_fn(
            module,
            "verum_text_from_cstr",
            i64_type.fn_type(&[ptr_type.into()], false),
        );
        let read_fn = module.get_function("verum_internal_read").or_missing_fn("verum_internal_read")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let read_done = ctx.append_basic_block(func, "read_done");

        builder.position_at_end(entry);
        let fd = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let max_len = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        // buf_size = max_len > 0 ? max_len : 4096
        let is_positive = builder
            .build_int_compare(IntPredicate::SGT, max_len, i64_type.const_zero(), "pos")
            .or_llvm_err()?;
        let buf_size = builder
            .build_select(is_positive, max_len, i64_type.const_int(4096, false), "bs")
            .or_llvm_err()?
            .into_int_value();

        // Reserve a terminator in addition to the requested payload capacity.
        let alloc_size = builder
            .build_int_add(buf_size, i64_type.const_int(1, false), "alloc_size")
            .or_llvm_err()?;
        let buf = super::text_storage::allocate_bytes(
            ctx, &builder, module, alloc_size, "buf",
        )?;

        // n = read(fd, buf, buf_size)
        let fd32 = fd; // i64 Verum ABI — no truncation needed
        let n = builder
            .build_call(read_fn, &[fd32.into(), buf.into(), buf_size.into()], "n")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let read_positive = builder
            .build_int_compare(IntPredicate::SGT, n, i64_type.const_zero(), "rp")
            .or_llvm_err()?;
        let read_fail_dealloc = ctx.append_basic_block(func, "read_fail_dealloc");
        builder
            .build_conditional_branch(read_positive, read_done, read_fail_dealloc)
            .or_llvm_err()?;

        // read_fail_dealloc: free buf then return empty
        builder.position_at_end(read_fail_dealloc);
        builder
            .build_call(dealloc_fn, &[buf.into()], "")
            .or_llvm_err()?;
        let empty_str2 = builder
            .build_global_string_ptr("", "empty2")
            .or_llvm_err()?;
        let empty_text2 = builder
            .build_call(
                text_from_cstr_fn,
                &[empty_str2.as_pointer_value().into()],
                "et2",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&empty_text2)).or_llvm_err()?;

        // The read length is at most the payload capacity. Its terminator
        // occupies the separately reserved final byte, even for a full read.
        builder.position_at_end(read_done);
        // SAFETY: read writes at most buf_size bytes; allocation is buf_size + 1.
        let null_ptr = unsafe { builder.build_gep(i8_type, buf, &[n], "np").or_llvm_err()? };
        builder
            .build_store(null_ptr, i8_type.const_zero())
            .or_llvm_err()?;

        // Transfer the CBGR buffer to Text. Capacity excludes the terminator.
        let text = builder
            .build_call(
                text_alloc_fn,
                &[buf.into(), n.into(), buf_size.into()],
                "text",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&text)).or_llvm_err()?;
        Ok(())
    }

    /// verum_file_write_text(fd: i64, data: i64) -> i64 (bytes written)
    fn emit_file_write_text(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_io_syscalls_declared(module)?;
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();
        let _i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_file_write_text", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let text_get_ptr_fn = self.get_or_declare_fn(
            module,
            "verum_text_get_ptr",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let strlen_fn = self.get_or_declare_fn(
            module,
            "verum_internal_strlen",
            i64_type.fn_type(&[ptr_type.into()], false),
        );
        let write_fn = module.get_function("verum_internal_write").or_missing_fn("verum_internal_write")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let do_write = ctx.append_basic_block(func, "do_write");
        let ret_zero = ctx.append_basic_block(func, "ret_zero");

        builder.position_at_end(entry);
        let fd = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let data = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        // ptr = verum_text_get_ptr(data)
        let txt_ptr = builder
            .build_call(text_get_ptr_fn, &[data.into()], "ptr")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        let ptr_null = builder.build_is_null(txt_ptr, "pn").or_llvm_err()?;
        builder
            .build_conditional_branch(ptr_null, ret_zero, do_write)
            .or_llvm_err()?;

        builder.position_at_end(ret_zero);
        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;

        builder.position_at_end(do_write);
        let len = builder
            .build_call(strlen_fn, &[txt_ptr.into()], "len")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let fd32 = fd; // i64 Verum ABI — no truncation needed
        let n = builder
            .build_call(write_fn, &[fd32.into(), txt_ptr.into(), len.into()], "n")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        // return n >= 0 ? n : -1
        let is_ok = builder
            .build_int_compare(IntPredicate::SGE, n, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        let result = builder
            .build_select(is_ok, n, i64_type.const_all_ones(), "r")
            .or_llvm_err()?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }


    /// verum_file_write_all(path: ptr, data: i64) -> i64
    fn emit_file_write_all(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_io_syscalls_declared(module)?;
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[ptr_type.into(), i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_file_write_all", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let text_get_ptr_fn = self.get_or_declare_fn(
            module,
            "verum_text_get_ptr",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let strlen_fn = self.get_or_declare_fn(
            module,
            "verum_internal_strlen",
            i64_type.fn_type(&[ptr_type.into()], false),
        );
        let write_fn = module.get_function("verum_internal_write").or_missing_fn("verum_internal_write")?;
        let close_fn = module.get_function("verum_internal_close").or_missing_fn("verum_internal_close")?;

        // O_WRONLY|O_CREAT|O_TRUNC — target-aware per #70.
        let open_flags: u64 = if super::target_triple::target_is_linux(module) {
            0x0001 | 0x0040 | 0x0200
        } else {
            // macOS / BSD-derived defaults
            0x0001 | 0x0200 | 0x0400
        };

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let fd_ok = ctx.append_basic_block(func, "fd_ok");
        let ret_fail = ctx.append_basic_block(func, "ret_fail");

        builder.position_at_end(entry);
        let path = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let data = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        let open_fn = module
            .get_function("verum_raw_open3")
            .or_missing_fn("verum_raw_open3")?;
        let fd_result = builder
            .build_call(
                open_fn,
                &[
                    path.into(),
                    i32_type.const_int(open_flags, false).into(),
                    i32_type.const_int(0o644, false).into(),
                ],
                "fd",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let fd_good = builder
            .build_int_compare(IntPredicate::SGE, fd_result, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(fd_good, fd_ok, ret_fail)
            .or_llvm_err()?;

        builder.position_at_end(ret_fail);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;

        builder.position_at_end(fd_ok);
        let ptr = builder
            .build_call(text_get_ptr_fn, &[data.into()], "ptr")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        let len = builder
            .build_call(strlen_fn, &[ptr.into()], "len")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let fd32 = builder
            .build_int_truncate(fd_result, i32_type, "fd32")
            .or_llvm_err()?;
        let n = builder
            .build_call(write_fn, &[fd32.into(), ptr.into(), len.into()], "n")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder
            .build_call(close_fn, &[fd32.into()], "")
            .or_llvm_err()?;
        let is_ok = builder
            .build_int_compare(IntPredicate::SGE, n, i64_type.const_zero(), "wok")
            .or_llvm_err()?;
        let result = builder
            .build_select(is_ok, n, i64_type.const_all_ones(), "r")
            .or_llvm_err()?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_file_append_all(path: ptr, data: i64) -> i64
    fn emit_file_append_all(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_io_syscalls_declared(module)?;
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[ptr_type.into(), i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_file_append_all", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let text_get_ptr_fn = self.get_or_declare_fn(
            module,
            "verum_text_get_ptr",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let strlen_fn = self.get_or_declare_fn(
            module,
            "verum_internal_strlen",
            i64_type.fn_type(&[ptr_type.into()], false),
        );
        let write_fn = module.get_function("verum_internal_write").or_missing_fn("verum_internal_write")?;
        let close_fn = module.get_function("verum_internal_close").or_missing_fn("verum_internal_close")?;

        // O_WRONLY|O_CREAT|O_APPEND — target-aware per #70.
        let open_flags: u64 = if super::target_triple::target_is_linux(module) {
            0x0001 | 0x0040 | 0x0400
        } else {
            // macOS / BSD-derived defaults
            0x0001 | 0x0200 | 0x0008
        };

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let fd_ok = ctx.append_basic_block(func, "fd_ok");
        let ret_fail = ctx.append_basic_block(func, "ret_fail");

        builder.position_at_end(entry);
        let path = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let data = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        let open_fn = module
            .get_function("verum_raw_open3")
            .or_missing_fn("verum_raw_open3")?;
        let fd_result = builder
            .build_call(
                open_fn,
                &[
                    path.into(),
                    i32_type.const_int(open_flags, false).into(),
                    i32_type.const_int(0o644, false).into(),
                ],
                "fd",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let fd_good = builder
            .build_int_compare(IntPredicate::SGE, fd_result, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(fd_good, fd_ok, ret_fail)
            .or_llvm_err()?;

        builder.position_at_end(ret_fail);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;

        builder.position_at_end(fd_ok);
        let ptr = builder
            .build_call(text_get_ptr_fn, &[data.into()], "ptr")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        let len = builder
            .build_call(strlen_fn, &[ptr.into()], "len")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let fd32 = builder
            .build_int_truncate(fd_result, i32_type, "fd32")
            .or_llvm_err()?;
        let n = builder
            .build_call(write_fn, &[fd32.into(), ptr.into(), len.into()], "n")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder
            .build_call(close_fn, &[fd32.into()], "")
            .or_llvm_err()?;
        let is_ok = builder
            .build_int_compare(IntPredicate::SGE, n, i64_type.const_zero(), "wok")
            .or_llvm_err()?;
        let result = builder
            .build_select(is_ok, n, i64_type.const_all_ones(), "r")
            .or_llvm_err()?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // TCP/UDP Networking — pure LLVM IR (replaces C tcp/udp functions)
    // ========================================================================

    fn emit_networking(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_networking_syscalls(module)?;
        self.emit_tcp_connect(module)?;
        self.emit_tcp_listen(module)?;
        self.emit_tcp_accept(module)?;
        self.emit_tcp_send_text(module)?;
        self.emit_tcp_recv_text(module)?;
        self.emit_tcp_close(module)?;
        self.emit_udp_bind(module)?;
        self.emit_udp_send_text(module)?;
        self.emit_udp_recv_text(module)?;
        self.emit_udp_close(module)?;
        // Timeout-bound intrinsics — close interpreter↔AOT
        // parity for `core/intrinsics/runtime/os.vr` net helpers.
        self.emit_tcp_recv_timeout(module)?;
        self.emit_tcp_send_timeout(module)?;
        self.emit_tcp_accept_timeout(module)?;
        self.emit_tcp_connect_timeout(module)?;
        self.emit_udp_recv_timeout(module)?;
        Ok(())
    }

    /// Declare libc-free wrappers for the BSD socket family.
    ///
    /// **Libc-free**: each declared function is an internal-linkage
    /// wrapper named `socket`, `bind`, `listen`, etc. (Verum keeps
    /// these public-looking names so VBC-compiled FFI declarations
    /// in `core/sys/**.vr` resolve against them). The wrapper body
    /// dispatches per-target:
    ///
    ///  * **Linux**: direct syscall via `emit_linux_syscall` with
    ///  the arch-correct number (x86_64 / aarch64 differ).
    ///  * **macOS / other Unix**: libSystem call (acceptable per
    ///  the no-libc rule — Apple requires libSystem as the system
    ///  boundary; libSystem provides socket(), bind(), etc.).
    ///  We tag the indirection with a `verum.libsys` attribute
    ///  so the linker driver can route through `-lSystem`.
    ///
    /// All names use the i64 ABI shape to match VBC-compiled FFI
    /// declarations from `core/sys/*.vr` — narrowing/widening to
    /// kernel-shape happens inside the wrapper body.
    ///
    /// Pre-fix this method declared `extern "C"` libc symbols
    /// directly, forcing every Verum AOT binary to drag in
    /// `libc.so.6` for the socket family on Linux. Post-fix the
    /// produced binary references zero libc symbols on the
    /// networking path; `ldd <bin>` shows only the dynamic linker.
    ///
    /// See `docs/architecture/no-libc-architecture.md`.
    fn ensure_networking_syscalls(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        // Per-syscall configuration: name + signature + Linux syscall
        // numbers (x86_64, aarch64). None when the syscall doesn't
        // exist on that arch — the caller emits a libSystem fallback.
        struct SocketSyscall {
            name: &'static str,
            sys_x86_64: u64,
            sys_aarch64: u64,
        }
        let syscalls: &[SocketSyscall] = &[
            SocketSyscall {
                name: "socket",
                sys_x86_64: 41,
                sys_aarch64: 198,
            },
            SocketSyscall {
                name: "connect",
                sys_x86_64: 42,
                sys_aarch64: 203,
            },
            SocketSyscall {
                name: "bind",
                sys_x86_64: 49,
                sys_aarch64: 200,
            },
            SocketSyscall {
                name: "listen",
                sys_x86_64: 50,
                sys_aarch64: 201,
            },
            SocketSyscall {
                name: "accept",
                sys_x86_64: 43,
                sys_aarch64: 202,
            },
            SocketSyscall {
                name: "send",
                sys_x86_64: 44,
                sys_aarch64: 206,
            }, // SYS_sendto with NULL addr
            SocketSyscall {
                name: "recv",
                sys_x86_64: 45,
                sys_aarch64: 207,
            }, // SYS_recvfrom with NULL addr
            SocketSyscall {
                name: "sendto",
                sys_x86_64: 44,
                sys_aarch64: 206,
            },
            SocketSyscall {
                name: "recvfrom",
                sys_x86_64: 45,
                sys_aarch64: 207,
            },
            SocketSyscall {
                name: "setsockopt",
                sys_x86_64: 54,
                sys_aarch64: 208,
            },
            // waitpid maps to SYS_wait4(pid, status, options, NULL).
            SocketSyscall {
                name: "waitpid",
                sys_x86_64: 61,
                sys_aarch64: 260,
            },
        ];

        for sc in syscalls {
            self.emit_libc_free_socket_wrapper(module, sc.name, sc.sys_x86_64, sc.sys_aarch64)?;
        }

        Ok(())
    }

    /// Emit a libc-free wrapper for one BSD-socket family symbol.
    ///
    /// Dispatches on `target_is_linux(module)` to pick between the
    /// direct-syscall path (Linux) and a libSystem indirection
    /// (macOS / other-Unix). The wrapper retains the historical
    /// libc symbol name so VBC-compiled FFI callers don't need
    /// updating; the function body dispatches under the hood.
    ///
    /// All wrappers use the i64-everywhere Verum ABI shape — the
    /// kernel ABI (i32 for fd, sockaddr ptrs, etc.) is constructed
    /// inside the body via truncation / `ptr_to_int` as needed by
    /// `emit_linux_syscall` (which takes all-i64 args).
    fn emit_libc_free_socket_wrapper(
        &self,
        module: &Module<'ctx>,
        name: &'static str,
        sys_x86_64: u64,
        sys_aarch64: u64,
    ) -> super::error::Result<()> {
        // Reuse a completed body only after its ABI passes the same registry
        // check as a new declaration. A body is not signature authority.
        let ctx = self.context;
        let wrapper = super::syscall_registry::get_or_declare(module, ctx, name)?;
        if wrapper.count_basic_blocks() > 0 {
            return Ok(());
        }
        let i64_type = ctx.i64_type();
        let fn_type = wrapper.get_type();

        // `wrapper` and `fn_type` were both established above via
        // `syscall_registry::get_or_declare` — the registry IS the
        // signature reconciliation point. An incompatible existing
        // declaration returns an error before its handle reaches this caller.
        let wrapper_fn_ty = fn_type;
        let wrapper_ret_ty = wrapper_fn_ty.get_return_type();

        // LIBSYS-ALIAS-STUB-1 (socket leg): on NON-Linux targets the
        // wrapper adds nothing — its body used to call a bodyless
        // `__verum_libsys_<sym>` alias whose promised retarget pass
        // never existed, so the safety net zero-stubbed it and every
        // darwin-AOT socket call silently returned 0 (UDP probe:
        // bind=0/sent=0/recv=empty while interp round-tripped). The
        // correct darwin shape is NO body at all: the declaration
        // stays bodyless, `is_libc_extern` protects it from the
        // safety net, and the linker binds libSystem's thin syscall
        // stubs directly. Those stubs return full-width x0 (kernel
        // value or cerror's -1), so the canonical i64-return ABI is
        // honest without a narrowing wrapper.
        if !target_is_linux(module) {
            let _ = wrapper_ret_ty;
            return Ok(());
        }

        let entry = ctx.append_basic_block(wrapper, "entry");
        let builder = ctx.create_builder();
        builder.position_at_end(entry);

        if target_is_linux(module) {
            // Direct syscall path.  Linux syscall ABI takes i64 args;
            // the syscall instruction returns i64 in the result reg.
            // We zext smaller integer params (i8/i16/i32) to i64 and
            // ptrtoint pointer params before issuing the syscall, then
            // truncate the i64 result back to whatever the wrapper's
            // return type is (commonly i32 for POSIX FFI shape).
            let n_params = wrapper.count_params();
            let mut args_i64: Vec<verum_llvm::values::IntValue<'ctx>> =
                Vec::with_capacity(n_params as usize);
            for i in 0..n_params {
                let p = wrapper.get_nth_param(i).ok_or_else(|| {
                    super::error::LlvmLoweringError::internal(format!(
                        "{}: missing param {}",
                        name, i
                    ))
                })?;
                let v: verum_llvm::values::IntValue<'ctx> = match p {
                    verum_llvm::values::BasicValueEnum::IntValue(iv) => {
                        // Zero-extend smaller integer types to i64
                        // before passing to the syscall ABI.  POSIX
                        // FFI declares fd/domain/etc. as Int32; the
                        // syscall expects i64.
                        if iv.get_type().get_bit_width() < 64 {
                            builder
                                .build_int_z_extend(iv, i64_type, &format!("p{}_zext", i))
                                .or_llvm_err()?
                        } else {
                            iv
                        }
                    }
                    verum_llvm::values::BasicValueEnum::PointerValue(pv) => builder
                        .build_ptr_to_int(pv, i64_type, &format!("p{}_addr", i))
                        .or_llvm_err()?,
                    _ => {
                        return Err(super::error::LlvmLoweringError::internal(format!(
                            "{}: unsupported param type at {}",
                            name, i
                        )));
                    }
                };
                args_i64.push(v);
            }

            let sys_num = if target_is_aarch64(module) {
                sys_aarch64
            } else {
                sys_x86_64
            };
            let ret_i64 = self.emit_linux_syscall(&builder, module, sys_num, &args_i64)?;

            // Truncate / reshape syscall result to the wrapper's
            // declared return type.  POSIX FFI commonly declares i32
            // returns for socket/bind/listen/accept/etc.
            let ret_typed = self.coerce_int_to_return(
                &builder,
                ret_i64,
                wrapper_ret_ty,
                &format!("{}_ret", name),
            )?;
            builder
                .build_return(Some(&ret_typed))
                .or_llvm_err()?;
        }
        // (non-Linux targets returned early above: the declaration is
        // left bodyless for the linker — LIBSYS-ALIAS-STUB-1.)

        Ok(())
    }

    /// Helper: build sockaddr_in struct on stack.
    /// Layout: { i16 sin_family, u16 sin_port, u32 sin_addr, [8 x i8] padding } = 16 bytes
    /// `module` parameter required for target-aware Darwin-vs-Linux
    /// sockaddr_in layout dispatch (#70).
    fn build_sockaddr_in(
        &self,
        module: &Module<'ctx>,
        builder: &verum_llvm::builder::Builder<'ctx>,
        family: verum_llvm::values::IntValue<'ctx>,
        port_be: verum_llvm::values::IntValue<'ctx>,
        addr_be: verum_llvm::values::IntValue<'ctx>,
    ) -> super::error::Result<verum_llvm::values::PointerValue<'ctx>> {
        let ctx = self.context;
        let i8_type = ctx.i8_type();
        let i16_type = ctx.i16_type();
        let _i32_type = ctx.i32_type();
        // sockaddr_in = { i8 sin_len (macOS), i8 sin_family, u16 sin_port, u32 sin_addr, [8 x i8] pad }
        // On macOS: first byte is sin_len, second is sin_family
        // On Linux: first two bytes are sin_family (u16)
        // We'll use a 16-byte buffer and write fields manually
        let buf_type = i8_type.array_type(16);
        let buf = builder.build_alloca(buf_type, "saddr").or_llvm_err()?;
        // Zero-init
        builder
            .build_store(buf, buf_type.const_zero())
            .or_llvm_err()?;

        // Target-aware sockaddr_in layout (#70): macOS/BSD lay out
        // `sin_len: u8` at byte 0 and `sin_family: u8` at byte 1 (BSD
        // heritage); Linux/Windows use `sin_family: u16` at bytes 0-1.
        if super::target_triple::target_is_darwin(module) {
            // macOS: byte 0 = sizeof(sockaddr_in) = 16, byte 1 = AF_INET
            // SAFETY: GEP into the stack-allocated 16-byte sockaddr_in buffer at byte 0 (sin_len field)
            let len_ptr = unsafe {
                builder
                    .build_gep(i8_type, buf, &[i8_type.const_zero()], "len_p")
                    .or_llvm_err()?
            };
            builder
                .build_store(len_ptr, i8_type.const_int(16, false))
                .or_llvm_err()?;
            // SAFETY: GEP into the stack-allocated 16-byte sockaddr_in buffer at byte 1 (sin_family field)
            let fam_ptr = unsafe {
                builder
                    .build_gep(i8_type, buf, &[i8_type.const_int(1, false)], "fam_p")
                    .or_llvm_err()?
            };
            let fam8 = builder
                .build_int_truncate(family, i8_type, "fam8")
                .or_llvm_err()?;
            builder.build_store(fam_ptr, fam8).or_llvm_err()?;
        } else {
            // Linux: bytes 0-1 = sin_family (u16 LE)
            // SAFETY: GEP into the stack-allocated 16-byte sockaddr_in buffer at byte 0 (sin_family as u16)
            let fam_ptr = unsafe {
                builder
                    .build_gep(i8_type, buf, &[i8_type.const_zero()], "fam_p")
                    .or_llvm_err()?
            };
            let fam_ptr16 = fam_ptr; // ptr to i16
            let fam16 = builder
                .build_int_truncate(family, i16_type, "fam16")
                .or_llvm_err()?;
            builder.build_store(fam_ptr16, fam16).or_llvm_err()?;
        }

        // Bytes 2-3: sin_port (network byte order u16)
        // SAFETY: GEP into the stack-allocated 16-byte sockaddr_in buffer at byte 2 (sin_port field)
        let port_ptr = unsafe {
            builder
                .build_gep(i8_type, buf, &[i8_type.const_int(2, false)], "port_p")
                .or_llvm_err()?
        };
        let port16 = builder
            .build_int_truncate(port_be, i16_type, "port16")
            .or_llvm_err()?;
        builder.build_store(port_ptr, port16).or_llvm_err()?;

        // Bytes 4-7: sin_addr (network byte order u32)
        // SAFETY: GEP into the stack-allocated 16-byte sockaddr_in buffer at byte 4 (sin_addr field)
        let addr_ptr = unsafe {
            builder
                .build_gep(i8_type, buf, &[i8_type.const_int(4, false)], "addr_p")
                .or_llvm_err()?
        };
        builder.build_store(addr_ptr, addr_be).or_llvm_err()?;

        Ok(buf)
    }

    /// Helper: htons(port: i64) -> i32 (port in network byte order as i16 value in i32)
    fn build_htons(
        &self,
        builder: &verum_llvm::builder::Builder<'ctx>,
        port: verum_llvm::values::IntValue<'ctx>,
    ) -> super::error::Result<verum_llvm::values::IntValue<'ctx>> {
        let i32_type = self.context.i32_type();
        // htons: swap bytes of u16
        // ((port & 0xFF) << 8) | ((port >> 8) & 0xFF)
        let p32 = builder
            .build_int_truncate(port, i32_type, "p32")
            .or_llvm_err()?;
        let lo = builder
            .build_and(p32, i32_type.const_int(0xFF, false), "lo")
            .or_llvm_err()?;
        let lo_shifted = builder
            .build_left_shift(lo, i32_type.const_int(8, false), "lo_s")
            .or_llvm_err()?;
        let hi = builder
            .build_right_shift(p32, i32_type.const_int(8, false), false, "hi")
            .or_llvm_err()?;
        let hi_masked = builder
            .build_and(hi, i32_type.const_int(0xFF, false), "hi_m")
            .or_llvm_err()?;
        Ok(builder
            .build_or(lo_shifted, hi_masked, "htons")
            .or_llvm_err()?)
    }

    /// verum_tcp_connect(host: ptr, port: i64) -> i64
    fn emit_tcp_connect(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[ptr_type.into(), i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_tcp_connect"); }
        let func = self.get_or_declare_fn(module, "verum_tcp_connect", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let sock_ok = ctx.append_basic_block(func, "sock_ok");
        let do_connect = ctx.append_basic_block(func, "do_connect");
        let ret_fail = ctx.append_basic_block(func, "ret_fail");

        builder.position_at_end(entry);
        let _host = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let port = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        // AF_INET=2, SOCK_STREAM=1.  `call_native_i64` adapts to the
        // POSIX-i32 signature declared in `core/sys/darwin/libsystem.vr`
        // (or libc on Linux): args truncated to i32, return sext'd to
        // i64 so the SGE-vs-zero check downstream remains correct.
        let socket_fn = module.get_function("socket").or_missing_fn("socket")?;
        let fd = self.call_native_i64(
            &builder,
            socket_fn,
            &[
                i64_type.const_int(2, false).into(),
                i64_type.const_int(1, false).into(),
                i64_type.const_zero().into(),
            ],
            "fd",
        )?;
        let fd_ok = builder
            .build_int_compare(IntPredicate::SGE, fd, i64_type.const_zero(), "fd_ok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(fd_ok, sock_ok, ret_fail)
            .or_llvm_err()?;

        builder.position_at_end(ret_fail);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;

        builder.position_at_end(sock_ok);
        // INADDR_LOOPBACK (127.0.0.1) = 0x7f000001 in network byte order.
        let port_be = self.build_htons(&builder, port)?;
        let localhost_addr = i32_type.const_int(0x0100007f, false);
        let saddr = self.build_sockaddr_in(
            module,
            &builder,
            i32_type.const_int(2, false),
            port_be,
            localhost_addr,
        )?;

        let connect_fn = module.get_function("connect").or_missing_fn("connect")?;
        let cr = self.call_native_i64(
            &builder,
            connect_fn,
            &[
                fd.into(), // i64 — helper truncates to i32 for POSIX
                saddr.into(),
                i64_type.const_int(16, false).into(), // sizeof(sockaddr_in)
            ],
            "cr",
        )?;
        let conn_ok = builder
            .build_int_compare(IntPredicate::SGE, cr, i64_type.const_zero(), "cok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(conn_ok, do_connect, ret_fail)
            .or_llvm_err()?;

        builder.position_at_end(do_connect);
        builder.build_return(Some(&fd)).or_llvm_err()?; // fd is i64 (sext'd by call_native_i64)

        // Rewrite ret_fail to close fd before returning -1.
        while ret_fail.get_instructions().count() > 0 {
            ret_fail
                .get_last_instruction()
                .or_internal("no last instruction")?
                .erase_from_basic_block();
        }
        builder.position_at_end(ret_fail);
        let close_fn = module
            .get_function("verum_internal_close")
            .or_missing_fn("verum_internal_close")?;
        let _ = self.call_native_i64(&builder, close_fn, &[fd.into()], "close_ret")?;
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;
        Ok(())
    }

    /// verum_tcp_listen(port: i64, backlog: i64) -> i64
    fn emit_tcp_listen(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();

        let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_tcp_listen"); }
        let func = self.get_or_declare_fn(module, "verum_tcp_listen", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let sock_ok = ctx.append_basic_block(func, "sock_ok");
        let bind_ok = ctx.append_basic_block(func, "bind_ok");
        let ret_fail = ctx.append_basic_block(func, "ret_fail");

        builder.position_at_end(entry);
        let port = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let backlog = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        // socket(AF_INET, SOCK_STREAM, 0).  call_native_i64 adapts to
        // POSIX i32 ABI declared by `core/sys/{darwin,linux}/...`.
        let socket_fn = module.get_function("socket").or_missing_fn("socket")?;
        let fd = self.call_native_i64(
            &builder,
            socket_fn,
            &[
                i64_type.const_int(2, false).into(),
                i64_type.const_int(1, false).into(),
                i64_type.const_zero().into(),
            ],
            "fd",
        )?;
        let fd_good = builder
            .build_int_compare(IntPredicate::SGE, fd, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(fd_good, sock_ok, ret_fail)
            .or_llvm_err()?;

        builder.position_at_end(ret_fail);
        let close_fn = module
            .get_function("verum_internal_close")
            .or_missing_fn("verum_internal_close")?;
        let _ = self.call_native_i64(&builder, close_fn, &[fd.into()], "close_ret")?;
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;

        builder.position_at_end(sock_ok);
        // setsockopt SO_REUSEADDR — `opt` is a *pointer* to i32(1).
        let opt_alloca = builder.build_alloca(i32_type, "opt").or_llvm_err()?;
        builder
            .build_store(opt_alloca, i32_type.const_int(1, false))
            .or_llvm_err()?;
        let setsockopt_fn = module
            .get_function("setsockopt")
            .or_missing_fn("setsockopt")?;
        // SOL_SOCKET=0xFFFF(macOS)/1(Linux), SO_REUSEADDR=0x0004(macOS)/2(Linux).
        // Target-aware per #70.
        let (sol_socket, so_reuseaddr): (u64, u64) =
            if super::target_triple::target_is_linux(module) {
                (1, 2)
            } else {
                (0xFFFF, 0x0004)
            };
        let _ = self.call_native_i64(
            &builder,
            setsockopt_fn,
            &[
                fd.into(),
                i64_type.const_int(sol_socket, false).into(),
                i64_type.const_int(so_reuseaddr, false).into(),
                opt_alloca.into(),
                i64_type.const_int(4, false).into(),
            ],
            "sso",
        )?;

        // Build sockaddr_in with INADDR_ANY.
        let port_be = self.build_htons(&builder, port)?;
        let saddr = self.build_sockaddr_in(
            module,
            &builder,
            i32_type.const_int(2, false),
            port_be,
            i32_type.const_zero(),
        )?;

        let bind_fn = module.get_function("bind").or_missing_fn("bind")?;
        let br = self.call_native_i64(
            &builder,
            bind_fn,
            &[fd.into(), saddr.into(), i64_type.const_int(16, false).into()],
            "br",
        )?;
        let bind_good = builder
            .build_int_compare(IntPredicate::SGE, br, i64_type.const_zero(), "bok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(bind_good, bind_ok, ret_fail)
            .or_llvm_err()?;

        builder.position_at_end(bind_ok);
        let listen_fn = module.get_function("listen").or_missing_fn("listen")?;
        let lr = self.call_native_i64(
            &builder,
            listen_fn,
            &[fd.into(), backlog.into()],
            "lr",
        )?;
        let listen_good = builder
            .build_int_compare(IntPredicate::SGE, lr, i64_type.const_zero(), "lok")
            .or_llvm_err()?;
        let ret_ok = ctx.append_basic_block(func, "ret_ok");
        builder
            .build_conditional_branch(listen_good, ret_ok, ret_fail)
            .or_llvm_err()?;

        builder.position_at_end(ret_ok);
        builder.build_return(Some(&fd)).or_llvm_err()?; // fd is i64 (sext'd by helper)
        Ok(())
    }

    /// verum_tcp_accept(listen_fd: i64) -> i64
    fn emit_tcp_accept(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let _ptr_type = ctx.ptr_type(AddressSpace::default());
        let i8_type = ctx.i8_type();

        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_tcp_accept"); }
        let func = self.get_or_declare_fn(module, "verum_tcp_accept", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let listen_fd = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let fd32 = builder
            .build_int_truncate(listen_fd, i32_type, "fd32")
            .or_llvm_err()?;

        // Client addr buffer (sockaddr_in = 16 bytes)
        let client_addr = builder
            .build_alloca(i8_type.array_type(16), "caddr")
            .or_llvm_err()?;
        let client_len = builder.build_alloca(i32_type, "clen").or_llvm_err()?;
        builder
            .build_store(client_len, i32_type.const_int(16, false))
            .or_llvm_err()?;

        let accept_fn = module.get_function("accept").or_missing_fn("accept")?;
        let client_fd = self.call_native_i64(
            &builder,
            accept_fn,
            &[
                fd32.into(),
                client_addr.into(),
                client_len.into(),
            ],
            "cfd",
        )?;
        builder.build_return(Some(&client_fd)).or_llvm_err()?;
        Ok(())
    }

    /// verum_tcp_send_text(fd: i64, data: i64) -> i64
    fn emit_tcp_send_text(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_tcp_send_text"); }
        let func = self.get_or_declare_fn(module, "verum_tcp_send_text", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let text_get_ptr_fn = self.get_or_declare_fn(
            module,
            "verum_text_get_ptr",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let strlen_fn = self.get_or_declare_fn(
            module,
            "verum_internal_strlen",
            i64_type.fn_type(&[ptr_type.into()], false),
        );
        let send_fn = module.get_function("send").or_missing_fn("send")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let do_send = ctx.append_basic_block(func, "do_send");
        let ret_zero = ctx.append_basic_block(func, "ret_zero");

        builder.position_at_end(entry);
        let fd = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let data = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        let ptr = builder
            .build_call(text_get_ptr_fn, &[data.into()], "ptr")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        let ptr_null = builder.build_is_null(ptr, "pn").or_llvm_err()?;
        builder
            .build_conditional_branch(ptr_null, ret_zero, do_send)
            .or_llvm_err()?;

        builder.position_at_end(ret_zero);
        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;

        builder.position_at_end(do_send);
        let len = builder
            .build_call(strlen_fn, &[ptr.into()], "len")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let n = self.call_native_i64(
            &builder,
            send_fn,
            &[
                fd.into(),
                ptr.into(),
                len.into(),
                i64_type.const_zero().into(),
            ],
            "n",
        )?;
        let is_ok = builder
            .build_int_compare(IntPredicate::SGE, n, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        let result = builder
            .build_select(is_ok, n, i64_type.const_all_ones(), "r")
            .or_llvm_err()?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_tcp_recv_text(fd: i64, max_len: i64) -> i64 (Text object)
    fn emit_tcp_recv_text(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_tcp_recv_text"); }
        let func = self.get_or_declare_fn(module, "verum_tcp_recv_text", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let dealloc_fn = self.get_or_declare_fn(
            module,
            "verum_cbgr_deallocate",
            ctx.void_type().fn_type(&[ptr_type.into()], false),
        );
        let text_alloc_fn = self.get_or_declare_fn(
            module,
            "verum_text_alloc",
            i64_type.fn_type(&[ptr_type.into(), i64_type.into(), i64_type.into()], false),
        );
        let text_from_cstr_fn = self.get_or_declare_fn(
            module,
            "verum_text_from_cstr",
            i64_type.fn_type(&[ptr_type.into()], false),
        );
        let recv_fn = module.get_function("recv").or_missing_fn("recv")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let recv_ok = ctx.append_basic_block(func, "recv_ok");
        let ret_empty = ctx.append_basic_block(func, "ret_empty");

        builder.position_at_end(entry);
        let fd = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let max_len = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        let is_pos = builder
            .build_int_compare(IntPredicate::SGT, max_len, i64_type.const_zero(), "pos")
            .or_llvm_err()?;
        let buf_size = builder
            .build_select(is_pos, max_len, i64_type.const_int(4096, false), "bs")
            .or_llvm_err()?
            .into_int_value();
        let alloc_size = builder
            .build_int_add(buf_size, i64_type.const_int(1, false), "as")
            .or_llvm_err()?;

        let buf = super::text_storage::allocate_bytes(
            ctx, &builder, module, alloc_size, "buf",
        )?;

        let n = self.call_native_i64(
            &builder,
            recv_fn,
            &[
                fd.into(),
                buf.into(),
                buf_size.into(),
                i64_type.const_zero().into(),
            ],
            "n",
        )?;
        let n_pos = builder
            .build_int_compare(IntPredicate::SGT, n, i64_type.const_zero(), "np")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(n_pos, recv_ok, ret_empty)
            .or_llvm_err()?;

        builder.position_at_end(ret_empty);
        builder
            .build_call(dealloc_fn, &[buf.into()], "")
            .or_llvm_err()?;
        let empty_str = builder.build_global_string_ptr("", "e").or_llvm_err()?;
        let empty_text = builder
            .build_call(
                text_from_cstr_fn,
                &[empty_str.as_pointer_value().into()],
                "et",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&empty_text)).or_llvm_err()?;

        builder.position_at_end(recv_ok);
        // Null-terminate
        // SAFETY: GEP into the recv buffer at offset n to write a null terminator; n < alloc_size (recv returns at most alloc_size-1 bytes)
        let term_ptr = unsafe { builder.build_gep(i8_type, buf, &[n], "tp").or_llvm_err()? };
        builder
            .build_store(term_ptr, i8_type.const_zero())
            .or_llvm_err()?;
        // Transfer the CBGR buffer to Text. Capacity excludes the terminator.
        let text = builder
            .build_call(
                text_alloc_fn,
                &[buf.into(), n.into(), buf_size.into()],
                "text",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&text)).or_llvm_err()?;
        Ok(())
    }

    /// Set SO_RCVTIMEO or SO_SNDTIMEO on `fd` from a millisecond
    /// count.  Lays out a `struct timeval { tv_sec; tv_usec; }` on
    /// the stack and calls the existing libc-free `setsockopt`
    /// wrapper.
    ///
    /// `sol_level` / `opt_name` are passed in by the caller because
    /// the constants differ per target (Linux vs Darwin) — see
    /// `target_socket_timeout_consts` below.
    fn emit_setsockopt_timeval_ms(
        &self,
        module: &Module<'ctx>,
        builder: &Builder<'ctx>,
        fd: IntValue<'ctx>,
        sol_level: u64,
        opt_name: u64,
        timeout_ms: IntValue<'ctx>,
    ) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();

        // struct timeval { tv_sec: i64, tv_usec: i64 } — Linux/macOS
        // both store both fields as 64-bit on 64-bit platforms.
        // Total size: 16 bytes.
        let timeval_ty = i64_type.array_type(2);
        let tv = builder.build_alloca(timeval_ty, "tv").or_llvm_err()?;

        // tv_sec  = timeout_ms / 1000
        let thousand = i64_type.const_int(1000, false);
        let tv_sec = builder
            .build_int_signed_div(timeout_ms, thousand, "tv_sec")
            .or_llvm_err()?;
        // tv_usec = (timeout_ms % 1000) * 1000
        let rem = builder
            .build_int_signed_rem(timeout_ms, thousand, "tv_rem")
            .or_llvm_err()?;
        let tv_usec = builder
            .build_int_mul(rem, thousand, "tv_usec")
            .or_llvm_err()?;

        // SAFETY: GEP into the just-allocated stack timeval; both
        // offsets are within the 16-byte allocation.
        let sec_ptr = unsafe {
            builder
                .build_in_bounds_gep(
                    timeval_ty,
                    tv,
                    &[i64_type.const_zero(), i64_type.const_zero()],
                    "sec_ptr",
                )
                .or_llvm_err()?
        };
        builder.build_store(sec_ptr, tv_sec).or_llvm_err()?;
        let usec_ptr = unsafe {
            builder
                .build_in_bounds_gep(
                    timeval_ty,
                    tv,
                    &[i64_type.const_zero(), i64_type.const_int(1, false)],
                    "usec_ptr",
                )
                .or_llvm_err()?
        };
        builder.build_store(usec_ptr, tv_usec).or_llvm_err()?;

        let setsockopt_fn = module
            .get_function("setsockopt")
            .or_missing_fn("setsockopt")?;
        let _ = self.call_native_i64(
            &builder,
            setsockopt_fn,
            &[
                fd.into(),
                i64_type.const_int(sol_level, false).into(),
                i64_type.const_int(opt_name, false).into(),
                tv.into(),
                i64_type.const_int(16, false).into(),
            ],
            "sso_to",
        )?;
        Ok(())
    }

    /// SOL_SOCKET / SO_RCVTIMEO / SO_SNDTIMEO per target.
    /// Linux: SOL_SOCKET=1, SO_RCVTIMEO=20, SO_SNDTIMEO=21
    /// Darwin: SOL_SOCKET=0xFFFF, SO_RCVTIMEO=0x1006, SO_SNDTIMEO=0x1005
    fn target_socket_timeout_consts(&self, module: &Module<'ctx>) -> (u64, u64, u64) {
        if target_is_linux(module) {
            (1, 20, 21)
        } else {
            (0xFFFF, 0x1006, 0x1005)
        }
    }

    /// verum_tcp_recv_timeout(fd: i64, max_len: i64, timeout_ms: i64) -> i64 (Text)
    ///
    /// Sets SO_RCVTIMEO on `fd` for `timeout_ms` milliseconds, then
    /// delegates to `verum_tcp_recv_text`.  On timeout, the
    /// underlying `recv()` returns -1 with errno=EAGAIN and
    /// `verum_tcp_recv_text` produces an empty Text — semantically
    /// equivalent to the interpreter's
    /// `net_runtime::tcp_recv_timeout_coop` which also returns
    /// `(status, body)` with empty body on timeout (the caller
    /// disambiguates timeout vs. EOF via a follow-up
    /// `io_wait_readable` poll, per `core/intrinsics/runtime/os.vr`
    /// I/O return-code contract).
    fn emit_tcp_recv_timeout(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let fn_type =
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_tcp_recv_timeout"); }
        let func = self.get_or_declare_fn(module, "verum_tcp_recv_timeout", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let fd = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let max_len = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let timeout_ms = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();

        let (sol, rcv, _snd) = self.target_socket_timeout_consts(module);
        self.emit_setsockopt_timeval_ms(module, &builder, fd, sol, rcv, timeout_ms)?;

        let recv_text_fn = self
            .get_or_declare_fn(
                module,
                "verum_tcp_recv_text",
                i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
            );
        let result = builder
            .build_call(recv_text_fn, &[fd.into(), max_len.into()], "rt")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_tcp_send_timeout(fd: i64, data: i64, timeout_ms: i64) -> i64
    ///
    /// SO_SNDTIMEO + delegate to `verum_tcp_send_text`.  Returns
    /// the number of bytes written (or -1 on timeout/error).
    fn emit_tcp_send_timeout(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let fn_type =
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_tcp_send_timeout"); }
        let func = self.get_or_declare_fn(module, "verum_tcp_send_timeout", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let fd = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let data = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let timeout_ms = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();

        let (sol, _rcv, snd) = self.target_socket_timeout_consts(module);
        self.emit_setsockopt_timeval_ms(module, &builder, fd, sol, snd, timeout_ms)?;

        let send_text_fn = self
            .get_or_declare_fn(
                module,
                "verum_tcp_send_text",
                i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
            );
        let result = builder
            .build_call(send_text_fn, &[fd.into(), data.into()], "st")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_tcp_accept_timeout(listen_fd: i64, timeout_ms: i64) -> i64
    ///
    /// SO_RCVTIMEO on the listening socket affects accept(),
    /// returning -1 with errno=EAGAIN on timeout (per POSIX).
    /// `verum_tcp_accept` returns the i64 from accept() directly,
    /// so timeout surfaces as -1.
    fn emit_tcp_accept_timeout(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_tcp_accept_timeout"); }
        let func = self.get_or_declare_fn(module, "verum_tcp_accept_timeout", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let listen_fd = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let timeout_ms = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        let (sol, rcv, _snd) = self.target_socket_timeout_consts(module);
        self.emit_setsockopt_timeval_ms(module, &builder, listen_fd, sol, rcv, timeout_ms)?;

        let accept_fn = self
            .get_or_declare_fn(
                module,
                "verum_tcp_accept",
                i64_type.fn_type(&[i64_type.into()], false),
            );
        let result = builder
            .build_call(accept_fn, &[listen_fd.into()], "at")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_tcp_connect_timeout(host: i64 Text, port: i64, timeout_ms: i64) -> i64
    ///
    /// Pragmatic AOT shim: delegates to `verum_tcp_connect(host,
    /// port)` which uses the kernel's default connect deadline.
    /// True deadline-aware connect requires non-blocking sockets +
    /// poll(POLLOUT) — tracked as a follow-up.  The current shape
    /// preserves link-time correctness; semantic-deadline parity
    /// is best-effort.  `timeout_ms` is intentionally ignored.
    fn emit_tcp_connect_timeout(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let fn_type =
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_tcp_connect_timeout"); }
        let func = self.get_or_declare_fn(module, "verum_tcp_connect_timeout", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let host = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let port = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        // timeout_ms is param 2 — currently unused (see doc comment).

        // **Canonical routing** (task #19 close): `verum_tcp_connect`
        // canonical signature per `syscall_registry::VERUM_RUNTIME_SYMBOLS`
        // is `i64 (ptr host, i64 port) -> i64`.  Pre-fix this site
        // declared the local `fn_type` as `i64 (i64, i64)`, recorded
        // in the SIGNATURE_MISMATCH_REGISTRY as the last remaining
        // informational mismatch post-tasks #15/#16.
        //
        // Fix: route through canonical (ptr, i64) — the registry-first
        // `get_or_declare_function` enforces this regardless, but we
        // pass the canonical hint here to keep the diagnostic registry
        // quiet for the common case.  The host param of THIS function
        // (timeout wrapper) is an i64-shaped Text handle, so we
        // convert to a raw char* via `verum_text_get_ptr` at the
        // boundary — same pattern as `instruction.rs::TcpStream.connect`
        // (line ~14488).
        let text_get_ptr_fn = {
            let ft = ptr_type.fn_type(&[i64_type.into()], false);
            super::error::get_or_declare_function(module, "verum_text_get_ptr", ft)
        };
        let host_ptr = builder
            .build_call(text_get_ptr_fn, &[host.into()], "tct_host_cptr")
            .or_llvm_err()?
            .basic_value_or("text_get_ptr: no value")?
            .into_pointer_value();
        let connect_fn = self
            .get_or_declare_fn(
                module,
                "verum_tcp_connect",
                i64_type.fn_type(&[ptr_type.into(), i64_type.into()], false),
            );
        let result = builder
            .build_call(connect_fn, &[host_ptr.into(), port.into()], "ct")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_udp_recv_timeout(fd: i64, max_len: i64, timeout_ms: i64) -> i64 (Text)
    fn emit_udp_recv_timeout(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let fn_type =
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_udp_recv_timeout"); }
        let func = self.get_or_declare_fn(module, "verum_udp_recv_timeout", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let fd = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let max_len = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let timeout_ms = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();

        let (sol, rcv, _snd) = self.target_socket_timeout_consts(module);
        self.emit_setsockopt_timeval_ms(module, &builder, fd, sol, rcv, timeout_ms)?;

        let udp_recv_fn = self
            .get_or_declare_fn(
                module,
                "verum_udp_recv_text",
                i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
            );
        let result = builder
            .build_call(udp_recv_fn, &[fd.into(), max_len.into()], "ur")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_tcp_close(fd: i64) -> i64
    fn emit_tcp_close(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();

        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_tcp_close"); }
        let func = self.get_or_declare_fn(module, "verum_tcp_close", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let fd = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let fd32 = fd; // i64 Verum ABI — no truncation needed
        let close_fn = module.get_function("verum_internal_close").or_missing_fn("verum_internal_close")?;
        let r = builder
            .build_call(close_fn, &[fd32.into()], "r")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder.build_return(Some(&r)).or_llvm_err()?; // i64 Verum ABI — no extension needed
        Ok(())
    }

    /// verum_udp_bind(port: i64) -> i64
    fn emit_udp_bind(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();

        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_udp_bind"); }
        let func = self.get_or_declare_fn(module, "verum_udp_bind", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let sock_ok = ctx.append_basic_block(func, "sock_ok");
        let ret_fail = ctx.append_basic_block(func, "ret_fail");

        builder.position_at_end(entry);
        let port = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();

        // socket(AF_INET, SOCK_DGRAM, 0)
        let socket_fn = module.get_function("socket").or_missing_fn("socket")?;
        let fd = self.call_native_i64(
            &builder,
            socket_fn,
            &[
                i64_type.const_int(2, false).into(),
                i64_type.const_int(2, false).into(),
                i64_type.const_zero().into(),
            ],
            "fd",
        )?;
        let fd_good = builder
            .build_int_compare(IntPredicate::SGE, fd, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(fd_good, sock_ok, ret_fail)
            .or_llvm_err()?;

        builder.position_at_end(ret_fail);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;

        builder.position_at_end(sock_ok);
        let port_be = self.build_htons(&builder, port)?;
        let saddr = self.build_sockaddr_in(
            module,
            &builder,
            i32_type.const_int(2, false),
            port_be,
            i32_type.const_zero(),
        )?;

        let bind_fn = module.get_function("bind").or_missing_fn("bind")?;
        let br = self.call_native_i64(
            &builder,
            bind_fn,
            &[fd.into(), saddr.into(), i64_type.const_int(16, false).into()],
            "br",
        )?;
        let bind_good = builder
            .build_int_compare(IntPredicate::SGE, br, i64_type.const_zero(), "bok")
            .or_llvm_err()?;
        let ret_ok = ctx.append_basic_block(func, "ret_ok");
        builder
            .build_conditional_branch(bind_good, ret_ok, ret_fail)
            .or_llvm_err()?;

        builder.position_at_end(ret_ok);
        builder.build_return(Some(&fd)).or_llvm_err()?;
        Ok(())
    }

    /// verum_udp_send_text(fd: i64, data: i64, host: ptr, port: i64) -> i64
    fn emit_udp_send_text(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(
            &[
                i64_type.into(),
                i64_type.into(),
                ptr_type.into(),
                i64_type.into(),
            ],
            false,
        );
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_udp_send_text"); }
        let func = self.get_or_declare_fn(module, "verum_udp_send_text", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let text_get_ptr_fn = self.get_or_declare_fn(
            module,
            "verum_text_get_ptr",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let strlen_fn = self.get_or_declare_fn(
            module,
            "verum_internal_strlen",
            i64_type.fn_type(&[ptr_type.into()], false),
        );
        let sendto_fn = module.get_function("sendto").or_missing_fn("sendto")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let do_send = ctx.append_basic_block(func, "do_send");
        let ret_zero = ctx.append_basic_block(func, "ret_zero");

        builder.position_at_end(entry);
        let fd = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let data = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let _host = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_pointer_value();
        let port = func
            .get_nth_param(3)
            .or_internal("missing param 3")?
            .into_int_value();

        let txt_ptr = builder
            .build_call(text_get_ptr_fn, &[data.into()], "ptr")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        let ptr_null = builder.build_is_null(txt_ptr, "pn").or_llvm_err()?;
        builder
            .build_conditional_branch(ptr_null, ret_zero, do_send)
            .or_llvm_err()?;

        builder.position_at_end(ret_zero);
        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;

        builder.position_at_end(do_send);
        let len = builder
            .build_call(strlen_fn, &[txt_ptr.into()], "len")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();

        // Build destination sockaddr_in (localhost for now).
        let port_be = self.build_htons(&builder, port)?;
        let dest_addr = i32_type.const_int(0x0100007f, false); // 127.0.0.1
        let saddr =
            self.build_sockaddr_in(module, &builder, i32_type.const_int(2, false), port_be, dest_addr)?;

        let n = self.call_native_i64(
            &builder,
            sendto_fn,
            &[
                fd.into(),
                txt_ptr.into(),
                len.into(),
                i64_type.const_zero().into(),
                saddr.into(),
                i64_type.const_int(16, false).into(),
            ],
            "n",
        )?;
        let is_ok = builder
            .build_int_compare(IntPredicate::SGE, n, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        let result = builder
            .build_select(is_ok, n, i64_type.const_all_ones(), "r")
            .or_llvm_err()?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_udp_recv_text(fd: i64, max_len: i64) -> i64 (Text object)
    fn emit_udp_recv_text(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_udp_recv_text"); }
        let func = self.get_or_declare_fn(module, "verum_udp_recv_text", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let dealloc_fn = self.get_or_declare_fn(
            module,
            "verum_cbgr_deallocate",
            ctx.void_type().fn_type(&[ptr_type.into()], false),
        );
        let text_alloc_fn = self.get_or_declare_fn(
            module,
            "verum_text_alloc",
            i64_type.fn_type(&[ptr_type.into(), i64_type.into(), i64_type.into()], false),
        );
        let text_from_cstr_fn = self.get_or_declare_fn(
            module,
            "verum_text_from_cstr",
            i64_type.fn_type(&[ptr_type.into()], false),
        );
        let recvfrom_fn = module.get_function("recvfrom").or_missing_fn("recvfrom")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let recv_ok = ctx.append_basic_block(func, "recv_ok");
        let ret_empty = ctx.append_basic_block(func, "ret_empty");

        builder.position_at_end(entry);
        let fd = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let max_len = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        let is_pos = builder
            .build_int_compare(IntPredicate::SGT, max_len, i64_type.const_zero(), "pos")
            .or_llvm_err()?;
        let buf_size = builder
            .build_select(is_pos, max_len, i64_type.const_int(4096, false), "bs")
            .or_llvm_err()?
            .into_int_value();
        let alloc_size = builder
            .build_int_add(buf_size, i64_type.const_int(1, false), "as")
            .or_llvm_err()?;

        let buf = super::text_storage::allocate_bytes(
            ctx, &builder, module, alloc_size, "buf",
        )?;

        let n = self.call_native_i64(
            &builder,
            recvfrom_fn,
            &[
                fd.into(),
                buf.into(),
                buf_size.into(),
                i64_type.const_zero().into(),
                ptr_type.const_null().into(),
                ptr_type.const_null().into(),
            ],
            "n",
        )?;
        let n_pos = builder
            .build_int_compare(IntPredicate::SGT, n, i64_type.const_zero(), "np")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(n_pos, recv_ok, ret_empty)
            .or_llvm_err()?;

        builder.position_at_end(ret_empty);
        builder
            .build_call(dealloc_fn, &[buf.into()], "")
            .or_llvm_err()?;
        let empty_str = builder.build_global_string_ptr("", "e").or_llvm_err()?;
        let empty_text = builder
            .build_call(
                text_from_cstr_fn,
                &[empty_str.as_pointer_value().into()],
                "et",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&empty_text)).or_llvm_err()?;

        builder.position_at_end(recv_ok);
        // SAFETY: GEP into the UDP recv buffer at offset n to write a null terminator; n < alloc_size
        let term_ptr = unsafe { builder.build_gep(i8_type, buf, &[n], "tp").or_llvm_err()? };
        builder
            .build_store(term_ptr, i8_type.const_zero())
            .or_llvm_err()?;
        // Transfer the CBGR buffer to Text. Capacity excludes the terminator.
        let text = builder
            .build_call(
                text_alloc_fn,
                &[buf.into(), n.into(), buf_size.into()],
                "text",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_return(Some(&text)).or_llvm_err()?;
        Ok(())
    }

    /// verum_udp_close(fd: i64) -> i64
    fn emit_udp_close(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();

        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        if aot_trace_runtime_enabled() { eprintln!("[platform-ir]   net:verum_udp_close"); }
        let func = self.get_or_declare_fn(module, "verum_udp_close", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let fd = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let fd32 = fd; // i64 Verum ABI — no truncation needed
        let close_fn = module.get_function("verum_internal_close").or_missing_fn("verum_internal_close")?;
        let r = builder
            .build_call(close_fn, &[fd32.into()], "r")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder.build_return(Some(&r)).or_llvm_err()?; // i64 Verum ABI — no extension needed
        Ok(())
    }

    // ========================================================================
    // Process I/O — LLVM IR (replaces C verum_process_wait, fd_read_all, fd_close)
    // ========================================================================

    fn emit_process_io(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.emit_process_wait(module)?;
        self.emit_fd_read_all_ir(module)?;
        self.emit_fd_close_ir(module)?;
        Ok(())
    }

    /// verum_process_wait(pid: i64) -> i64 (raw waitpid status)
    fn emit_process_wait(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        // `waitpid` is registry-canonical (predeclare_all lands the
        // i64 spelling first). Pre-fix this site hand-declared the C
        // widths and called with i32-shaped args — which became
        // verifier-invalid (`i32` args into `i64` params, i64-vs-i32
        // ICmp) the moment the registry declaration won the name.
        // Registry getter + the ONE adaptive call authority.
        let waitpid_fn = super::error::get_or_declare_function(
            module,
            "waitpid",
            i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
        );

        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_process_wait", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let pid = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();

        let status_alloca = builder.build_alloca(i32_type, "status").or_llvm_err()?;
        builder
            .build_store(status_alloca, i32_type.const_zero())
            .or_llvm_err()?;

        let result = self.call_native_i64(
            &builder,
            waitpid_fn,
            &[
                pid.into(),
                status_alloca.into(),
                i64_type.const_zero().into(),
            ],
            "wr",
        )?;

        let failed = builder
            .build_int_compare(IntPredicate::SLT, result, i64_type.const_zero(), "fail")
            .or_llvm_err()?;
        let status_val = builder
            .build_load(i32_type, status_alloca, "sv")
            .or_llvm_err()?
            .into_int_value();
        let status64 = builder
            .build_int_s_extend(status_val, i64_type, "s64")
            .or_llvm_err()?;
        let ret = builder
            .build_select(failed, i64_type.const_all_ones(), status64, "ret")
            .or_llvm_err()?;
        builder.build_return(Some(&ret)).or_llvm_err()?;
        Ok(())
    }

    /// verum_fd_read_all(fd: i64) -> i64 (ptr to [len, cap, buf] header)
    fn emit_fd_read_all_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_io_syscalls_declared(module)?;
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_fd_read_all", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let dealloc_fn = self.get_or_declare_fn(
            module,
            "verum_dealloc",
            ctx.void_type()
                .fn_type(&[ptr_type.into(), i64_type.into()], false),
        );
        let memcpy_fn = super::runtime::RuntimeLowering::new(ctx).get_or_declare_memcpy(module);
        let read_fn = module.get_function("verum_internal_read").or_missing_fn("verum_internal_read")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let read_loop = ctx.append_basic_block(func, "read_loop");
        let grow_buf = ctx.append_basic_block(func, "grow_buf");
        let do_read = ctx.append_basic_block(func, "do_read");
        let check_read = ctx.append_basic_block(func, "check_read");
        let read_eof = ctx.append_basic_block(func, "read_eof");
        let ret_zero = ctx.append_basic_block(func, "ret_zero");

        builder.position_at_end(entry);
        let fd = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let init_cap = i64_type.const_int(4096, false);
        let init_buf = builder
            .build_call(alloc_fn, &[init_cap.into()], "buf0")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        let buf_null = builder.build_is_null(init_buf, "bn").or_llvm_err()?;
        builder
            .build_conditional_branch(buf_null, ret_zero, read_loop)
            .or_llvm_err()?;

        builder.position_at_end(ret_zero);
        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;

        // read_loop
        builder.position_at_end(read_loop);
        let buf_phi = builder.build_phi(ptr_type, "buf").or_llvm_err()?;
        let len_phi = builder.build_phi(i64_type, "len").or_llvm_err()?;
        let cap_phi = builder.build_phi(i64_type, "cap").or_llvm_err()?;
        buf_phi.add_incoming(&[(&init_buf, entry)]);
        len_phi.add_incoming(&[(&i64_type.const_zero(), entry)]);
        cap_phi.add_incoming(&[(&init_cap, entry)]);
        let cur_buf = buf_phi.as_basic_value().into_pointer_value();
        let cur_len = len_phi.as_basic_value().into_int_value();
        let cur_cap = cap_phi.as_basic_value().into_int_value();
        let need_grow = builder
            .build_int_compare(IntPredicate::UGE, cur_len, cur_cap, "ng")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(need_grow, grow_buf, do_read)
            .or_llvm_err()?;

        // grow_buf
        builder.position_at_end(grow_buf);
        let new_cap = builder
            .build_int_mul(cur_cap, i64_type.const_int(2, false), "nc")
            .or_llvm_err()?;
        let new_buf = builder
            .build_call(alloc_fn, &[new_cap.into()], "nb")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_call(
                memcpy_fn,
                &[new_buf.into(), cur_buf.into(), cur_len.into()],
                "",
            )
            .or_llvm_err()?;
        builder
            .build_call(dealloc_fn, &[cur_buf.into(), cur_cap.into()], "")
            .or_llvm_err()?;
        builder.build_unconditional_branch(do_read).or_llvm_err()?;

        // do_read
        builder.position_at_end(do_read);
        let rd_buf = builder.build_phi(ptr_type, "rb").or_llvm_err()?;
        let rd_cap = builder.build_phi(i64_type, "rc").or_llvm_err()?;
        rd_buf.add_incoming(&[(&cur_buf, read_loop), (&new_buf, grow_buf)]);
        rd_cap.add_incoming(&[(&cur_cap, read_loop), (&new_cap, grow_buf)]);
        let rd_buf_val = rd_buf.as_basic_value().into_pointer_value();
        let rd_cap_val = rd_cap.as_basic_value().into_int_value();
        // SAFETY: GEP to advance the read buffer pointer by cur_len bytes for the next read() call; cur_len <= cap
        let buf_offset = unsafe {
            builder
                .build_gep(i8_type, rd_buf_val, &[cur_len], "bo")
                .or_llvm_err()?
        };
        let remaining = builder
            .build_int_sub(rd_cap_val, cur_len, "rem")
            .or_llvm_err()?;
        let fd32 = fd; // i64 Verum ABI — no truncation needed
        let n = builder
            .build_call(
                read_fn,
                &[fd32.into(), buf_offset.into(), remaining.into()],
                "n",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder
            .build_unconditional_branch(check_read)
            .or_llvm_err()?;

        // check_read
        builder.position_at_end(check_read);
        let new_len = builder.build_int_add(cur_len, n, "nl").or_llvm_err()?;
        let is_eof = builder
            .build_int_compare(IntPredicate::SLE, n, i64_type.const_zero(), "eof")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_eof, read_eof, read_loop)
            .or_llvm_err()?;
        buf_phi.add_incoming(&[(&rd_buf_val, check_read)]);
        len_phi.add_incoming(&[(&new_len, check_read)]);
        cap_phi.add_incoming(&[(&rd_cap_val, check_read)]);

        // read_eof: allocate [len, cap, buf] header
        builder.position_at_end(read_eof);
        let hdr_size = i64_type.const_int(24, false); // 3 x i64
        let hdr = builder
            .build_call(alloc_fn, &[hdr_size.into()], "hdr")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        // Store len at hdr[0]
        let hdr_0 = hdr;
        builder.build_store(hdr_0, cur_len).or_llvm_err()?;
        // Store cap at hdr[1]
        // SAFETY: GEP into the 24-byte [len, cap, buf_ptr] byte-array header at slot 1 (capacity)
        let hdr_1 = unsafe {
            builder
                .build_gep(i64_type, hdr, &[i64_type.const_int(1, false)], "h1")
                .or_llvm_err()?
        };
        builder.build_store(hdr_1, rd_cap_val).or_llvm_err()?;
        // Store buf ptr as i64 at hdr[2]
        let buf_as_i64 = builder
            .build_ptr_to_int(rd_buf_val, i64_type, "bi64")
            .or_llvm_err()?;
        // SAFETY: GEP into the 24-byte [len, cap, buf_ptr] byte-array header at slot 2 (data pointer)
        let hdr_2 = unsafe {
            builder
                .build_gep(i64_type, hdr, &[i64_type.const_int(2, false)], "h2")
                .or_llvm_err()?
        };
        builder.build_store(hdr_2, buf_as_i64).or_llvm_err()?;
        let hdr_as_i64 = builder
            .build_ptr_to_int(hdr, i64_type, "hi64")
            .or_llvm_err()?;
        builder.build_return(Some(&hdr_as_i64)).or_llvm_err()?;
        Ok(())
    }

    /// verum_fd_close(fd: i64) -> void
    fn emit_fd_close_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_io_syscalls_declared(module)?;
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();

        let fn_type = ctx.void_type().fn_type(&[i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_fd_close", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let do_close = ctx.append_basic_block(func, "do_close");
        let ret = ctx.append_basic_block(func, "ret");

        builder.position_at_end(entry);
        let fd = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let fd_valid = builder
            .build_int_compare(IntPredicate::SGE, fd, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(fd_valid, do_close, ret)
            .or_llvm_err()?;

        builder.position_at_end(do_close);
        let fd32 = fd; // i64 Verum ABI — no truncation needed
        let close_fn = module.get_function("verum_internal_close").or_missing_fn("verum_internal_close")?;
        builder
            .build_call(close_fn, &[fd32.into()], "")
            .or_llvm_err()?;
        builder.build_unconditional_branch(ret).or_llvm_err()?;

        builder.position_at_end(ret);
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // Context system — declarations and LLVM IR implementations
    // ========================================================================

    fn emit_socket_options(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_networking_syscalls(module)?;
        self.ensure_socket_option_syscalls(module)?;
        self.emit_socket_set_nonblocking(module)?;
        self.emit_socket_set_blocking(module)?;
        self.emit_socket_set_reuseaddr(module)?;
        self.emit_socket_set_nodelay(module)?;
        self.emit_socket_set_keepalive(module)?;
        self.emit_socket_get_error(module)?;
        self.emit_socket_connect_nonblocking(module)?;
        self.emit_socket_accept_nonblocking(module)?;
        Ok(())
    }
    fn ensure_socket_option_syscalls(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        if !target_is_linux(module) {
            super::syscall_registry::get_or_declare(module, self.context, "fcntl")?;
            super::syscall_registry::get_or_declare(module, self.context, "getsockopt")?;
        }
        Ok(())
    }
    fn emit_socket_set_nonblocking(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_socket_set_nonblocking",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        // O_NONBLOCK: Darwin/BSD=0x0004, Linux=0x800. TARGET-triple dispatch.
        let o_nonblock: u64 = if target_is_linux(module) {
            0x800
        } else {
            0x0004
        };
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let getfl_ok = ctx.append_basic_block(func, "getfl_ok");
        let ret_fail = ctx.append_basic_block(func, "ret_fail");
        builder.position_at_end(entry);
        let fd = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let flags = if target_is_linux(module) {
            let sys_fcntl: u64 = if target_is_aarch64(module) { 25 } else { 72 };
            self.emit_linux_syscall(
                &builder,
                module,
                sys_fcntl,
                &[fd, i64_type.const_int(3, false), i64_type.const_zero()],
            )?
        } else {
            let fcntl_fn = module.get_function("fcntl").or_missing_fn("fcntl")?;
            self.call_native_i64(
                &builder,
                fcntl_fn,
                &[
                    fd.into(),
                    i64_type.const_int(3, false).into(),
                    i64_type.const_zero().into(),
                ],
                "flags",
            )?
        };
        let ok = builder
            .build_int_compare(IntPredicate::SGE, flags, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(ok, getfl_ok, ret_fail)
            .or_llvm_err()?;
        builder.position_at_end(ret_fail);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;
        builder.position_at_end(getfl_ok);
        let nf = builder
            .build_or(flags, i64_type.const_int(o_nonblock, false), "nf")
            .or_llvm_err()?;
        let r = if target_is_linux(module) {
            let sys_fcntl: u64 = if target_is_aarch64(module) { 25 } else { 72 };
            let raw = self.emit_linux_syscall(
                &builder,
                module,
                sys_fcntl,
                &[fd, i64_type.const_int(4, false), nf],
            )?;
            let is_err = builder
                .build_int_compare(IntPredicate::SLT, raw, i64_type.const_zero(), "err")
                .or_llvm_err()?;
            builder
                .build_select(is_err, i64_type.const_all_ones(), raw, "r")
                .or_llvm_err()?
                .into_int_value()
        } else {
            let fcntl_fn = module.get_function("fcntl").or_missing_fn("fcntl")?;
            self.call_native_i64(
                &builder,
                fcntl_fn,
                &[fd.into(), i64_type.const_int(4, false).into(), nf.into()],
                "r",
            )?
        };
        builder.build_return(Some(&r)).or_llvm_err()?;
        Ok(())
    }
    fn emit_socket_set_blocking(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_socket_set_blocking",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        // O_NONBLOCK (cleared here): Darwin/BSD=0x0004, Linux=0x800.
        let o_nonblock: u64 = if target_is_linux(module) {
            0x800
        } else {
            0x0004
        };
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let getfl_ok = ctx.append_basic_block(func, "getfl_ok");
        let ret_fail = ctx.append_basic_block(func, "ret_fail");
        builder.position_at_end(entry);
        let fd = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let flags = if target_is_linux(module) {
            let sys_fcntl: u64 = if target_is_aarch64(module) { 25 } else { 72 };
            self.emit_linux_syscall(
                &builder,
                module,
                sys_fcntl,
                &[fd, i64_type.const_int(3, false), i64_type.const_zero()],
            )?
        } else {
            let fcntl_fn = module.get_function("fcntl").or_missing_fn("fcntl")?;
            self.call_native_i64(
                &builder,
                fcntl_fn,
                &[
                    fd.into(),
                    i64_type.const_int(3, false).into(),
                    i64_type.const_zero().into(),
                ],
                "flags",
            )?
        };
        let ok = builder
            .build_int_compare(IntPredicate::SGE, flags, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(ok, getfl_ok, ret_fail)
            .or_llvm_err()?;
        builder.position_at_end(ret_fail);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;
        builder.position_at_end(getfl_ok);
        let nf = builder
            .build_and(flags, i64_type.const_int(!o_nonblock, false), "nf")
            .or_llvm_err()?;
        let r = if target_is_linux(module) {
            let sys_fcntl: u64 = if target_is_aarch64(module) { 25 } else { 72 };
            let raw = self.emit_linux_syscall(
                &builder,
                module,
                sys_fcntl,
                &[fd, i64_type.const_int(4, false), nf],
            )?;
            let is_err = builder
                .build_int_compare(IntPredicate::SLT, raw, i64_type.const_zero(), "err")
                .or_llvm_err()?;
            builder
                .build_select(is_err, i64_type.const_all_ones(), raw, "r")
                .or_llvm_err()?
                .into_int_value()
        } else {
            let fcntl_fn = module.get_function("fcntl").or_missing_fn("fcntl")?;
            self.call_native_i64(
                &builder,
                fcntl_fn,
                &[fd.into(), i64_type.const_int(4, false).into(), nf.into()],
                "r",
            )?
        };
        builder.build_return(Some(&r)).or_llvm_err()?;
        Ok(())
    }
    fn emit_setsockopt_bool_helper(
        &self,
        module: &Module<'ctx>,
        func_name: &str,
        sol_level: u64,
        opt_name: u64,
    ) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let func = self.get_or_declare_fn(
            module,
            func_name,
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let fd = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let va = builder.build_alloca(i32_type, "val").or_llvm_err()?;
        builder
            .build_store(va, i32_type.const_int(1, false))
            .or_llvm_err()?;
        let setsockopt_fn = module
            .get_function("setsockopt")
            .or_missing_fn("setsockopt")?;
        let r = self.call_native_i64(
            &builder,
            setsockopt_fn,
            &[
                fd.into(),
                i64_type.const_int(sol_level, false).into(),
                i64_type.const_int(opt_name, false).into(),
                va.into(),
                i64_type.const_int(4, false).into(),
            ],
            "r",
        )?;
        builder.build_return(Some(&r)).or_llvm_err()?;
        Ok(())
    }
    fn emit_socket_set_reuseaddr(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        // SOL_SOCKET / SO_REUSEADDR — TARGET-dependent.
        // Darwin: SOL_SOCKET=0xFFFF, SO_REUSEADDR=0x0004
        // Linux: SOL_SOCKET=1, SO_REUSEADDR=2
        // Other (BSD-derived): use Darwin layout as best-fit fallback.
        let (s, o) = if target_is_linux(module) {
            (1u64, 2u64)
        } else {
            (0xFFFFu64, 0x0004u64)
        };
        self.emit_setsockopt_bool_helper(module, "verum_socket_set_reuseaddr", s, o)?;
        Ok(())
    }
    fn emit_socket_set_nodelay(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.emit_setsockopt_bool_helper(module, "verum_socket_set_nodelay", 6, 1)?;
        Ok(())
    }
    fn emit_socket_set_keepalive(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        // SO_KEEPALIVE: Darwin=0x0008, Linux=9.
        let (s, o) = if target_is_linux(module) {
            (1u64, 9u64)
        } else {
            (0xFFFFu64, 0x0008u64)
        };
        self.emit_setsockopt_bool_helper(module, "verum_socket_set_keepalive", s, o)?;
        Ok(())
    }
    fn emit_socket_get_error(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_socket_get_error",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        // SO_ERROR: Darwin SOL_SOCKET=0xFFFF / SO_ERROR=0x1007;
        // Linux SOL_SOCKET=1 / SO_ERROR=4. TARGET-triple dispatch.
        let (sol, soe) = if target_is_linux(module) {
            (1u64, 4u64)
        } else {
            (0xFFFFu64, 0x1007u64)
        };
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let gso_ok = ctx.append_basic_block(func, "gso_ok");
        let ret_fail = ctx.append_basic_block(func, "ret_fail");
        builder.position_at_end(entry);
        let fd = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let va = builder.build_alloca(i32_type, "val").or_llvm_err()?;
        let la = builder.build_alloca(i32_type, "len").or_llvm_err()?;
        builder
            .build_store(va, i32_type.const_zero())
            .or_llvm_err()?;
        builder
            .build_store(la, i32_type.const_int(4, false))
            .or_llvm_err()?;
        let r = if target_is_linux(module) {
            let sys_getsockopt: u64 = if target_is_aarch64(module) { 209 } else { 55 };
            let va_i64 = builder.build_ptr_to_int(va, i64_type, "va_i64").or_llvm_err()?;
            let la_i64 = builder.build_ptr_to_int(la, i64_type, "la_i64").or_llvm_err()?;
            self.emit_linux_syscall(
                &builder,
                module,
                sys_getsockopt,
                &[
                    fd,
                    i64_type.const_int(sol, false),
                    i64_type.const_int(soe, false),
                    va_i64,
                    la_i64,
                ],
            )?
        } else {
            let getsockopt_fn = module
                .get_function("getsockopt")
                .or_missing_fn("getsockopt")?;
            self.call_native_i64(
                &builder,
                getsockopt_fn,
                &[
                    fd.into(),
                    i64_type.const_int(sol, false).into(),
                    i64_type.const_int(soe, false).into(),
                    va.into(),
                    la.into(),
                ],
                "r",
            )?
        };
        let ok = builder
            .build_int_compare(IntPredicate::SGE, r, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(ok, gso_ok, ret_fail)
            .or_llvm_err()?;
        builder.position_at_end(gso_ok);
        let v = builder
            .build_load(i32_type, va, "v")
            .or_llvm_err()?
            .into_int_value();
        let v64 = builder
            .build_int_z_extend(v, i64_type, "v64")
            .or_llvm_err()?;
        builder.build_return(Some(&v64)).or_llvm_err()?;
        builder.position_at_end(ret_fail);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;
        Ok(())
    }
    fn emit_socket_connect_nonblocking(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_socket_connect_nonblocking",
            i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        // EINPROGRESS: Darwin=36, Linux=115.
        let einprogress: u64 = if target_is_linux(module) { 115 } else { 36 };
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let check_errno = ctx.append_basic_block(func, "check_errno");
        let ret_ok = ctx.append_basic_block(func, "ret_ok");
        let ret_inp = ctx.append_basic_block(func, "ret_inprogress");
        let ret_fail = ctx.append_basic_block(func, "ret_fail");
        builder.position_at_end(entry);
        let fd = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let addr = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_pointer_value();
        let alen = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();
        let connect_fn = module.get_function("connect").or_missing_fn("connect")?;
        let cr = self.call_native_i64(
            &builder,
            connect_fn,
            &[fd.into(), addr.into(), alen.into()],
            "cr",
        )?;
        let cok = builder
            .build_int_compare(IntPredicate::SGE, cr, i64_type.const_zero(), "cok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(cok, ret_ok, check_errno)
            .or_llvm_err()?;
        builder.position_at_end(ret_ok);
        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;
        builder.position_at_end(check_errno);
        let ev64 = if target_is_linux(module) {
            // Linux direct syscall wrapper (`emit_libc_free_socket_wrapper`)
            // returns `-errno` directly in `cr` without calling glibc `__errno_location`.
            builder.build_int_neg(cr, "ev64").or_llvm_err()?
        } else {
            // Darwin/BSD libSystem stub returns `-1` and stores errno in `__error()`.
            let errno_fn = self.get_or_declare_fn(module, "__error", ptr_type.fn_type(&[], false));
            let ep = builder
                .build_call(errno_fn, &[], "ep")
                .or_llvm_err()?
                .basic_value_or("expected basic value")?
                .into_pointer_value();
            let ev = builder
                .build_load(i32_type, ep, "ev")
                .or_llvm_err()?
                .into_int_value();
            builder
                .build_int_z_extend(ev, i64_type, "ev64")
                .or_llvm_err()?
        };
        let ip = builder
            .build_int_compare(
                IntPredicate::EQ,
                ev64,
                i64_type.const_int(einprogress, false),
                "ip",
            )
            .or_llvm_err()?;
        builder
            .build_conditional_branch(ip, ret_inp, ret_fail)
            .or_llvm_err()?;
        builder.position_at_end(ret_inp);
        builder
            .build_return(Some(&i64_type.const_int(1, false)))
            .or_llvm_err()?;
        builder.position_at_end(ret_fail);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;
        Ok(())
    }
    fn emit_socket_accept_nonblocking(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_socket_accept_nonblocking",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let fd = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let accept_fn = module.get_function("accept").or_missing_fn("accept")?;
        let cfd = self.call_native_i64(
            &builder,
            accept_fn,
            &[
                fd.into(),
                ptr_type.const_null().into(),
                ptr_type.const_null().into(),
            ],
            "cfd",
        )?;
        builder.build_return(Some(&cfd)).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // Channels — full LLVM IR (replaces C verum_chan_*)
    // ========================================================================
    //

    // VerumChanHeader layout (64 bytes):
    //  offset 0: mutex (i32 atomic — VerumMutex)
    //  offset 4: not_empty (i32 — VerumCondVar)
    //  offset 8: not_full (i32 — VerumCondVar)
    //  offset 16: capacity (i64)
    //  offset 24: len (i64)
    //  offset 32: head (i64)
    //  offset 40: tail (i64)
    //  offset 48: closed (i64)
    //  offset 56: data_ptr (i64 — pointer to i64 array)

    fn ensure_sync_helpers_declared(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let decls: &[(&str, verum_llvm::types::FunctionType<'ctx>)] = &[
            (
                "verum_mutex_lock",
                void_type.fn_type(&[ptr_type.into()], false),
            ),
            (
                "verum_mutex_unlock",
                void_type.fn_type(&[ptr_type.into()], false),
            ),
            (
                "verum_cond_wait",
                void_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
            ),
            (
                "verum_cond_signal",
                void_type.fn_type(&[ptr_type.into()], false),
            ),
            (
                "verum_cond_broadcast",
                void_type.fn_type(&[ptr_type.into()], false),
            ),
        ];
        for (name, fn_type) in decls {
            if module.get_function(name).is_none() {
                module.add_function(name, *fn_type, None);
            }
        }
        Ok(())
    }

    fn emit_channels_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_sync_helpers_declared(module)?;
        self.emit_chan_new(module)?;
        self.emit_chan_send(module)?;
        self.emit_chan_recv(module)?;
        self.emit_chan_try_send(module)?;
        self.emit_chan_try_recv(module)?;
        self.emit_chan_close(module)?;
        self.emit_chan_len(module)?;
        self.emit_chan_is_closed(module)?;
        self.emit_chan_is_empty(module)?;
        self.emit_chan_is_full(module)?;
        Ok(())
    }

    /// verum_chan_new(capacity: i64) -> i64
    /// Alloc 64 bytes for header + capacity*8 for data ring buffer.
    fn emit_chan_new(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_chan_new",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let cap = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();

        // Allocate header (64 bytes), zero-init
        let hdr_ptr = builder
            .build_call(alloc_fn, &[i64_type.const_int(64, false).into()], "hdr")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_memset(
                hdr_ptr,
                1,
                i8_type.const_zero(),
                i64_type.const_int(64, false),
            )
            .or_llvm_err()?;

        // Store capacity at offset 16
        // SAFETY: GEP into the 64-byte channel header at offset 16 (capacity field)
        let cap_p = unsafe {
            builder
                .build_gep(i8_type, hdr_ptr, &[i64_type.const_int(16, false)], "cap_p")
                .or_llvm_err()?
        };
        builder.build_store(cap_p, cap).or_llvm_err()?;

        // Allocate data buffer (capacity * 8)
        let data_sz = builder
            .build_int_mul(cap, i64_type.const_int(8, false), "dsz")
            .or_llvm_err()?;
        let data_ptr = builder
            .build_call(alloc_fn, &[data_sz.into()], "data")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_memset(data_ptr, 1, i8_type.const_zero(), data_sz)
            .or_llvm_err()?;

        // Store data_ptr as i64 at offset 56
        let data_i64 = builder
            .build_ptr_to_int(data_ptr, i64_type, "di64")
            .or_llvm_err()?;
        // SAFETY: GEP into the 64-byte channel header at offset 56 (data ring buffer pointer)
        let dp_p = unsafe {
            builder
                .build_gep(i8_type, hdr_ptr, &[i64_type.const_int(56, false)], "dp_p")
                .or_llvm_err()?
        };
        builder.build_store(dp_p, data_i64).or_llvm_err()?;

        // Return header ptr as i64
        let result = builder
            .build_ptr_to_int(hdr_ptr, i64_type, "result")
            .or_llvm_err()?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_chan_send(chan: i64, value: i64) -> i64
    /// Blocking send: lock, while (len==cap && !closed) wait, store, signal, unlock.
    fn emit_chan_send(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_chan_send",
            i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;
        let cond_wait = module
            .get_function("verum_cond_wait")
            .or_missing_fn("verum_cond_wait")?;
        let cond_signal = module
            .get_function("verum_cond_signal")
            .or_missing_fn("verum_cond_signal")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let wait_loop = ctx.append_basic_block(func, "wait_loop");
        let check_closed = ctx.append_basic_block(func, "check_closed");
        let do_send = ctx.append_basic_block(func, "do_send");
        let ret_closed = ctx.append_basic_block(func, "ret_closed");

        builder.position_at_end(entry);
        let chan_i64 = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let value = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let hdr = builder
            .build_int_to_ptr(chan_i64, ptr_type, "hdr")
            .or_llvm_err()?;

        // Pointers to fields in the 64-byte channel header: {mutex:0, not_empty_cv:4, not_full_cv:8, cap:16, len:24, head:32, tail:40, closed:48, data_ptr:56}
        let mtx_p = hdr; // offset 0
        // SAFETY: GEP into the channel header at offset 4 (not_empty condvar)
        let not_empty_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(4, false)], "ne_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 8 (not_full condvar)
        let not_full_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(8, false)], "nf_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 16 (capacity)
        let cap_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(16, false)], "cap_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 24 (current length)
        let len_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(24, false)], "len_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 40 (tail index)
        let tail_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(40, false)], "tail_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 48 (closed flag)
        let closed_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(48, false)], "closed_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 56 (data ring buffer pointer)
        let data_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(56, false)], "data_p")
                .or_llvm_err()?
        };

        // Lock mutex
        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(wait_loop)
            .or_llvm_err()?;

        // wait_loop: while (len == cap && !closed) cond_wait(not_full, mutex)
        builder.position_at_end(wait_loop);
        let len = builder
            .build_load(i64_type, len_p, "len")
            .or_llvm_err()?
            .into_int_value();
        let cap = builder
            .build_load(i64_type, cap_p, "cap")
            .or_llvm_err()?
            .into_int_value();
        let full = builder
            .build_int_compare(IntPredicate::EQ, len, cap, "full")
            .or_llvm_err()?;
        let closed = builder
            .build_load(i64_type, closed_p, "closed")
            .or_llvm_err()?
            .into_int_value();
        let not_closed = builder
            .build_int_compare(IntPredicate::EQ, closed, i64_type.const_zero(), "nc")
            .or_llvm_err()?;
        let need_wait = builder.build_and(full, not_closed, "nw").or_llvm_err()?;
        builder
            .build_conditional_branch(need_wait, check_closed, do_send)
            .or_llvm_err()?;

        // check_closed: wait, then re-check (but first check if actually need to wait vs closed)
        builder.position_at_end(check_closed);
        builder
            .build_call(cond_wait, &[not_full_p.into(), mtx_p.into()], "")
            .or_llvm_err()?;
        // After wait, check closed again
        let closed2 = builder
            .build_load(i64_type, closed_p, "cl2")
            .or_llvm_err()?
            .into_int_value();
        let is_closed2 = builder
            .build_int_compare(IntPredicate::NE, closed2, i64_type.const_zero(), "ic2")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_closed2, ret_closed, wait_loop)
            .or_llvm_err()?;

        // do_send: check closed one more time, then store value
        builder.position_at_end(do_send);
        let closed3 = builder
            .build_load(i64_type, closed_p, "cl3")
            .or_llvm_err()?
            .into_int_value();
        let is_closed3 = builder
            .build_int_compare(IntPredicate::NE, closed3, i64_type.const_zero(), "ic3")
            .or_llvm_err()?;
        let do_store = ctx.append_basic_block(func, "do_store");
        builder
            .build_conditional_branch(is_closed3, ret_closed, do_store)
            .or_llvm_err()?;

        builder.position_at_end(do_store);
        // data[tail] = value
        let dp_i64 = builder
            .build_load(i64_type, data_p, "dp_i64")
            .or_llvm_err()?
            .into_int_value();
        let dp = builder
            .build_int_to_ptr(dp_i64, ptr_type, "dp")
            .or_llvm_err()?;
        let tail = builder
            .build_load(i64_type, tail_p, "tail")
            .or_llvm_err()?
            .into_int_value();
        let tail_off = builder
            .build_int_mul(tail, i64_type.const_int(8, false), "toff")
            .or_llvm_err()?;
        // SAFETY: GEP into the channel data ring buffer at slot[tail]; tail < cap, within the allocated buffer
        let slot = unsafe {
            builder
                .build_gep(i8_type, dp, &[tail_off], "slot")
                .or_llvm_err()?
        };
        builder.build_store(slot, value).or_llvm_err()?;

        // tail = (tail + 1) % cap (unsigned rem)
        let cap2 = builder
            .build_load(i64_type, cap_p, "cap2")
            .or_llvm_err()?
            .into_int_value();
        let tail_inc = builder
            .build_int_add(tail, i64_type.const_int(1, false), "ti")
            .or_llvm_err()?;
        let new_tail = builder
            .build_int_unsigned_rem(tail_inc, cap2, "nt")
            .or_llvm_err()?;
        builder.build_store(tail_p, new_tail).or_llvm_err()?;

        // len++
        let len2 = builder
            .build_load(i64_type, len_p, "len2")
            .or_llvm_err()?
            .into_int_value();
        let new_len = builder
            .build_int_add(len2, i64_type.const_int(1, false), "nl")
            .or_llvm_err()?;
        builder.build_store(len_p, new_len).or_llvm_err()?;

        // signal not_empty, unlock, return 0
        builder
            .build_call(cond_signal, &[not_empty_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;

        // ret_closed: unlock, return -1
        builder.position_at_end(ret_closed);
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;
        Ok(())
    }

    /// verum_chan_recv(chan: i64, ok_out: ptr) -> i64
    /// Blocking recv: lock, while (len==0 && !closed) wait, read, signal, unlock.
    fn emit_chan_recv(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_chan_recv",
            i64_type.fn_type(&[i64_type.into(), ptr_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;
        let cond_wait = module
            .get_function("verum_cond_wait")
            .or_missing_fn("verum_cond_wait")?;
        let cond_signal = module
            .get_function("verum_cond_signal")
            .or_missing_fn("verum_cond_signal")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let wait_loop = ctx.append_basic_block(func, "wait_loop");
        let do_wait = ctx.append_basic_block(func, "do_wait");
        let check_empty_closed = ctx.append_basic_block(func, "check_empty_closed");
        let do_recv = ctx.append_basic_block(func, "do_recv");
        let ret_empty_closed = ctx.append_basic_block(func, "ret_empty_closed");

        builder.position_at_end(entry);
        let chan_i64 = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let ok_out = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_pointer_value();
        let hdr = builder
            .build_int_to_ptr(chan_i64, ptr_type, "hdr")
            .or_llvm_err()?;

        let mtx_p = hdr;
        // SAFETY: GEP into the channel header at offset 4 (not_empty condvar)
        let not_empty_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(4, false)], "ne_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 8 (not_full condvar)
        let not_full_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(8, false)], "nf_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 24 (current length)
        let len_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(24, false)], "len_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 32 (head index)
        let head_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(32, false)], "head_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 48 (closed flag)
        let closed_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(48, false)], "closed_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 56 (data ring buffer pointer)
        let data_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(56, false)], "data_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 16 (capacity)
        let cap_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(16, false)], "cap_p")
                .or_llvm_err()?
        };

        // Lock
        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(wait_loop)
            .or_llvm_err()?;

        // wait_loop: while (len==0 && !closed) wait
        builder.position_at_end(wait_loop);
        let len = builder
            .build_load(i64_type, len_p, "len")
            .or_llvm_err()?
            .into_int_value();
        let empty = builder
            .build_int_compare(IntPredicate::EQ, len, i64_type.const_zero(), "empty")
            .or_llvm_err()?;
        let closed = builder
            .build_load(i64_type, closed_p, "closed")
            .or_llvm_err()?
            .into_int_value();
        let not_closed = builder
            .build_int_compare(IntPredicate::EQ, closed, i64_type.const_zero(), "nc")
            .or_llvm_err()?;
        let need_wait = builder.build_and(empty, not_closed, "nw").or_llvm_err()?;
        builder
            .build_conditional_branch(need_wait, do_wait, check_empty_closed)
            .or_llvm_err()?;

        // do_wait
        builder.position_at_end(do_wait);
        builder
            .build_call(cond_wait, &[not_empty_p.into(), mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(wait_loop)
            .or_llvm_err()?;

        // check_empty_closed: if len==0 && closed → return empty
        builder.position_at_end(check_empty_closed);
        let len2 = builder
            .build_load(i64_type, len_p, "len2")
            .or_llvm_err()?
            .into_int_value();
        let empty2 = builder
            .build_int_compare(IntPredicate::EQ, len2, i64_type.const_zero(), "emp2")
            .or_llvm_err()?;
        let closed2 = builder
            .build_load(i64_type, closed_p, "cl2")
            .or_llvm_err()?
            .into_int_value();
        let is_closed2 = builder
            .build_int_compare(IntPredicate::NE, closed2, i64_type.const_zero(), "ic2")
            .or_llvm_err()?;
        let empty_and_closed = builder.build_and(empty2, is_closed2, "ec").or_llvm_err()?;
        builder
            .build_conditional_branch(empty_and_closed, ret_empty_closed, do_recv)
            .or_llvm_err()?;

        // do_recv: value = data[head], head = (head+1)%cap, len--
        builder.position_at_end(do_recv);
        let dp_i64 = builder
            .build_load(i64_type, data_p, "dp_i64")
            .or_llvm_err()?
            .into_int_value();
        let dp = builder
            .build_int_to_ptr(dp_i64, ptr_type, "dp")
            .or_llvm_err()?;
        let head = builder
            .build_load(i64_type, head_p, "head")
            .or_llvm_err()?
            .into_int_value();
        let head_off = builder
            .build_int_mul(head, i64_type.const_int(8, false), "hoff")
            .or_llvm_err()?;
        // SAFETY: GEP into the channel data ring buffer at slot[head]; head < cap, within the allocated buffer
        let slot = unsafe {
            builder
                .build_gep(i8_type, dp, &[head_off], "slot")
                .or_llvm_err()?
        };
        let val = builder
            .build_load(i64_type, slot, "val")
            .or_llvm_err()?
            .into_int_value();

        let cap = builder
            .build_load(i64_type, cap_p, "cap")
            .or_llvm_err()?
            .into_int_value();
        let head_inc = builder
            .build_int_add(head, i64_type.const_int(1, false), "hi")
            .or_llvm_err()?;
        let new_head = builder
            .build_int_unsigned_rem(head_inc, cap, "nh")
            .or_llvm_err()?;
        builder.build_store(head_p, new_head).or_llvm_err()?;

        let len3 = builder
            .build_load(i64_type, len_p, "len3")
            .or_llvm_err()?
            .into_int_value();
        let new_len = builder
            .build_int_sub(len3, i64_type.const_int(1, false), "nl")
            .or_llvm_err()?;
        builder.build_store(len_p, new_len).or_llvm_err()?;

        // Signal not_full, *ok_out = 1, unlock, return value
        builder
            .build_call(cond_signal, &[not_full_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_store(ok_out, i64_type.const_int(1, false))
            .or_llvm_err()?;
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder.build_return(Some(&val)).or_llvm_err()?;

        // ret_empty_closed: *ok_out = 0, unlock, return 0
        builder.position_at_end(ret_empty_closed);
        builder
            .build_store(ok_out, i64_type.const_zero())
            .or_llvm_err()?;
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;
        Ok(())
    }

    /// verum_chan_try_send(chan: i64, value: i64) -> i64
    /// Non-blocking send: lock, if full||closed return -1, else store, signal, return 0.
    fn emit_chan_try_send(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_chan_try_send",
            i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;
        let cond_signal = module
            .get_function("verum_cond_signal")
            .or_missing_fn("verum_cond_signal")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let do_send = ctx.append_basic_block(func, "do_send");
        let ret_fail = ctx.append_basic_block(func, "ret_fail");

        builder.position_at_end(entry);
        let chan_i64 = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let value = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let hdr = builder
            .build_int_to_ptr(chan_i64, ptr_type, "hdr")
            .or_llvm_err()?;

        let mtx_p = hdr;
        // SAFETY: GEP into the channel header at offset 4 (not_empty condvar)
        let not_empty_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(4, false)], "ne_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 16 (capacity)
        let cap_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(16, false)], "cap_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 24 (current length)
        let len_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(24, false)], "len_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 40 (tail index)
        let tail_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(40, false)], "tail_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 48 (closed flag)
        let closed_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(48, false)], "closed_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 56 (data ring buffer pointer)
        let data_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(56, false)], "data_p")
                .or_llvm_err()?
        };

        // Lock
        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;

        // Check full || closed
        let len = builder
            .build_load(i64_type, len_p, "len")
            .or_llvm_err()?
            .into_int_value();
        let cap = builder
            .build_load(i64_type, cap_p, "cap")
            .or_llvm_err()?
            .into_int_value();
        let full = builder
            .build_int_compare(IntPredicate::EQ, len, cap, "full")
            .or_llvm_err()?;
        let closed = builder
            .build_load(i64_type, closed_p, "closed")
            .or_llvm_err()?
            .into_int_value();
        let is_closed = builder
            .build_int_compare(IntPredicate::NE, closed, i64_type.const_zero(), "ic")
            .or_llvm_err()?;
        let cant_send = builder.build_or(full, is_closed, "cant").or_llvm_err()?;
        builder
            .build_conditional_branch(cant_send, ret_fail, do_send)
            .or_llvm_err()?;

        // do_send
        builder.position_at_end(do_send);
        let dp_i64 = builder
            .build_load(i64_type, data_p, "dp_i64")
            .or_llvm_err()?
            .into_int_value();
        let dp = builder
            .build_int_to_ptr(dp_i64, ptr_type, "dp")
            .or_llvm_err()?;
        let tail = builder
            .build_load(i64_type, tail_p, "tail")
            .or_llvm_err()?
            .into_int_value();
        let tail_off = builder
            .build_int_mul(tail, i64_type.const_int(8, false), "toff")
            .or_llvm_err()?;
        // SAFETY: GEP into the channel data ring buffer at slot[tail]; tail < cap, within the allocated buffer
        let slot = unsafe {
            builder
                .build_gep(i8_type, dp, &[tail_off], "slot")
                .or_llvm_err()?
        };
        builder.build_store(slot, value).or_llvm_err()?;

        let cap2 = builder
            .build_load(i64_type, cap_p, "cap2")
            .or_llvm_err()?
            .into_int_value();
        let tail_inc = builder
            .build_int_add(tail, i64_type.const_int(1, false), "ti")
            .or_llvm_err()?;
        let new_tail = builder
            .build_int_unsigned_rem(tail_inc, cap2, "nt")
            .or_llvm_err()?;
        builder.build_store(tail_p, new_tail).or_llvm_err()?;

        let len2 = builder
            .build_load(i64_type, len_p, "len2")
            .or_llvm_err()?
            .into_int_value();
        let new_len = builder
            .build_int_add(len2, i64_type.const_int(1, false), "nl")
            .or_llvm_err()?;
        builder.build_store(len_p, new_len).or_llvm_err()?;

        builder
            .build_call(cond_signal, &[not_empty_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;

        // ret_fail
        builder.position_at_end(ret_fail);
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;
        Ok(())
    }

    /// verum_chan_try_recv(chan: i64, ok_out: ptr) -> i64
    /// Non-blocking recv: lock, if empty → *ok=0, return 0, else read, signal, *ok=1.
    fn emit_chan_try_recv(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_chan_try_recv",
            i64_type.fn_type(&[i64_type.into(), ptr_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;
        let cond_signal = module
            .get_function("verum_cond_signal")
            .or_missing_fn("verum_cond_signal")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let do_recv = ctx.append_basic_block(func, "do_recv");
        let ret_empty = ctx.append_basic_block(func, "ret_empty");

        builder.position_at_end(entry);
        let chan_i64 = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let ok_out = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_pointer_value();
        let hdr = builder
            .build_int_to_ptr(chan_i64, ptr_type, "hdr")
            .or_llvm_err()?;

        let mtx_p = hdr;
        // SAFETY: GEP into the channel header at offset 8 (not_full condvar)
        let not_full_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(8, false)], "nf_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 16 (capacity)
        let cap_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(16, false)], "cap_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 24 (current length)
        let len_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(24, false)], "len_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 32 (head index)
        let head_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(32, false)], "head_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 56 (data ring buffer pointer)
        let data_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(56, false)], "data_p")
                .or_llvm_err()?
        };

        // Lock
        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        let len = builder
            .build_load(i64_type, len_p, "len")
            .or_llvm_err()?
            .into_int_value();
        let empty = builder
            .build_int_compare(IntPredicate::EQ, len, i64_type.const_zero(), "empty")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(empty, ret_empty, do_recv)
            .or_llvm_err()?;

        // do_recv
        builder.position_at_end(do_recv);
        let dp_i64 = builder
            .build_load(i64_type, data_p, "dp_i64")
            .or_llvm_err()?
            .into_int_value();
        let dp = builder
            .build_int_to_ptr(dp_i64, ptr_type, "dp")
            .or_llvm_err()?;
        let head = builder
            .build_load(i64_type, head_p, "head")
            .or_llvm_err()?
            .into_int_value();
        let head_off = builder
            .build_int_mul(head, i64_type.const_int(8, false), "hoff")
            .or_llvm_err()?;
        // SAFETY: GEP into the channel data ring buffer at slot[head]; head < cap, within the allocated buffer
        let slot = unsafe {
            builder
                .build_gep(i8_type, dp, &[head_off], "slot")
                .or_llvm_err()?
        };
        let val = builder
            .build_load(i64_type, slot, "val")
            .or_llvm_err()?
            .into_int_value();

        let cap = builder
            .build_load(i64_type, cap_p, "cap")
            .or_llvm_err()?
            .into_int_value();
        let head_inc = builder
            .build_int_add(head, i64_type.const_int(1, false), "hi")
            .or_llvm_err()?;
        let new_head = builder
            .build_int_unsigned_rem(head_inc, cap, "nh")
            .or_llvm_err()?;
        builder.build_store(head_p, new_head).or_llvm_err()?;

        let len2 = builder
            .build_load(i64_type, len_p, "len2")
            .or_llvm_err()?
            .into_int_value();
        let new_len = builder
            .build_int_sub(len2, i64_type.const_int(1, false), "nl")
            .or_llvm_err()?;
        builder.build_store(len_p, new_len).or_llvm_err()?;

        builder
            .build_call(cond_signal, &[not_full_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_store(ok_out, i64_type.const_int(1, false))
            .or_llvm_err()?;
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder.build_return(Some(&val)).or_llvm_err()?;

        // ret_empty
        builder.position_at_end(ret_empty);
        builder
            .build_store(ok_out, i64_type.const_zero())
            .or_llvm_err()?;
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;
        Ok(())
    }

    /// verum_chan_close(chan: i64) -> void
    fn emit_chan_close(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_chan_close",
            void_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;
        let cond_broadcast = module
            .get_function("verum_cond_broadcast")
            .or_missing_fn("verum_cond_broadcast")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let chan_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let hdr = builder
            .build_int_to_ptr(chan_i64, ptr_type, "hdr")
            .or_llvm_err()?;

        let mtx_p = hdr;
        // SAFETY: GEP into the channel header at offset 4 (not_empty condvar) for broadcast on close
        let not_empty_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(4, false)], "ne_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 8 (not_full condvar) for broadcast on close
        let not_full_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(8, false)], "nf_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 48 (closed flag) to set it to 1
        let closed_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(48, false)], "closed_p")
                .or_llvm_err()?
        };

        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_store(closed_p, i64_type.const_int(1, false))
            .or_llvm_err()?;
        builder
            .build_call(cond_broadcast, &[not_empty_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_call(cond_broadcast, &[not_full_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_chan_len(chan: i64) -> i64
    fn emit_chan_len(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_chan_len",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let chan_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let hdr = builder
            .build_int_to_ptr(chan_i64, ptr_type, "hdr")
            .or_llvm_err()?;

        let mtx_p = hdr;
        // SAFETY: GEP into the channel header at offset 24 (current length) for chan_len
        let len_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(24, false)], "len_p")
                .or_llvm_err()?
        };

        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        let len = builder
            .build_load(i64_type, len_p, "len")
            .or_llvm_err()?
            .into_int_value();
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder.build_return(Some(&len)).or_llvm_err()?;
        Ok(())
    }

    /// verum_chan_is_closed(chan: i64) -> i64
    /// Returns 1 if the channel has been closed, 0 otherwise.
    /// Reads the closed flag at offset 48 under the mutex —
    /// matches the lock discipline of `emit_chan_len` so a
    /// reader observing this flag has the same memory-ordering
    /// guarantees as a reader observing `len`.
    fn emit_chan_is_closed(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_chan_is_closed",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let chan_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let hdr = builder
            .build_int_to_ptr(chan_i64, ptr_type, "hdr")
            .or_llvm_err()?;

        let mtx_p = hdr;
        // SAFETY: GEP into the channel header at offset 48 (closed flag)
        let closed_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(48, false)], "closed_p")
                .or_llvm_err()?
        };

        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        let closed = builder
            .build_load(i64_type, closed_p, "closed")
            .or_llvm_err()?
            .into_int_value();
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder.build_return(Some(&closed)).or_llvm_err()?;
        Ok(())
    }

    /// verum_chan_is_empty(chan: i64) -> i64
    /// Returns 1 if `len == 0`, 0 otherwise.  Snapshot semantics:
    /// the answer was correct at the moment of the load; concurrent
    /// senders may push immediately after.
    fn emit_chan_is_empty(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_chan_is_empty",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let chan_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let hdr = builder
            .build_int_to_ptr(chan_i64, ptr_type, "hdr")
            .or_llvm_err()?;

        let mtx_p = hdr;
        // SAFETY: GEP into the channel header at offset 24 (current length)
        let len_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(24, false)], "len_p")
                .or_llvm_err()?
        };

        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        let len = builder
            .build_load(i64_type, len_p, "len")
            .or_llvm_err()?
            .into_int_value();
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        // is_empty = (len == 0) ? 1 : 0
        let zero = i64_type.const_int(0, false);
        let is_empty_bool = builder
            .build_int_compare(verum_llvm::IntPredicate::EQ, len, zero, "is_empty_bool")
            .or_llvm_err()?;
        let is_empty = builder
            .build_int_z_extend(is_empty_bool, i64_type, "is_empty")
            .or_llvm_err()?;
        builder.build_return(Some(&is_empty)).or_llvm_err()?;
        Ok(())
    }

    /// verum_chan_is_full(chan: i64) -> i64
    /// Returns 1 if `len >= capacity`, 0 otherwise.  Same snapshot
    /// semantics as `is_empty`: the answer was correct at the
    /// moment of the read; concurrent receivers may pop after.
    fn emit_chan_is_full(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_chan_is_full",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let chan_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let hdr = builder
            .build_int_to_ptr(chan_i64, ptr_type, "hdr")
            .or_llvm_err()?;

        let mtx_p = hdr;
        // SAFETY: GEP into the channel header at offset 16 (capacity)
        let cap_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(16, false)], "cap_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the channel header at offset 24 (current length)
        let len_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(24, false)], "len_p")
                .or_llvm_err()?
        };

        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        let cap = builder
            .build_load(i64_type, cap_p, "cap")
            .or_llvm_err()?
            .into_int_value();
        let len = builder
            .build_load(i64_type, len_p, "len")
            .or_llvm_err()?
            .into_int_value();
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        // is_full = (len >= cap) ? 1 : 0 — signed compare since
        // both fields are stored as i64 across the codebase.
        let is_full_bool = builder
            .build_int_compare(verum_llvm::IntPredicate::SGE, len, cap, "is_full_bool")
            .or_llvm_err()?;
        let is_full = builder
            .build_int_z_extend(is_full_bool, i64_type, "is_full")
            .or_llvm_err()?;
        builder.build_return(Some(&is_full)).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // Nursery + WaitGroup — full LLVM IR
    // ========================================================================
    //

    // Nursery layout (56 bytes):
    //  offset 0: threads_ptr (i64 — ptr to array of thread handles)
    //  offset 8: thread_count (i64)
    //  offset 16: max_tasks (i64)
    //  offset 24: timeout_ns (i64)
    //  offset 32: error_behavior(i64)
    //  offset 40: error_flag (i64 atomic)
    //  offset 48: error_value (i64)
    //

    // WaitGroup layout (32 bytes):
    //  offset 0: counter (i64)
    //  offset 8: mutex (4 bytes i32)
    //  offset 12: condvar (4 bytes i32)

    fn emit_nursery_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_sync_helpers_declared(module)?;
        self.emit_nursery_new(module)?;
        self.emit_nursery_spawn(module)?;
        self.emit_nursery_await_all(module)?;
        self.emit_nursery_set_timeout(module)?;
        self.emit_nursery_set_max_tasks(module)?;
        self.emit_nursery_set_error_behavior(module)?;
        self.emit_nursery_cancel(module)?;
        self.emit_nursery_get_error(module)?;
        self.emit_waitgroup_new(module)?;
        self.emit_waitgroup_add(module)?;
        self.emit_waitgroup_done(module)?;
        self.emit_waitgroup_wait(module)?;
        self.emit_waitgroup_destroy(module)?;
        Ok(())
    }

    /// verum_nursery_new(max: i64) -> i64
    /// Nursery struct layout (56 bytes):
    ///  0: handles_ptr (i64) — array of pool handles (i64 each)
    ///  8: count (i64) — current number of spawned tasks
    ///  16: max_tasks (i64) — 0 = unlimited
    ///  24: timeout_ms (i64) — 0 = no timeout
    ///  32: error_behavior (i64) — 0=cancel_all, 1=wait_all, 2=fail_fast
    ///  40: cancel_flag (i64) — set to 1 to cancel
    ///  48: mutex (i32) — protects count increment
    fn emit_nursery_new(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_nursery_new",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let max = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();

        // Alloc 56 bytes for nursery, zero-init
        let nurs_ptr = builder
            .build_call(alloc_fn, &[i64_type.const_int(56, false).into()], "nurs")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_memset(
                nurs_ptr,
                1,
                i8_type.const_zero(),
                i64_type.const_int(56, false),
            )
            .or_llvm_err()?;

        // Store max at offset 16
        // SAFETY: GEP into the 56-byte nursery struct at offset 16 (max_threads field)
        let max_p = unsafe {
            builder
                .build_gep(i8_type, nurs_ptr, &[i64_type.const_int(16, false)], "max_p")
                .or_llvm_err()?
        };
        builder.build_store(max_p, max).or_llvm_err()?;

        // Alloc handles array: use max if > 0, else default to 64 slots
        let default_sz = i64_type.const_int(64, false);
        let has_max = builder
            .build_int_compare(IntPredicate::SGT, max, i64_type.const_zero(), "hm")
            .or_llvm_err()?;
        let arr_sz: verum_llvm::values::IntValue = builder
            .build_select(has_max, max, default_sz, "asz")
            .or_llvm_err()?
            .into_int_value();
        let handles_sz = builder
            .build_int_mul(arr_sz, i64_type.const_int(8, false), "hsz")
            .or_llvm_err()?;
        let handles_ptr = builder
            .build_call(alloc_fn, &[handles_sz.into()], "hdl")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_memset(handles_ptr, 1, i8_type.const_zero(), handles_sz)
            .or_llvm_err()?;

        // Store handles_ptr as i64 at offset 0
        let hdl_i64 = builder
            .build_ptr_to_int(handles_ptr, i64_type, "hi64")
            .or_llvm_err()?;
        builder.build_store(nurs_ptr, hdl_i64).or_llvm_err()?;

        let result = builder
            .build_ptr_to_int(nurs_ptr, i64_type, "result")
            .or_llvm_err()?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_nursery_spawn(nursery: i64, func: i64, arg: i64) -> i64
    /// Returns 0 on success, -1 if max_tasks reached.
    /// Uses pool dispatch (not raw threads) and mutex-protects count increment.
    fn emit_nursery_spawn(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_nursery_spawn",
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let pool_global_submit = self.get_or_declare_fn(
            module,
            "verum_pool_global_submit",
            i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
        );
        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let check_max = ctx.append_basic_block(func, "check_max");
        let do_spawn = ctx.append_basic_block(func, "do_spawn");
        let ret_limit = ctx.append_basic_block(func, "ret_limit");

        builder.position_at_end(entry);

        let nurs_i64 = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let fn_ptr = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let arg = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();
        let nurs = builder
            .build_int_to_ptr(nurs_i64, ptr_type, "nurs")
            .or_llvm_err()?;

        // Field pointers in the 56-byte nursery struct: {handles_ptr:0, count:8, max:16, error:24, ..., mutex:48}
        // SAFETY: GEP into the nursery struct at offset 8 (spawn count)
        let cnt_p = unsafe {
            builder
                .build_gep(i8_type, nurs, &[i64_type.const_int(8, false)], "cnt_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the nursery struct at offset 16 (max_threads)
        let max_p = unsafe {
            builder
                .build_gep(i8_type, nurs, &[i64_type.const_int(16, false)], "max_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the nursery struct at offset 48 (mutex)
        let mtx_p = unsafe {
            builder
                .build_gep(i8_type, nurs, &[i64_type.const_int(48, false)], "mtx_p")
                .or_llvm_err()?
        };

        // Lock mutex (protects count read-modify-write)
        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(check_max)
            .or_llvm_err()?;

        // check_max: if max > 0 && count >= max → return -1
        builder.position_at_end(check_max);
        let max_val = builder
            .build_load(i64_type, max_p, "max")
            .or_llvm_err()?
            .into_int_value();
        let cnt = builder
            .build_load(i64_type, cnt_p, "cnt")
            .or_llvm_err()?
            .into_int_value();
        let has_limit = builder
            .build_int_compare(IntPredicate::SGT, max_val, i64_type.const_zero(), "hl")
            .or_llvm_err()?;
        let at_limit = builder
            .build_int_compare(IntPredicate::SGE, cnt, max_val, "al")
            .or_llvm_err()?;
        let blocked = builder
            .build_and(has_limit, at_limit, "blk")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(blocked, ret_limit, do_spawn)
            .or_llvm_err()?;

        // ret_limit: unlock and return -1
        builder.position_at_end(ret_limit);
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;

        // do_spawn: submit to pool, store handle, increment count
        builder.position_at_end(do_spawn);
        let handle = builder
            .build_call(pool_global_submit, &[fn_ptr.into(), arg.into()], "handle")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();

        // Store handle at handles[count]
        let hdl_arr_i64 = builder
            .build_load(i64_type, nurs, "hdl_i64")
            .or_llvm_err()?
            .into_int_value();
        let hdl_arr = builder
            .build_int_to_ptr(hdl_arr_i64, ptr_type, "hdl_arr")
            .or_llvm_err()?;
        let off = builder
            .build_int_mul(cnt, i64_type.const_int(8, false), "off")
            .or_llvm_err()?;
        // SAFETY: GEP into the nursery handles array at slot[count]; count < max (checked above), within allocated buffer
        let slot = unsafe {
            builder
                .build_gep(i8_type, hdl_arr, &[off], "slot")
                .or_llvm_err()?
        };
        builder.build_store(slot, handle).or_llvm_err()?;

        // Increment count
        let new_cnt = builder
            .build_int_add(cnt, i64_type.const_int(1, false), "nc")
            .or_llvm_err()?;
        builder.build_store(cnt_p, new_cnt).or_llvm_err()?;

        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;
        Ok(())
    }

    /// verum_nursery_await_all(nursery: i64) -> i64
    /// Awaits all spawned pool handles. Implements:
    ///  - Timeout enforcement (via clock_gettime + non-blocking check)
    ///  - Cancel flag checking (skip remaining on cancel)
    ///  - Error behavior policy (cancel_all=0, wait_all=1, fail_fast=2)
    /// Returns 0 on success, 1 on timeout, negative on error.
    fn emit_nursery_await_all(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let _i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_nursery_await_all",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let pool_await_fn = self.get_or_declare_fn(
            module,
            "verum_pool_await",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        // sched_yield + clock_gettime via Verum-ABI wrappers — single
        // typed boundary that closes the libc-on-Linux gap (see
        // `super::syscall_registry` for the no-libc rationale).
        // The wrappers internally branch Linux→inline-syscall vs
        // macOS→libSystem so this call site sees ONE FunctionValue
        // regardless of target.
        let _sched_yield_fn = self.emit_or_get_verum_sched_yield(module)?;
        let clock_gettime_fn = self.emit_or_get_verum_clock_gettime(module)?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let loop_hdr = ctx.append_basic_block(func, "loop_hdr");
        let check_cancel = ctx.append_basic_block(func, "check_cancel");
        let do_await = ctx.append_basic_block(func, "do_await");
        let check_timeout_bb = ctx.append_basic_block(func, "check_timeout");
        let timed_poll = ctx.append_basic_block(func, "timed_poll");
        let check_result = ctx.append_basic_block(func, "check_result");
        let next_iter = ctx.append_basic_block(func, "next_iter");
        let ret_ok = ctx.append_basic_block(func, "ret_ok");
        let ret_cancel = ctx.append_basic_block(func, "ret_cancel");
        let ret_timeout = ctx.append_basic_block(func, "ret_timeout");

        // entry: load nursery fields, record start time if timeout > 0
        builder.position_at_end(entry);
        let nurs_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let nurs = builder
            .build_int_to_ptr(nurs_i64, ptr_type, "nurs")
            .or_llvm_err()?;

        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let cnt_p = unsafe {
            builder
                .build_gep(i8_type, nurs, &[i64_type.const_int(8, false)], "cnt_p")
                .or_llvm_err()?
        };
        let cnt = builder
            .build_load(i64_type, cnt_p, "cnt")
            .or_llvm_err()?
            .into_int_value();
        let hdl_arr_i64 = builder
            .build_load(i64_type, nurs, "hdl_i64")
            .or_llvm_err()?
            .into_int_value();
        let hdl_arr = builder
            .build_int_to_ptr(hdl_arr_i64, ptr_type, "hdl_arr")
            .or_llvm_err()?;
        // SAFETY: GEP into the iterator/range struct at a fixed field offset; the struct layout is known at compile time
        let timeout_p = unsafe {
            builder
                .build_gep(i8_type, nurs, &[i64_type.const_int(24, false)], "to_p")
                .or_llvm_err()?
        };
        let timeout_ms = builder
            .build_load(i64_type, timeout_p, "to_ms")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let err_beh_p = unsafe {
            builder
                .build_gep(i8_type, nurs, &[i64_type.const_int(32, false)], "eb_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let cancel_p = unsafe {
            builder
                .build_gep(i8_type, nurs, &[i64_type.const_int(40, false)], "cf_p")
                .or_llvm_err()?
        };

        // Record start time for timeout
        let ts_alloca = builder
            .build_alloca(i64_type.array_type(2), "ts")
            .or_llvm_err()?;
        // CLOCK_MONOTONIC: macOS=6, Linux=1.  Target-aware per #70.
        let clock_id = if super::target_triple::target_is_linux(module) {
            i64_type.const_int(1, false)
        } else {
            i64_type.const_int(6, false)
        };
        builder
            .build_call(clock_gettime_fn, &[clock_id.into(), ts_alloca.into()], "")
            .or_llvm_err()?;
        let start_sec = builder
            .build_load(i64_type, ts_alloca, "ss")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: GEP into the stack-allocated timespec {sec, nsec} at slot 1 (nanoseconds)
        let start_ns_p = unsafe {
            builder
                .build_gep(i64_type, ts_alloca, &[i64_type.const_int(1, false)], "snp")
                .or_llvm_err()?
        };
        let start_ns = builder
            .build_load(i64_type, start_ns_p, "sn")
            .or_llvm_err()?
            .into_int_value();

        // Alloc error accumulator on stack
        let err_alloca = builder.build_alloca(i64_type, "err_acc").or_llvm_err()?;
        builder
            .build_store(err_alloca, i64_type.const_zero())
            .or_llvm_err()?;

        builder.build_unconditional_branch(loop_hdr).or_llvm_err()?;

        // loop_hdr: i < count?
        builder.position_at_end(loop_hdr);
        let i_phi = builder.build_phi(i64_type, "i").or_llvm_err()?;
        i_phi.add_incoming(&[(&i64_type.const_zero(), entry)]);
        let i_val = i_phi.as_basic_value().into_int_value();
        let cmp = builder
            .build_int_compare(IntPredicate::SLT, i_val, cnt, "cmp")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(cmp, check_cancel, ret_ok)
            .or_llvm_err()?;

        // check_cancel: if cancel_flag set, skip remaining
        builder.position_at_end(check_cancel);
        let cf = builder
            .build_load(i64_type, cancel_p, "cf")
            .or_llvm_err()?
            .into_int_value();
        let is_cancelled = builder
            .build_int_compare(IntPredicate::NE, cf, i64_type.const_zero(), "cancelled")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_cancelled, ret_cancel, do_await)
            .or_llvm_err()?;

        // do_await: check if timeout is set
        builder.position_at_end(do_await);
        let has_timeout = builder
            .build_int_compare(IntPredicate::SGT, timeout_ms, i64_type.const_zero(), "ht")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(has_timeout, check_timeout_bb, timed_poll)
            .or_llvm_err()?;

        // check_timeout: check elapsed time before blocking await
        builder.position_at_end(check_timeout_bb);
        let ts2 = builder
            .build_alloca(i64_type.array_type(2), "ts2")
            .or_llvm_err()?;
        builder
            .build_call(clock_gettime_fn, &[clock_id.into(), ts2.into()], "")
            .or_llvm_err()?;
        let now_sec = builder
            .build_load(i64_type, ts2, "ns")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let now_ns_p = unsafe {
            builder
                .build_gep(i64_type, ts2, &[i64_type.const_int(1, false)], "nnp")
                .or_llvm_err()?
        };
        let now_ns = builder
            .build_load(i64_type, now_ns_p, "nn")
            .or_llvm_err()?
            .into_int_value();
        // elapsed_ms = (now_sec - start_sec) * 1000 + (now_ns - start_ns) / 1_000_000
        let ds = builder
            .build_int_sub(now_sec, start_sec, "ds")
            .or_llvm_err()?;
        let ds_ms = builder
            .build_int_mul(ds, i64_type.const_int(1000, false), "dsms")
            .or_llvm_err()?;
        let dn = builder
            .build_int_sub(now_ns, start_ns, "dn")
            .or_llvm_err()?;
        let dn_ms = builder
            .build_int_signed_rem(dn, i64_type.const_int(1_000_000_000, false), "dnr")
            .or_llvm_err()?;
        let dn_ms_div = builder
            .build_int_signed_div(dn_ms, i64_type.const_int(1_000_000, false), "dnms")
            .or_llvm_err()?;
        let elapsed_ms = builder
            .build_int_add(ds_ms, dn_ms_div, "elapsed")
            .or_llvm_err()?;
        let timed_out = builder
            .build_int_compare(IntPredicate::SGE, elapsed_ms, timeout_ms, "tout")
            .or_llvm_err()?;
        // If timed out: set cancel_flag and return 1
        let timeout_cancel = ctx.append_basic_block(func, "timeout_cancel");
        builder
            .build_conditional_branch(timed_out, timeout_cancel, timed_poll)
            .or_llvm_err()?;

        builder.position_at_end(timeout_cancel);
        builder
            .build_store(cancel_p, i64_type.const_int(1, false))
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(ret_timeout)
            .or_llvm_err()?;

        // timed_poll: do a blocking pool_await (pool already uses adaptive spin+yield)
        builder.position_at_end(timed_poll);
        let off = builder
            .build_int_mul(i_val, i64_type.const_int(8, false), "off")
            .or_llvm_err()?;
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let slot = unsafe {
            builder
                .build_gep(i8_type, hdl_arr, &[off], "slot")
                .or_llvm_err()?
        };
        let handle = builder
            .build_load(i64_type, slot, "hdl")
            .or_llvm_err()?
            .into_int_value();
        let result = builder
            .build_call(pool_await_fn, &[handle.into()], "res")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder
            .build_unconditional_branch(check_result)
            .or_llvm_err()?;

        // check_result: apply error_behavior
        builder.position_at_end(check_result);
        let is_error = builder
            .build_int_compare(IntPredicate::SLT, result, i64_type.const_zero(), "is_err")
            .or_llvm_err()?;
        let error_path = ctx.append_basic_block(func, "error_path");
        builder
            .build_conditional_branch(is_error, error_path, next_iter)
            .or_llvm_err()?;

        // error_path: apply error behavior policy
        builder.position_at_end(error_path);
        let err_beh = builder
            .build_load(i64_type, err_beh_p, "eb")
            .or_llvm_err()?
            .into_int_value();
        // Accumulate error
        let cur_err = builder
            .build_load(i64_type, err_alloca, "ce")
            .or_llvm_err()?
            .into_int_value();
        let new_err = builder
            .build_int_add(cur_err, i64_type.const_int(1, false), "ne")
            .or_llvm_err()?;
        builder.build_store(err_alloca, new_err).or_llvm_err()?;
        // fail_fast (2): return immediately
        let is_fail_fast = builder
            .build_int_compare(
                IntPredicate::EQ,
                err_beh,
                i64_type.const_int(2, false),
                "ff",
            )
            .or_llvm_err()?;
        let cancel_all_bb = ctx.append_basic_block(func, "cancel_all_check");
        let ret_err_bb = ctx.append_basic_block(func, "ret_err");
        builder
            .build_conditional_branch(is_fail_fast, ret_err_bb, cancel_all_bb)
            .or_llvm_err()?;

        // cancel_all (0): set cancel_flag, then continue to next_iter (will check cancel on next loop)
        builder.position_at_end(cancel_all_bb);
        let is_cancel_all = builder
            .build_int_compare(IntPredicate::EQ, err_beh, i64_type.const_zero(), "ca")
            .or_llvm_err()?;
        let do_cancel_bb = ctx.append_basic_block(func, "do_cancel");
        builder
            .build_conditional_branch(is_cancel_all, do_cancel_bb, next_iter)
            .or_llvm_err()?;

        builder.position_at_end(do_cancel_bb);
        builder
            .build_store(cancel_p, i64_type.const_int(1, false))
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(next_iter)
            .or_llvm_err()?;

        // ret_err: fail_fast return
        builder.position_at_end(ret_err_bb);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;

        // next_iter: i++, loop back
        builder.position_at_end(next_iter);
        let ni = builder
            .build_int_add(i_val, i64_type.const_int(1, false), "ni")
            .or_llvm_err()?;
        i_phi.add_incoming(&[(&ni, next_iter)]);
        builder.build_unconditional_branch(loop_hdr).or_llvm_err()?;

        // ret_ok: check accumulated errors
        builder.position_at_end(ret_ok);
        let final_err = builder
            .build_load(i64_type, err_alloca, "fe")
            .or_llvm_err()?
            .into_int_value();
        let has_err = builder
            .build_int_compare(IntPredicate::SGT, final_err, i64_type.const_zero(), "he")
            .or_llvm_err()?;
        let neg_err = builder.build_int_neg(final_err, "neg_err").or_llvm_err()?;
        let ret_val: verum_llvm::values::IntValue = builder
            .build_select(has_err, neg_err, i64_type.const_zero(), "rv")
            .or_llvm_err()?
            .into_int_value();
        builder.build_return(Some(&ret_val)).or_llvm_err()?;

        // ret_cancel
        builder.position_at_end(ret_cancel);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;

        // ret_timeout
        builder.position_at_end(ret_timeout);
        builder
            .build_return(Some(&i64_type.const_int(1, false)))
            .or_llvm_err()?;
        Ok(())
    }

    /// verum_nursery_set_timeout(n: i64, t: i64)
    fn emit_nursery_set_timeout(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_nursery_set_timeout",
            void_type.fn_type(&[i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let n = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let t = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let nurs = builder
            .build_int_to_ptr(n, ptr_type, "nurs")
            .or_llvm_err()?;
        // SAFETY: GEP into the nursery struct at offset 24 (timeout_ms field)
        let p = unsafe {
            builder
                .build_gep(i8_type, nurs, &[i64_type.const_int(24, false)], "p")
                .or_llvm_err()?
        };
        builder.build_store(p, t).or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_nursery_set_max_tasks(n: i64, m: i64)
    fn emit_nursery_set_max_tasks(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_nursery_set_max_tasks",
            void_type.fn_type(&[i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let n = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let m = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let nurs = builder
            .build_int_to_ptr(n, ptr_type, "nurs")
            .or_llvm_err()?;
        // SAFETY: GEP into the nursery struct at offset 16 (max_tasks field)
        let p = unsafe {
            builder
                .build_gep(i8_type, nurs, &[i64_type.const_int(16, false)], "p")
                .or_llvm_err()?
        };
        builder.build_store(p, m).or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_nursery_set_error_behavior(n: i64, b: i64)
    fn emit_nursery_set_error_behavior(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_nursery_set_error_behavior",
            void_type.fn_type(&[i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let n = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let b = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let nurs = builder
            .build_int_to_ptr(n, ptr_type, "nurs")
            .or_llvm_err()?;
        // SAFETY: GEP into the nursery struct at offset 32 (error_behavior field)
        let p = unsafe {
            builder
                .build_gep(i8_type, nurs, &[i64_type.const_int(32, false)], "p")
                .or_llvm_err()?
        };
        builder.build_store(p, b).or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_nursery_cancel(n: i64)
    fn emit_nursery_cancel(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_nursery_cancel",
            void_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let n = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let nurs = builder
            .build_int_to_ptr(n, ptr_type, "nurs")
            .or_llvm_err()?;
        // SAFETY: GEP into the nursery struct at offset 40 (cancel_flag) to set it to 1
        let p = unsafe {
            builder
                .build_gep(i8_type, nurs, &[i64_type.const_int(40, false)], "p")
                .or_llvm_err()?
        };
        builder
            .build_store(p, i64_type.const_int(1, false))
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_nursery_get_error(n: i64) -> i64
    fn emit_nursery_get_error(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_nursery_get_error",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let n = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let nurs = builder
            .build_int_to_ptr(n, ptr_type, "nurs")
            .or_llvm_err()?;
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let p = unsafe {
            builder
                .build_gep(i8_type, nurs, &[i64_type.const_int(40, false)], "p")
                .or_llvm_err()?
        };
        let v = builder
            .build_load(i64_type, p, "v")
            .or_llvm_err()?
            .into_int_value();
        builder.build_return(Some(&v)).or_llvm_err()?;
        Ok(())
    }

    /// verum_waitgroup_new() -> i64
    fn emit_waitgroup_new(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func =
            self.get_or_declare_fn(module, "verum_waitgroup_new", i64_type.fn_type(&[], false));
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        // Alloc 32 bytes, zero-init (counter=0, mutex=0, condvar=0)
        let wg_ptr = builder
            .build_call(alloc_fn, &[i64_type.const_int(32, false).into()], "wg")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_memset(
                wg_ptr,
                1,
                i8_type.const_zero(),
                i64_type.const_int(32, false),
            )
            .or_llvm_err()?;

        let result = builder
            .build_ptr_to_int(wg_ptr, i64_type, "result")
            .or_llvm_err()?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_waitgroup_add(wg: i64, delta: i64)
    fn emit_waitgroup_add(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_waitgroup_add",
            void_type.fn_type(&[i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let wg_i64 = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let delta = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let wg = builder
            .build_int_to_ptr(wg_i64, ptr_type, "wg")
            .or_llvm_err()?;

        // Lock mutex at offset 8
        // SAFETY: GEP into the coverage counters global array; the function index is assigned at compile time and within the array bounds
        let mtx_p = unsafe {
            builder
                .build_gep(i8_type, wg, &[i64_type.const_int(8, false)], "mtx_p")
                .or_llvm_err()?
        };
        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;

        // counter += delta
        let cnt = builder
            .build_load(i64_type, wg, "cnt")
            .or_llvm_err()?
            .into_int_value();
        let new_cnt = builder.build_int_add(cnt, delta, "nc").or_llvm_err()?;
        builder.build_store(wg, new_cnt).or_llvm_err()?;

        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_waitgroup_done(wg: i64)
    fn emit_waitgroup_done(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_waitgroup_done",
            void_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;
        let cond_broadcast = module
            .get_function("verum_cond_broadcast")
            .or_missing_fn("verum_cond_broadcast")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let bcast = ctx.append_basic_block(func, "bcast");
        let done = ctx.append_basic_block(func, "done");

        builder.position_at_end(entry);
        let wg_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let wg = builder
            .build_int_to_ptr(wg_i64, ptr_type, "wg")
            .or_llvm_err()?;

        // SAFETY: GEP into the coverage counters global array; the function index is assigned at compile time and within the array bounds
        let mtx_p = unsafe {
            builder
                .build_gep(i8_type, wg, &[i64_type.const_int(8, false)], "mtx_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the coverage counters global array; the function index is assigned at compile time and within the array bounds
        let cv_p = unsafe {
            builder
                .build_gep(i8_type, wg, &[i64_type.const_int(12, false)], "cv_p")
                .or_llvm_err()?
        };

        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;

        // counter -= 1
        let cnt = builder
            .build_load(i64_type, wg, "cnt")
            .or_llvm_err()?
            .into_int_value();
        let new_cnt = builder
            .build_int_sub(cnt, i64_type.const_int(1, false), "nc")
            .or_llvm_err()?;
        builder.build_store(wg, new_cnt).or_llvm_err()?;

        // If counter == 0, broadcast
        let is_zero = builder
            .build_int_compare(IntPredicate::EQ, new_cnt, i64_type.const_zero(), "iz")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_zero, bcast, done)
            .or_llvm_err()?;

        builder.position_at_end(bcast);
        builder
            .build_call(cond_broadcast, &[cv_p.into()], "")
            .or_llvm_err()?;
        builder.build_unconditional_branch(done).or_llvm_err()?;

        builder.position_at_end(done);
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_waitgroup_wait(wg: i64)
    fn emit_waitgroup_wait(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_waitgroup_wait",
            void_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;
        let cond_wait = module
            .get_function("verum_cond_wait")
            .or_missing_fn("verum_cond_wait")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let wait_loop = ctx.append_basic_block(func, "wait_loop");
        let do_wait = ctx.append_basic_block(func, "do_wait");
        let done = ctx.append_basic_block(func, "done");

        builder.position_at_end(entry);
        let wg_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let wg = builder
            .build_int_to_ptr(wg_i64, ptr_type, "wg")
            .or_llvm_err()?;

        // SAFETY: GEP into the coverage counters global array; the function index is assigned at compile time and within the array bounds
        let mtx_p = unsafe {
            builder
                .build_gep(i8_type, wg, &[i64_type.const_int(8, false)], "mtx_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the coverage counters global array; the function index is assigned at compile time and within the array bounds
        let cv_p = unsafe {
            builder
                .build_gep(i8_type, wg, &[i64_type.const_int(12, false)], "cv_p")
                .or_llvm_err()?
        };

        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(wait_loop)
            .or_llvm_err()?;

        // wait_loop: while counter > 0, cond_wait
        builder.position_at_end(wait_loop);
        let cnt = builder
            .build_load(i64_type, wg, "cnt")
            .or_llvm_err()?
            .into_int_value();
        let gt = builder
            .build_int_compare(IntPredicate::SGT, cnt, i64_type.const_zero(), "gt")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(gt, do_wait, done)
            .or_llvm_err()?;

        builder.position_at_end(do_wait);
        builder
            .build_call(cond_wait, &[cv_p.into(), mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(wait_loop)
            .or_llvm_err()?;

        builder.position_at_end(done);
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_waitgroup_destroy(wg: i64)
    fn emit_waitgroup_destroy(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_waitgroup_destroy",
            void_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let dealloc_fn = self.get_or_declare_fn(
            module,
            "verum_dealloc",
            void_type.fn_type(&[ptr_type.into(), i64_type.into()], false),
        );
        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let wg_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let wg = builder
            .build_int_to_ptr(wg_i64, ptr_type, "wg")
            .or_llvm_err()?;
        builder
            .build_call(
                dealloc_fn,
                &[wg.into(), i64_type.const_int(32, false).into()],
                "",
            )
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // Select — spin-poll over channels
    // ========================================================================

    fn emit_select_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_sync_helpers_declared(module)?;
        self.emit_select_channels(module)?;
        Ok(())
    }

    /// verum_select_channels(ptrs: ptr, n: i64, timeout: i64) -> i64
    /// Adaptive poll: spin 32 rounds fast, then sched_yield() between rounds.
    /// Checks each channel's len > 0 via lock/load/unlock. Returns first ready index.
    /// Returns -1 on timeout (timeout=0 means infinite).
    fn emit_select_channels(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let _i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let _void_type = ctx.void_type();
        let func = self.get_or_declare_fn(
            module,
            "verum_select_channels",
            i64_type.fn_type(&[ptr_type.into(), i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        // sched_yield + clock_gettime via Verum-ABI wrappers — see
        // `super::syscall_registry` for the no-libc-on-Linux rationale.
        let sched_yield_fn = self.emit_or_get_verum_sched_yield(module)?;
        let clock_gettime_fn = self.emit_or_get_verum_clock_gettime(module)?;
        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let poll_loop = ctx.append_basic_block(func, "poll_loop");
        let check_chan = ctx.append_basic_block(func, "check_chan");
        let chan_ready = ctx.append_basic_block(func, "chan_ready");
        let chan_next = ctx.append_basic_block(func, "chan_next");
        let poll_yield = ctx.append_basic_block(func, "poll_yield");
        let check_timeout = ctx.append_basic_block(func, "check_timeout");
        let ret_timeout = ctx.append_basic_block(func, "ret_timeout");

        builder.position_at_end(entry);
        let ptrs = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let n = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let timeout = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();

        // Record start time for timeout
        let ts_alloca = builder
            .build_alloca(i64_type.array_type(2), "ts")
            .or_llvm_err()?;
        builder
            .build_call(
                clock_gettime_fn,
                &[i64_type.const_zero().into(), ts_alloca.into()],
                "",
            )
            .or_llvm_err()?;
        let start_sec_p = ts_alloca;
        let start_sec = builder
            .build_load(i64_type, start_sec_p, "ss")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let start_ns_p = unsafe {
            builder
                .build_gep(i64_type, ts_alloca, &[i64_type.const_int(1, false)], "snp")
                .or_llvm_err()?
        };
        let start_ns = builder
            .build_load(i64_type, start_ns_p, "sn")
            .or_llvm_err()?
            .into_int_value();

        builder
            .build_unconditional_branch(poll_loop)
            .or_llvm_err()?;

        // poll_loop: scan all channels, track round count
        builder.position_at_end(poll_loop);
        let round_phi = builder.build_phi(i64_type, "round").or_llvm_err()?;
        round_phi.add_incoming(&[(&i64_type.const_zero(), entry)]);
        let round = round_phi.as_basic_value().into_int_value();
        builder
            .build_unconditional_branch(check_chan)
            .or_llvm_err()?;

        // check_chan: i < n?
        builder.position_at_end(check_chan);
        let i_phi = builder.build_phi(i64_type, "i").or_llvm_err()?;
        i_phi.add_incoming(&[(&i64_type.const_zero(), poll_loop)]);
        let i = i_phi.as_basic_value().into_int_value();
        let cmp = builder
            .build_int_compare(IntPredicate::SLT, i, n, "cmp")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(cmp, chan_next, poll_yield)
            .or_llvm_err()?;

        // chan_next: load channel ptr, lock, check len, unlock
        builder.position_at_end(chan_next);
        let off = builder
            .build_int_mul(i, i64_type.const_int(8, false), "off")
            .or_llvm_err()?;
        // SAFETY: GEP into the channel header at a fixed offset; the channel object layout is defined by emit_channels_ir
        let slot = unsafe {
            builder
                .build_gep(i8_type, ptrs, &[off], "slot")
                .or_llvm_err()?
        };
        let chan_i64 = builder
            .build_load(i64_type, slot, "chan_i64")
            .or_llvm_err()?
            .into_int_value();
        let hdr = builder
            .build_int_to_ptr(chan_i64, ptr_type, "hdr")
            .or_llvm_err()?;

        let mtx_p = hdr;
        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        // SAFETY: GEP into the channel header at a fixed offset; the channel object layout is defined by emit_channels_ir
        let len_p = unsafe {
            builder
                .build_gep(i8_type, hdr, &[i64_type.const_int(24, false)], "len_p")
                .or_llvm_err()?
        };
        let len = builder
            .build_load(i64_type, len_p, "len")
            .or_llvm_err()?
            .into_int_value();
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;

        let has_data = builder
            .build_int_compare(IntPredicate::SGT, len, i64_type.const_zero(), "has")
            .or_llvm_err()?;
        let ni = builder
            .build_int_add(i, i64_type.const_int(1, false), "ni")
            .or_llvm_err()?;
        i_phi.add_incoming(&[(&ni, chan_next)]);
        builder
            .build_conditional_branch(has_data, chan_ready, check_chan)
            .or_llvm_err()?;

        // chan_ready: return index i
        builder.position_at_end(chan_ready);
        builder.build_return(Some(&i)).or_llvm_err()?;

        // poll_yield: after spinning 32 rounds, start yielding CPU
        builder.position_at_end(poll_yield);
        let round_next = builder
            .build_int_add(round, i64_type.const_int(1, false), "rn")
            .or_llvm_err()?;
        let past_spin = builder
            .build_int_compare(
                IntPredicate::SGE,
                round,
                i64_type.const_int(32, false),
                "ps",
            )
            .or_llvm_err()?;
        let yield_bb = ctx.append_basic_block(func, "do_yield");
        builder
            .build_conditional_branch(past_spin, yield_bb, check_timeout)
            .or_llvm_err()?;

        builder.position_at_end(yield_bb);
        builder.build_call(sched_yield_fn, &[], "").or_llvm_err()?;
        builder
            .build_unconditional_branch(check_timeout)
            .or_llvm_err()?;

        // check_timeout: if timeout > 0, measure elapsed time
        builder.position_at_end(check_timeout);
        let has_timeout = builder
            .build_int_compare(IntPredicate::SGT, timeout, i64_type.const_zero(), "ht")
            .or_llvm_err()?;
        let timeout_check_bb = ctx.append_basic_block(func, "timeout_check");
        let continue_bb = ctx.append_basic_block(func, "continue");
        builder
            .build_conditional_branch(has_timeout, timeout_check_bb, continue_bb)
            .or_llvm_err()?;

        // timeout_check: read clock, compute elapsed ns, compare
        builder.position_at_end(timeout_check_bb);
        let ts2 = builder
            .build_alloca(i64_type.array_type(2), "ts2")
            .or_llvm_err()?;
        builder
            .build_call(
                clock_gettime_fn,
                &[i64_type.const_zero().into(), ts2.into()],
                "",
            )
            .or_llvm_err()?;
        let now_sec = builder
            .build_load(i64_type, ts2, "ns")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let now_ns_p = unsafe {
            builder
                .build_gep(i64_type, ts2, &[i64_type.const_int(1, false)], "nnp")
                .or_llvm_err()?
        };
        let now_ns = builder
            .build_load(i64_type, now_ns_p, "nn")
            .or_llvm_err()?
            .into_int_value();
        // elapsed = (now_sec - start_sec) * 1_000_000_000 + (now_ns - start_ns)
        let dsec = builder
            .build_int_sub(now_sec, start_sec, "ds")
            .or_llvm_err()?;
        let dns = builder
            .build_int_sub(now_ns, start_ns, "dn")
            .or_llvm_err()?;
        let billion = i64_type.const_int(1_000_000_000, false);
        let sec_ns = builder.build_int_mul(dsec, billion, "sns").or_llvm_err()?;
        let elapsed_ns = builder.build_int_add(sec_ns, dns, "ens").or_llvm_err()?;
        let exceeded = builder
            .build_int_compare(IntPredicate::SGE, elapsed_ns, timeout, "exc")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(exceeded, ret_timeout, continue_bb)
            .or_llvm_err()?;

        // continue: loop back
        builder.position_at_end(continue_bb);
        round_phi.add_incoming(&[(&round_next, continue_bb)]);
        builder
            .build_unconditional_branch(poll_loop)
            .or_llvm_err()?;

        // ret_timeout: return -1
        builder.position_at_end(ret_timeout);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // I/O Engine — kqueue-based (macOS)
    // ========================================================================

    fn emit_io_engine_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.emit_io_engine_new(module)?;
        self.emit_io_submit(module)?;
        self.emit_io_poll(module)?;
        self.emit_io_remove(module)?;
        self.emit_io_modify(module)?;
        self.emit_io_engine_destroy(module)?;
        self.emit_io_engine_fd(module)?;
        self.emit_io_submit_both(module)?;
        Ok(())
    }

    /// Ensure kqueue/kevent syscalls are declared — registry-canonical
    /// spellings (`syscall_registry::POSIX_SYSCALLS`); the local
    /// hand-declares this replaced were one of the two owners in the
    /// kqueue dual-declaration (the other is the libsystem.vr extern).
    fn ensure_kqueue_declared(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        if !target_is_linux(module) {
            for name in ["kqueue", "kevent"] {
                super::syscall_registry::get_or_declare(module, self.context, name)?;
            }
        }
        Ok(())
    }

    /// verum_io_engine_new(cap: i64) -> i64
    /// Call epoll_create1 (Linux direct syscall) or kqueue() (Darwin), alloc 8 bytes, store fd.
    fn emit_io_engine_new(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        self.ensure_kqueue_declared(module)?;
        let func = self.get_or_declare_fn(
            module,
            "verum_io_engine_new",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let kq_fd = if target_is_linux(module) {
            let sys_epoll_create1: u64 = if target_is_aarch64(module) { 20 } else { 291 };
            self.emit_linux_syscall(
                &builder,
                module,
                sys_epoll_create1,
                &[i64_type.const_int(0x80000, false)], // EPOLL_CLOEXEC
            )?
        } else {
            let kqueue_fn = module.get_function("kqueue").or_missing_fn("kqueue")?;
            self.call_native_i64(&builder, kqueue_fn, &[], "kq")?
        };

        // Alloc 8 bytes for struct
        let eng_ptr = builder
            .build_call(alloc_fn, &[i64_type.const_int(8, false).into()], "eng")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_memset(
                eng_ptr,
                1,
                i8_type.const_zero(),
                i64_type.const_int(8, false),
            )
            .or_llvm_err()?;

        // Store kqueue fd at offset 0
        builder.build_store(eng_ptr, kq_fd).or_llvm_err()?;

        let result = builder
            .build_ptr_to_int(eng_ptr, i64_type, "result")
            .or_llvm_err()?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// Helper: build a kevent struct on the stack with given params.
    /// kevent on macOS arm64: { i64 ident, i16 filter, u16 flags, u32 fflags, i64 data, ptr udata } = 32 bytes
    /// Returns pointer to the stack-allocated kevent.
    #[allow(dead_code)] // parked, T0310
    fn build_kevent_on_stack<'a>(
        &self,
        builder: &verum_llvm::builder::Builder<'ctx>,
        fd: verum_llvm::values::IntValue<'ctx>,
        filter: i64,
        flags: i64,
    ) -> super::error::Result<verum_llvm::values::PointerValue<'ctx>> {
        let ctx = self.context;
        let i8_type = ctx.i8_type();
        let i16_type = ctx.i16_type();
        let i64_type = ctx.i64_type();

        let kev = builder
            .build_alloca(i8_type.array_type(32), "kev")
            .or_llvm_err()?;
        builder
            .build_memset(kev, 1, i8_type.const_zero(), i64_type.const_int(32, false))
            .or_llvm_err()?;

        // offset 0: ident (i64) = fd
        builder.build_store(kev, fd).or_llvm_err()?;

        // offset 8: filter (i16)
        // SAFETY: GEP into the stack-allocated 32-byte kevent struct at byte 8 (filter field)
        let filter_p = unsafe {
            builder
                .build_gep(i8_type, kev, &[i64_type.const_int(8, false)], "filt_p")
                .or_llvm_err()?
        };
        let filter_val = i16_type.const_int(filter as u64, true);
        builder.build_store(filter_p, filter_val).or_llvm_err()?;

        // offset 10: flags (u16)
        // SAFETY: GEP into the stack-allocated 32-byte kevent struct at byte 10 (flags field)
        let flags_p = unsafe {
            builder
                .build_gep(i8_type, kev, &[i64_type.const_int(10, false)], "flags_p")
                .or_llvm_err()?
        };
        let flags_val = i16_type.const_int(flags as u64, false);
        builder.build_store(flags_p, flags_val).or_llvm_err()?;

        // fflags (offset 12), data (offset 16), udata (offset 24) left as zero
        Ok(kev)
    }

    /// verum_io_submit(engine: i64, fd: i64, events: i64) -> i64
    /// Build kevent with EV_ADD|EV_ENABLE, filter based on events (1=READ, 2=WRITE).
    fn emit_io_submit(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        self.ensure_kqueue_declared(module)?;
        let func = self.get_or_declare_fn(
            module,
            "verum_io_submit",
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        if target_is_linux(module) {
            let i32_type = ctx.i32_type();
            let builder = ctx.create_builder();
            let entry = ctx.append_basic_block(func, "entry");
            let try_mod = ctx.append_basic_block(func, "try_mod");
            let done = ctx.append_basic_block(func, "done");
            builder.position_at_end(entry);
            let engine = func.get_nth_param(0).or_internal("missing param 0")?.into_int_value();
            let fd = func.get_nth_param(1).or_internal("missing param 1")?.into_int_value();
            let events = func.get_nth_param(2).or_internal("missing param 2")?.into_int_value();
            let eng_ptr = builder.build_int_to_ptr(engine, ptr_type, "eng_ptr").or_llvm_err()?;
            let ep_fd = builder.build_load(i64_type, eng_ptr, "ep_fd").or_llvm_err()?.into_int_value();
            let is_write = builder.build_int_compare(
                IntPredicate::NE,
                builder.build_and(events, i64_type.const_int(2, false), "iw").or_llvm_err()?,
                i64_type.const_zero(),
                "wf",
            ).or_llvm_err()?;
            let ev_mask = builder.build_select(
                is_write,
                i32_type.const_int(4, false), // EPOLLOUT
                i32_type.const_int(1, false), // EPOLLIN
                "ev_mask",
            ).or_llvm_err()?.into_int_value();
            let ev = builder.build_alloca(i8_type.array_type(16), "ev").or_llvm_err()?;
            builder.build_memset(ev, 1, i8_type.const_zero(), i64_type.const_int(16, false)).or_llvm_err()?;
            builder.build_store(ev, ev_mask).or_llvm_err()?;
            let data_off: u64 = if target_is_aarch64(module) { 8 } else { 4 };
            // SAFETY: struct epoll_event data field is at offset 4 on x86_64 (packed) and 8 on aarch64.
            let data_p = unsafe { builder.build_gep(i8_type, ev, &[i64_type.const_int(data_off, false)], "dp").or_llvm_err()? };
            builder.build_store(data_p, fd).or_llvm_err()?;
            let ev_i64 = builder.build_ptr_to_int(ev, i64_type, "ev_i64").or_llvm_err()?;
            let sys_epoll_ctl: u64 = if target_is_aarch64(module) { 21 } else { 233 };
            let r_add = self.emit_linux_syscall(
                &builder,
                module,
                sys_epoll_ctl,
                &[ep_fd, i64_type.const_int(1, false), fd, ev_i64], // EPOLL_CTL_ADD = 1
            )?;
            let is_eexist = builder.build_int_compare(
                IntPredicate::EQ,
                r_add,
                i64_type.const_int((-17i64) as u64, false),
                "is_eexist",
            ).or_llvm_err()?;
            builder.build_conditional_branch(is_eexist, try_mod, done).or_llvm_err()?;

            builder.position_at_end(try_mod);
            let r_mod = self.emit_linux_syscall(
                &builder,
                module,
                sys_epoll_ctl,
                &[ep_fd, i64_type.const_int(3, false), fd, ev_i64], // EPOLL_CTL_MOD = 3
            )?;
            builder.build_unconditional_branch(done).or_llvm_err()?;

            builder.position_at_end(done);
            let phi = builder.build_phi(i64_type, "r_raw").or_llvm_err()?;
            phi.add_incoming(&[(&r_add, entry), (&r_mod, try_mod)]);
            let ok = builder.build_int_compare(
                IntPredicate::SGE,
                phi.as_basic_value().into_int_value(),
                i64_type.const_zero(),
                "ok",
            ).or_llvm_err()?;
            let res = builder.build_select(ok, i64_type.const_zero(), i64_type.const_all_ones(), "res").or_llvm_err()?;
            builder.build_return(Some(&res)).or_llvm_err()?;
            return Ok(());
        }

        let kevent_fn = module.get_function("kevent").or_missing_fn("kevent")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let do_read = ctx.append_basic_block(func, "do_read");
        let do_write = ctx.append_basic_block(func, "do_write");

        builder.position_at_end(entry);
        let engine = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let fd = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let events = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();

        // Load kqueue fd from engine struct offset 0
        let eng_ptr = builder
            .build_int_to_ptr(engine, ptr_type, "eng_ptr")
            .or_llvm_err()?;
        let kq_fd = builder
            .build_load(i64_type, eng_ptr, "kq_fd")
            .or_llvm_err()?
            .into_int_value();

        // Check if events & 2 (WRITE) — otherwise default to READ
        let is_write = builder
            .build_and(events, i64_type.const_int(2, false), "is_w")
            .or_llvm_err()?;
        let is_write_flag = builder
            .build_int_compare(IntPredicate::NE, is_write, i64_type.const_zero(), "wf")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_write_flag, do_write, do_read)
            .or_llvm_err()?;

        // do_read: EVFILT_READ=-1, EV_ADD|EV_ENABLE=5
        builder.position_at_end(do_read);
        let i16_type = ctx.i16_type();
        let kev_r = builder
            .build_alloca(i8_type.array_type(32), "kev_r")
            .or_llvm_err()?;
        builder
            .build_memset(
                kev_r,
                1,
                i8_type.const_zero(),
                i64_type.const_int(32, false),
            )
            .or_llvm_err()?;
        builder.build_store(kev_r, fd).or_llvm_err()?;
        // SAFETY: GEP into the 32-byte kevent struct at byte 8 (filter field) for EVFILT_READ registration
        let filt_p_r = unsafe {
            builder
                .build_gep(i8_type, kev_r, &[i64_type.const_int(8, false)], "fp_r")
                .or_llvm_err()?
        };
        builder
            .build_store(filt_p_r, i16_type.const_int((-1i16 as u16) as u64, false))
            .or_llvm_err()?; // EVFILT_READ = -1
        // SAFETY: GEP into the 32-byte kevent struct at byte 10 (flags field) for EV_ADD|EV_ENABLE
        let flags_p_r = unsafe {
            builder
                .build_gep(i8_type, kev_r, &[i64_type.const_int(10, false)], "flp_r")
                .or_llvm_err()?
        };
        builder
            .build_store(flags_p_r, i16_type.const_int(5, false))
            .or_llvm_err()?; // EV_ADD(1)|EV_ENABLE(4)
        let ret_r = self.call_native_i64(
            &builder,
            kevent_fn,
                &[
                    kq_fd.into(),
                    kev_r.into(),
                    i64_type.const_int(1, false).into(),
                    ptr_type.const_null().into(),
                    i64_type.const_zero().into(),
                    ptr_type.const_null().into(),
                ],
            "ret_r",
            )?;
        // Return 0 on success, -1 on failure
        let ok_r = builder
            .build_int_compare(IntPredicate::SGE, ret_r, i64_type.const_zero(), "ok_r")
            .or_llvm_err()?;
        let res_r = builder
            .build_select(
                ok_r,
                i64_type.const_zero(),
                i64_type.const_all_ones(),
                "res_r",
            )
            .or_llvm_err()?;
        builder.build_return(Some(&res_r)).or_llvm_err()?;

        // do_write: EVFILT_WRITE=-2, EV_ADD|EV_ENABLE=5
        builder.position_at_end(do_write);
        let kev_w = builder
            .build_alloca(i8_type.array_type(32), "kev_w")
            .or_llvm_err()?;
        builder
            .build_memset(
                kev_w,
                1,
                i8_type.const_zero(),
                i64_type.const_int(32, false),
            )
            .or_llvm_err()?;
        builder.build_store(kev_w, fd).or_llvm_err()?;
        // SAFETY: GEP into the 32-byte kevent struct at byte 8 (filter field) for EVFILT_WRITE registration
        let filt_p_w = unsafe {
            builder
                .build_gep(i8_type, kev_w, &[i64_type.const_int(8, false)], "fp_w")
                .or_llvm_err()?
        };
        builder
            .build_store(filt_p_w, i16_type.const_int((-2i16 as u16) as u64, false))
            .or_llvm_err()?; // EVFILT_WRITE = -2
        // SAFETY: GEP into the 32-byte kevent struct at byte 10 (flags field) for EV_ADD|EV_ENABLE
        let flags_p_w = unsafe {
            builder
                .build_gep(i8_type, kev_w, &[i64_type.const_int(10, false)], "flp_w")
                .or_llvm_err()?
        };
        builder
            .build_store(flags_p_w, i16_type.const_int(5, false))
            .or_llvm_err()?; // EV_ADD(1)|EV_ENABLE(4)
        let ret_w = self.call_native_i64(
            &builder,
            kevent_fn,
                &[
                    kq_fd.into(),
                    kev_w.into(),
                    i64_type.const_int(1, false).into(),
                    ptr_type.const_null().into(),
                    i64_type.const_zero().into(),
                    ptr_type.const_null().into(),
                ],
            "ret_w",
            )?;
        let ok_w = builder
            .build_int_compare(IntPredicate::SGE, ret_w, i64_type.const_zero(), "ok_w")
            .or_llvm_err()?;
        let res_w = builder
            .build_select(
                ok_w,
                i64_type.const_zero(),
                i64_type.const_all_ones(),
                "res_w",
            )
            .or_llvm_err()?;
        builder.build_return(Some(&res_w)).or_llvm_err()?;
        Ok(())
    }

    /// verum_io_poll(engine: i64, results: i64, max: i64, timeout_ns: i64) -> i64
    /// Build timespec if timeout>0. Call kevent(kq, NULL, 0, results, max, timeout_ptr).
    fn emit_io_poll(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        self.ensure_kqueue_declared(module)?;
        let func = self.get_or_declare_fn(
            module,
            "verum_io_poll",
            i64_type.fn_type(
                &[
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                ],
                false,
            ),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        if target_is_linux(module) {
            let builder = ctx.create_builder();
            let entry = ctx.append_basic_block(func, "entry");
            builder.position_at_end(entry);
            let engine = func.get_nth_param(0).or_internal("missing param 0")?.into_int_value();
            let results = func.get_nth_param(1).or_internal("missing param 1")?.into_int_value();
            let max = func.get_nth_param(2).or_internal("missing param 2")?.into_int_value();
            let timeout_ns = func.get_nth_param(3).or_internal("missing param 3")?.into_int_value();
            let eng_ptr = builder.build_int_to_ptr(engine, ptr_type, "eng_ptr").or_llvm_err()?;
            let ep_fd = builder.build_load(i64_type, eng_ptr, "ep_fd").or_llvm_err()?.into_int_value();
            let neg = builder.build_int_compare(IntPredicate::SLT, timeout_ns, i64_type.const_zero(), "neg").or_llvm_err()?;
            let zero = builder.build_int_compare(IntPredicate::EQ, timeout_ns, i64_type.const_zero(), "zero").or_llvm_err()?;
            let ms_raw = builder.build_int_signed_div(timeout_ns, i64_type.const_int(1_000_000, false), "ms").or_llvm_err()?;
            let ms_zero = builder.build_int_compare(IntPredicate::EQ, ms_raw, i64_type.const_zero(), "msz").or_llvm_err()?;
            let ms_pos = builder.build_select(ms_zero, i64_type.const_int(1, false), ms_raw, "msp").or_llvm_err()?.into_int_value();
            let ms_nonneg = builder.build_select(zero, i64_type.const_zero(), ms_pos, "msnn").or_llvm_err()?.into_int_value();
            let timeout_ms = builder.build_select(neg, i64_type.const_all_ones(), ms_nonneg, "tms").or_llvm_err()?.into_int_value();
            let sys_epoll_pwait: u64 = if target_is_aarch64(module) { 22 } else { 281 };
            let ret = self.emit_linux_syscall(
                &builder,
                module,
                sys_epoll_pwait,
                &[ep_fd, results, max, timeout_ms, i64_type.const_zero(), i64_type.const_int(8, false)],
            )?;
            let is_err = builder.build_int_compare(IntPredicate::SLT, ret, i64_type.const_zero(), "err").or_llvm_err()?;
            let res = builder.build_select(is_err, i64_type.const_all_ones(), ret, "res").or_llvm_err()?;
            builder.build_return(Some(&res)).or_llvm_err()?;
            return Ok(());
        }

        let kevent_fn = module.get_function("kevent").or_missing_fn("kevent")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let with_timeout = ctx.append_basic_block(func, "with_timeout");
        let no_timeout = ctx.append_basic_block(func, "no_timeout");

        builder.position_at_end(entry);
        let engine = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let results = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let max = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();
        let timeout_ns = func
            .get_nth_param(3)
            .or_internal("missing param 3")?
            .into_int_value();

        let eng_ptr = builder
            .build_int_to_ptr(engine, ptr_type, "eng_ptr")
            .or_llvm_err()?;
        let kq_fd = builder
            .build_load(i64_type, eng_ptr, "kq_fd")
            .or_llvm_err()?
            .into_int_value();
        let results_ptr = builder
            .build_int_to_ptr(results, ptr_type, "res_ptr")
            .or_llvm_err()?;

        // timeout_ns < 0: block indefinitely (NULL timeout)
        // timeout_ns >= 0: use timespec (0 = non-blocking, >0 = bounded wait)
        let block_forever = builder
            .build_int_compare(
                IntPredicate::SLT,
                timeout_ns,
                i64_type.const_zero(),
                "block_forever",
            )
            .or_llvm_err()?;
        builder
            .build_conditional_branch(block_forever, no_timeout, with_timeout)
            .or_llvm_err()?;

        // with_timeout: build timespec {tv_sec, tv_nsec} on stack (16 bytes)
        // When timeout_ns == 0, this creates {0, 0} → non-blocking poll
        builder.position_at_end(with_timeout);
        let ts = builder
            .build_alloca(i8_type.array_type(16), "ts")
            .or_llvm_err()?;
        builder
            .build_memset(ts, 1, i8_type.const_zero(), i64_type.const_int(16, false))
            .or_llvm_err()?;
        let billion = i64_type.const_int(1_000_000_000, false);
        let secs = builder
            .build_int_signed_div(timeout_ns, billion, "secs")
            .or_llvm_err()?;
        let nsecs = builder
            .build_int_signed_rem(timeout_ns, billion, "nsecs")
            .or_llvm_err()?;
        // offset 0: tv_sec (i64)
        builder.build_store(ts, secs).or_llvm_err()?;
        // offset 8: tv_nsec (i64)
        // SAFETY: GEP into the stack-allocated 16-byte timespec struct at byte 8 (tv_nsec field)
        let ns_p = unsafe {
            builder
                .build_gep(i8_type, ts, &[i64_type.const_int(8, false)], "ns_p")
                .or_llvm_err()?
        };
        builder.build_store(ns_p, nsecs).or_llvm_err()?;
        let ret_to = self.call_native_i64(
            &builder,
            kevent_fn,
                &[
                    kq_fd.into(),
                    ptr_type.const_null().into(),
                    i64_type.const_zero().into(),
                    results_ptr.into(),
                    max.into(),
                    ts.into(),
                ],
            "ret_to",
            )?;
        builder.build_return(Some(&ret_to)).or_llvm_err()?;

        // no_timeout: pass NULL for timeout (block indefinitely, for timeout_ns < 0)
        builder.position_at_end(no_timeout);
        let ret_nt = self.call_native_i64(
            &builder,
            kevent_fn,
                &[
                    kq_fd.into(),
                    ptr_type.const_null().into(),
                    i64_type.const_zero().into(),
                    results_ptr.into(),
                    max.into(),
                    ptr_type.const_null().into(),
                ],
            "ret_nt",
            )?;
        builder.build_return(Some(&ret_nt)).or_llvm_err()?;
        Ok(())
    }

    /// verum_io_remove(engine: i64, fd: i64) -> i64
    /// Build kevent with EV_DELETE, call kevent.
    fn emit_io_remove(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let i16_type = ctx.i16_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        self.ensure_kqueue_declared(module)?;
        let func = self.get_or_declare_fn(
            module,
            "verum_io_remove",
            i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        if target_is_linux(module) {
            let builder = ctx.create_builder();
            let entry = ctx.append_basic_block(func, "entry");
            builder.position_at_end(entry);
            let engine = func.get_nth_param(0).or_internal("missing param 0")?.into_int_value();
            let fd = func.get_nth_param(1).or_internal("missing param 1")?.into_int_value();
            let eng_ptr = builder.build_int_to_ptr(engine, ptr_type, "eng_ptr").or_llvm_err()?;
            let ep_fd = builder.build_load(i64_type, eng_ptr, "ep_fd").or_llvm_err()?.into_int_value();
            let sys_epoll_ctl: u64 = if target_is_aarch64(module) { 21 } else { 233 };
            let ret = self.emit_linux_syscall(
                &builder,
                module,
                sys_epoll_ctl,
                &[ep_fd, i64_type.const_int(2, false), fd, i64_type.const_zero()], // EPOLL_CTL_DEL = 2
            )?;
            let ok = builder.build_int_compare(IntPredicate::SGE, ret, i64_type.const_zero(), "ok").or_llvm_err()?;
            let res = builder.build_select(ok, i64_type.const_zero(), i64_type.const_all_ones(), "res").or_llvm_err()?;
            builder.build_return(Some(&res)).or_llvm_err()?;
            return Ok(());
        }

        let kevent_fn = module.get_function("kevent").or_missing_fn("kevent")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let engine = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let fd = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        let eng_ptr = builder
            .build_int_to_ptr(engine, ptr_type, "eng_ptr")
            .or_llvm_err()?;
        let kq_fd = builder
            .build_load(i64_type, eng_ptr, "kq_fd")
            .or_llvm_err()?
            .into_int_value();

        // Build kevent with EV_DELETE(2), EVFILT_READ(-1)
        let kev = builder
            .build_alloca(i8_type.array_type(32), "kev")
            .or_llvm_err()?;
        builder
            .build_memset(kev, 1, i8_type.const_zero(), i64_type.const_int(32, false))
            .or_llvm_err()?;
        builder.build_store(kev, fd).or_llvm_err()?;
        // SAFETY: GEP into the 32-byte kevent struct at byte 8 (filter field) for EV_DELETE
        let filt_p = unsafe {
            builder
                .build_gep(i8_type, kev, &[i64_type.const_int(8, false)], "fp")
                .or_llvm_err()?
        };
        builder
            .build_store(filt_p, i16_type.const_int((-1i16 as u16) as u64, false))
            .or_llvm_err()?;
        // SAFETY: GEP into the 32-byte kevent struct at byte 10 (flags field) for EV_DELETE
        let flags_p = unsafe {
            builder
                .build_gep(i8_type, kev, &[i64_type.const_int(10, false)], "flp")
                .or_llvm_err()?
        };
        builder
            .build_store(flags_p, i16_type.const_int(2, false))
            .or_llvm_err()?; // EV_DELETE=2

        let ret = self.call_native_i64(
            &builder,
            kevent_fn,
                &[
                    kq_fd.into(),
                    kev.into(),
                    i64_type.const_int(1, false).into(),
                    ptr_type.const_null().into(),
                    i64_type.const_zero().into(),
                    ptr_type.const_null().into(),
                ],
            "ret",
            )?;
        let ok = builder
            .build_int_compare(IntPredicate::SGE, ret, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        let res = builder
            .build_select(ok, i64_type.const_zero(), i64_type.const_all_ones(), "res")
            .or_llvm_err()?;
        builder.build_return(Some(&res)).or_llvm_err()?;
        Ok(())
    }

    /// verum_io_modify(engine: i64, fd: i64, events: i64) -> i64
    /// Same as submit — kevent ADD+ENABLE replaces existing.
    fn emit_io_modify(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();

        let func = self.get_or_declare_fn(
            module,
            "verum_io_modify",
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        // Delegate to verum_io_submit — ADD+ENABLE replaces existing registration
        let submit_fn = module
            .get_function("verum_io_submit")
            .or_missing_fn("verum_io_submit")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let engine = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let fd = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let events = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();

        let ret = builder
            .build_call(submit_fn, &[engine.into(), fd.into(), events.into()], "ret")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder.build_return(Some(&ret)).or_llvm_err()?;
        Ok(())
    }

    /// verum_io_engine_destroy(engine: i64) -> void
    /// Load kqueue fd, close it, dealloc.
    fn emit_io_engine_destroy(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let func = self.get_or_declare_fn(
            module,
            "verum_io_engine_destroy",
            void_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        // **No libc**: route through `verum_internal_close` wrapper.
        // See note at the analogous `verum_internal_read` site.
        let close_fn = self.get_or_declare_fn(
            module,
            "verum_internal_close",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        let dealloc_fn = self.get_or_declare_fn(
            module,
            "verum_dealloc",
            void_type.fn_type(&[ptr_type.into(), i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let engine = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let eng_ptr = builder
            .build_int_to_ptr(engine, ptr_type, "eng_ptr")
            .or_llvm_err()?;

        // Load kqueue fd and close it
        let kq_fd = builder
            .build_load(i64_type, eng_ptr, "kq_fd")
            .or_llvm_err()?
            .into_int_value();
        builder
            .build_call(close_fn, &[kq_fd.into()], "")
            .or_llvm_err()?;

        // Dealloc the 8-byte struct
        builder
            .build_call(
                dealloc_fn,
                &[eng_ptr.into(), i64_type.const_int(8, false).into()],
                "",
            )
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_io_engine_fd(engine: i64) -> i64
    /// Load kqueue fd from offset 0.
    fn emit_io_engine_fd(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let func = self.get_or_declare_fn(
            module,
            "verum_io_engine_fd",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let engine = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let eng_ptr = builder
            .build_int_to_ptr(engine, ptr_type, "eng_ptr")
            .or_llvm_err()?;
        let kq_fd = builder
            .build_load(i64_type, eng_ptr, "kq_fd")
            .or_llvm_err()?
            .into_int_value();
        builder.build_return(Some(&kq_fd)).or_llvm_err()?;
        Ok(())
    }

    /// verum_io_submit_both(engine: i64, fd: i64, events: i64) -> i64
    /// Build 2 kevents (READ + WRITE), submit both in one kevent call.
    fn emit_io_submit_both(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let i16_type = ctx.i16_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        self.ensure_kqueue_declared(module)?;
        let func = self.get_or_declare_fn(
            module,
            "verum_io_submit_both",
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        if target_is_linux(module) {
            let i32_type = ctx.i32_type();
            let builder = ctx.create_builder();
            let entry = ctx.append_basic_block(func, "entry");
            let try_mod = ctx.append_basic_block(func, "try_mod");
            let done = ctx.append_basic_block(func, "done");
            builder.position_at_end(entry);
            let engine = func.get_nth_param(0).or_internal("missing param 0")?.into_int_value();
            let fd = func.get_nth_param(1).or_internal("missing param 1")?.into_int_value();
            let eng_ptr = builder.build_int_to_ptr(engine, ptr_type, "eng_ptr").or_llvm_err()?;
            let ep_fd = builder.build_load(i64_type, eng_ptr, "ep_fd").or_llvm_err()?.into_int_value();
            let ev = builder.build_alloca(i8_type.array_type(16), "ev").or_llvm_err()?;
            builder.build_memset(ev, 1, i8_type.const_zero(), i64_type.const_int(16, false)).or_llvm_err()?;
            builder.build_store(ev, i32_type.const_int(5, false)).or_llvm_err()?; // EPOLLIN | EPOLLOUT
            let data_off: u64 = if target_is_aarch64(module) { 8 } else { 4 };
            // SAFETY: struct epoll_event data field is at offset 4 on x86_64 (packed) and 8 on aarch64.
            let data_p = unsafe { builder.build_gep(i8_type, ev, &[i64_type.const_int(data_off, false)], "dp").or_llvm_err()? };
            builder.build_store(data_p, fd).or_llvm_err()?;
            let ev_i64 = builder.build_ptr_to_int(ev, i64_type, "ev_i64").or_llvm_err()?;
            let sys_epoll_ctl: u64 = if target_is_aarch64(module) { 21 } else { 233 };
            let r_add = self.emit_linux_syscall(
                &builder,
                module,
                sys_epoll_ctl,
                &[ep_fd, i64_type.const_int(1, false), fd, ev_i64],
            )?;
            let is_eexist = builder.build_int_compare(
                IntPredicate::EQ,
                r_add,
                i64_type.const_int((-17i64) as u64, false),
                "is_eexist",
            ).or_llvm_err()?;
            builder.build_conditional_branch(is_eexist, try_mod, done).or_llvm_err()?;

            builder.position_at_end(try_mod);
            let r_mod = self.emit_linux_syscall(
                &builder,
                module,
                sys_epoll_ctl,
                &[ep_fd, i64_type.const_int(3, false), fd, ev_i64],
            )?;
            builder.build_unconditional_branch(done).or_llvm_err()?;

            builder.position_at_end(done);
            let phi = builder.build_phi(i64_type, "r_raw").or_llvm_err()?;
            phi.add_incoming(&[(&r_add, entry), (&r_mod, try_mod)]);
            let ok = builder.build_int_compare(
                IntPredicate::SGE,
                phi.as_basic_value().into_int_value(),
                i64_type.const_zero(),
                "ok",
            ).or_llvm_err()?;
            let res = builder.build_select(ok, i64_type.const_zero(), i64_type.const_all_ones(), "res").or_llvm_err()?;
            builder.build_return(Some(&res)).or_llvm_err()?;
            return Ok(());
        }

        let kevent_fn = module.get_function("kevent").or_missing_fn("kevent")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let engine = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let fd = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        let eng_ptr = builder
            .build_int_to_ptr(engine, ptr_type, "eng_ptr")
            .or_llvm_err()?;
        let kq_fd = builder
            .build_load(i64_type, eng_ptr, "kq_fd")
            .or_llvm_err()?
            .into_int_value();

        // Allocate 2 kevents = 64 bytes on stack
        let kevs = builder
            .build_alloca(i8_type.array_type(64), "kevs")
            .or_llvm_err()?;
        builder
            .build_memset(kevs, 1, i8_type.const_zero(), i64_type.const_int(64, false))
            .or_llvm_err()?;

        // kevent[0]: EVFILT_READ=-1, EV_ADD|EV_ENABLE=5
        builder.build_store(kevs, fd).or_llvm_err()?;
        // SAFETY: GEP into kevent[0] at byte 8 (filter field) in the 64-byte two-kevent array
        let filt0 = unsafe {
            builder
                .build_gep(i8_type, kevs, &[i64_type.const_int(8, false)], "f0")
                .or_llvm_err()?
        };
        builder
            .build_store(filt0, i16_type.const_int((-1i16 as u16) as u64, false))
            .or_llvm_err()?;
        // SAFETY: GEP into kevent[0] at byte 10 (flags field) in the 64-byte two-kevent array
        let flags0 = unsafe {
            builder
                .build_gep(i8_type, kevs, &[i64_type.const_int(10, false)], "fl0")
                .or_llvm_err()?
        };
        builder
            .build_store(flags0, i16_type.const_int(5, false))
            .or_llvm_err()?;

        // kevent[1] at offset 32: EVFILT_WRITE=-2, EV_ADD|EV_ENABLE=5
        // SAFETY: GEP to kevent[1] at byte 32 (start of second kevent in the 64-byte array)
        let kev1 = unsafe {
            builder
                .build_gep(i8_type, kevs, &[i64_type.const_int(32, false)], "kev1")
                .or_llvm_err()?
        };
        builder.build_store(kev1, fd).or_llvm_err()?;
        // SAFETY: GEP into kevent[1] at byte 40 (filter field of second kevent)
        let filt1 = unsafe {
            builder
                .build_gep(i8_type, kevs, &[i64_type.const_int(40, false)], "f1")
                .or_llvm_err()?
        };
        builder
            .build_store(filt1, i16_type.const_int((-2i16 as u16) as u64, false))
            .or_llvm_err()?;
        // SAFETY: GEP into kevent[1] at byte 42 (flags field of second kevent)
        let flags1 = unsafe {
            builder
                .build_gep(i8_type, kevs, &[i64_type.const_int(42, false)], "fl1")
                .or_llvm_err()?
        };
        builder
            .build_store(flags1, i16_type.const_int(5, false))
            .or_llvm_err()?;

        let ret = self.call_native_i64(
            &builder,
            kevent_fn,
                &[
                    kq_fd.into(),
                    kevs.into(),
                    i64_type.const_int(2, false).into(),
                    ptr_type.const_null().into(),
                    i64_type.const_zero().into(),
                    ptr_type.const_null().into(),
                ],
            "ret",
            )?;
        let ok = builder
            .build_int_compare(IntPredicate::SGE, ret, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        let res = builder
            .build_select(ok, i64_type.const_zero(), i64_type.const_all_ones(), "res")
            .or_llvm_err()?;
        builder.build_return(Some(&res)).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // Thread Pool
    // ========================================================================

    /// Classify the same callable carrier before handing it to any worker.
    fn emit_callable_environment_query(
        &self, module: &Module<'ctx>,
        intrinsics: &mut super::native_intrinsic::NativeIntrinsicImplementations<'ctx>,
    ) -> super::error::Result<FunctionValue<'ctx>> {
        use verum_vbc::intrinsics::registry::CALLABLE_ENVIRONMENT_QUERY;
        let ctx = self.context;
        let word = ctx.i64_type();
        let logical = ctx.bool_type();
        let abi = logical.fn_type(&[word.into()], false);
        let function = self.get_or_declare_fn(module, "verum_worker_callable_is_environment_free", abi);
        let query = self.get_or_declare_fn(module, "verum_callable_is_environment_free", abi);
        let entry = verum_vbc::intrinsics::lookup_intrinsic(CALLABLE_ENVIRONMENT_QUERY)
            .or_internal("missing callable environment query")?.intrinsic;
        if function.count_basic_blocks() != 0 {
            intrinsics.register(entry, query, abi)?;
            return Ok(function);
        }
        function.set_linkage(verum_llvm::module::Linkage::Internal);
        let builder = ctx.create_builder();
        let start = ctx.append_basic_block(function, "entry");
        let classify = ctx.append_basic_block(function, "classify");
        let raw_code = ctx.append_basic_block(function, "raw_code");
        let inspect = ctx.append_basic_block(function, "closure");
        let invalid = ctx.append_basic_block(function, "invalid");
        let value = function.get_nth_param(0).or_internal("missing callable")?.into_int_value();
        builder.position_at_end(start);
        let nonnull = builder.build_int_compare(IntPredicate::NE, value, word.const_zero(), "nonnull").or_llvm_err()?;
        builder.build_conditional_branch(nonnull, classify, invalid).or_llvm_err()?;
        builder.position_at_end(invalid);
        builder.build_return(Some(&logical.const_zero())).or_llvm_err()?;
        builder.position_at_end(classify);
        let tag = builder.build_and(value, word.const_int(1, false), "raw_tag").or_llvm_err()?;
        let tagged = builder.build_int_compare(IntPredicate::NE, tag, word.const_zero(), "tagged").or_llvm_err()?;
        builder.build_conditional_branch(tagged, raw_code, inspect).or_llvm_err()?;
        builder.position_at_end(raw_code);
        builder.build_return(Some(&logical.const_int(1, false))).or_llvm_err()?;
        builder.position_at_end(inspect);
        let pointer = builder.build_int_to_ptr(value, ctx.ptr_type(AddressSpace::default()), "callback").or_llvm_err()?;
        let environment = super::runtime::RuntimeLowering::closure_environment(ctx, &builder, pointer)?;
        let empty = builder.build_is_null(environment, "empty").or_llvm_err()?;
        builder.build_return(Some(&empty)).or_llvm_err()?;
        // The declared query receives the address of a live callable slot. It
        // never takes ownership of that slot's closure or its captures.
        query.set_linkage(verum_llvm::module::Linkage::Internal);
        builder.position_at_end(ctx.append_basic_block(query, "read_borrowed_callable"));
        let address = query.get_nth_param(0).or_internal("missing callable borrow")?.into_int_value();
        let slot = builder.build_int_to_ptr(address, ctx.ptr_type(AddressSpace::default()), "slot").or_llvm_err()?;
        let value = builder.build_load(word, slot, "callable").or_llvm_err()?;
        let eligible = builder.build_call(function, &[value.into()], "eligible").or_llvm_err()?
            .basic_value_or("callable environment query returns a Bool")?;
        builder.build_return(Some(&eligible)).or_llvm_err()?;
        intrinsics.register(entry, query, abi)?;
        Ok(function)
    }

    fn emit_pool_ir(
        &self, module: &Module<'ctx>,
        intrinsics: &mut super::native_intrinsic::NativeIntrinsicImplementations<'ctx>,
    ) -> super::error::Result<()> {
        self.emit_pool_worker_entry(module)?;
        self.emit_pool_create(module)?;
        let callable_query = self.emit_callable_environment_query(module, intrinsics)?;
        self.emit_pool_enqueue(module, callable_query)?;
        self.emit_pool_await(module)?;
        self.emit_pool_destroy(module)?;
        self.emit_pool_global(module, intrinsics)?;
        self.emit_pool_submissions(module)?;

        // Native workers make progress on their own OS threads. Polling the
        // interpreter's cooperative queue therefore has no native work to do.
        let poll = verum_vbc::intrinsics::lookup_intrinsic("pool_poll_workers")
            .or_internal("missing worker poll intrinsic")?.intrinsic;
        let poll_abi = self.context.void_type().fn_type(&[], false);
        let poll_body = self.get_or_declare_fn(module, "verum_pool_poll_workers", poll_abi);
        if poll_body.count_basic_blocks() == 0 {
            let builder = self.context.create_builder();
            builder.position_at_end(self.context.append_basic_block(poll_body, "entry"));
            builder.build_return(None).or_llvm_err()?;
        }
        intrinsics.register(poll, poll_body, poll_abi)?;

        // The current native worker uses Darwin's system threading ABI.
        // A target with no equivalent implementation cannot claim the operation.
        if !target_is_darwin(module) {
            return Ok(());
        }
        let word = self.context.i64_type();
        for op in verum_vbc::intrinsics::registry::PoolOperation::ALL {
            if op == verum_vbc::intrinsics::registry::PoolOperation::PollWorkers { continue; }
            let entry = verum_vbc::intrinsics::lookup_intrinsic(op.name())
                .or_internal("missing registered pool operation")?.intrinsic;
            let symbol = format!("verum_{}", entry.name);
            let params = vec![word.into(); usize::from(entry.param_count)];
            let abi = if entry.return_count == 0 {
                self.context.void_type().fn_type(&params, false)
            } else {
                word.fn_type(&params, false)
            };
            let body = module.get_function(&symbol).or_internal("missing emitted pool function")?;
            intrinsics.register(entry, body, abi)?;
        }
        Ok(())
    }

    /// pool_worker_entry(pool_i64: i64) -> i64
    /// Worker thread loop: lock mutex, while !shutdown { wait for tasks, dequeue, execute }.
    /// Each task is {func_ptr: i64, arg: i64, result_ptr: i64, done_ptr: i64} = 32 bytes.
    fn emit_pool_worker_entry(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let _void_type = ctx.void_type();

        let func = self.get_or_declare_fn(
            module,
            "pool_worker_entry",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        self.ensure_sync_helpers_declared(module)?;
        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;
        let cond_wait = module
            .get_function("verum_cond_wait")
            .or_missing_fn("verum_cond_wait")?;
        let cond_signal = module
            .get_function("verum_cond_signal")
            .or_missing_fn("verum_cond_signal")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let loop_bb = ctx.append_basic_block(func, "loop");
        let check_shutdown = ctx.append_basic_block(func, "check_shutdown");
        let wait_bb = ctx.append_basic_block(func, "wait");
        let dequeue_bb = ctx.append_basic_block(func, "dequeue");
        let execute_bb = ctx.append_basic_block(func, "execute");
        let exit_bb = ctx.append_basic_block(func, "exit");

        // entry: convert pool i64 → ptr, compute field pointers
        builder.position_at_end(entry);
        let pool_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let pool_ptr = builder
            .build_int_to_ptr(pool_i64, ptr_type, "pool_ptr")
            .or_llvm_err()?;

        // Field offsets in pool struct:
        //  0: task_queue_ptr (i64) 8: capacity (i64)
        //  16: head (i64) 24: tail (i64)
        //  32: len (i64) 40: mutex (i32)
        //  44: condvar (i32) 48: thread_ptrs (i64)
        //  56: num_workers (i64) 64: shutdown (i64)
        // SAFETY: GEP into the pool struct at offset 40 (mutex)
        let mtx_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(40, false)], "mtx_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the pool struct at offset 44 (condvar)
        let cv_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(44, false)], "cv_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the pool struct at offset 32 (queue length)
        let len_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(32, false)], "len_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the pool struct at offset 16 (queue head)
        let head_p = unsafe {
            builder
                .build_gep(
                    i8_type,
                    pool_ptr,
                    &[i64_type.const_int(16, false)],
                    "head_p",
                )
                .or_llvm_err()?
        };
        // SAFETY: GEP into the pool struct at offset 8 (queue capacity)
        let cap_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(8, false)], "cap_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the pool struct at offset 64 (shutdown flag)
        let shutdown_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(64, false)], "sd_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the pool struct at offset 72 (not_full condvar)
        let not_full_cv_p = unsafe {
            builder
                .build_gep(
                    i8_type,
                    pool_ptr,
                    &[i64_type.const_int(72, false)],
                    "nf_cv_p",
                )
                .or_llvm_err()?
        };

        builder.build_unconditional_branch(loop_bb).or_llvm_err()?;

        // loop: lock mutex
        builder.position_at_end(loop_bb);
        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(check_shutdown)
            .or_llvm_err()?;

        // check_shutdown: if shutdown && len==0, exit; if len>0, dequeue; else wait
        builder.position_at_end(check_shutdown);
        let sd = builder
            .build_load(i64_type, shutdown_p, "sd")
            .or_llvm_err()?
            .into_int_value();
        let len = builder
            .build_load(i64_type, len_p, "len")
            .or_llvm_err()?
            .into_int_value();
        let has_task = builder
            .build_int_compare(IntPredicate::SGT, len, i64_type.const_zero(), "has_task")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(has_task, dequeue_bb, wait_bb)
            .or_llvm_err()?;

        // wait: if shutdown, exit; else cond_wait then check again
        builder.position_at_end(wait_bb);
        let is_shutdown = builder
            .build_int_compare(IntPredicate::NE, sd, i64_type.const_zero(), "is_sd")
            .or_llvm_err()?;
        let wait_body = ctx.append_basic_block(func, "wait_body");
        builder
            .build_conditional_branch(is_shutdown, exit_bb, wait_body)
            .or_llvm_err()?;

        builder.position_at_end(wait_body);
        builder
            .build_call(cond_wait, &[cv_p.into(), mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(check_shutdown)
            .or_llvm_err()?;

        // dequeue: load task from queue[head], advance head, decrement len
        builder.position_at_end(dequeue_bb);
        let queue_i64 = builder
            .build_load(i64_type, pool_ptr, "qi64")
            .or_llvm_err()?
            .into_int_value();
        let queue_ptr = builder
            .build_int_to_ptr(queue_i64, ptr_type, "queue_ptr")
            .or_llvm_err()?;
        let head = builder
            .build_load(i64_type, head_p, "head")
            .or_llvm_err()?
            .into_int_value();
        let cap = builder
            .build_load(i64_type, cap_p, "cap")
            .or_llvm_err()?
            .into_int_value();

        // task_ptr = queue_ptr + head * sizeof(entry)
        let task_off = builder
            .build_int_mul(head, i64_type.const_int(POOL_ENTRY_BYTES, false), "toff")
            .or_llvm_err()?;
        // SAFETY: GEP to access a struct field at a fixed offset; the struct was allocated with sufficient size for all fields
        let task_p = unsafe {
            builder
                .build_gep(i8_type, queue_ptr, &[task_off], "task_p")
                .or_llvm_err()?
        };

        // Load the callable, argument and the optional completion owner.
        let func_ptr_val = builder
            .build_load(i64_type, task_p, "func_ptr")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: offset 8 is the argument field of this queue slot.
        let arg_p = unsafe {
            builder
                .build_gep(i8_type, task_p, &[i64_type.const_int(8, false)], "arg_p")
                .or_llvm_err()?
        };
        let arg_val = builder
            .build_load(i64_type, arg_p, "arg")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: offset 16 is the completion pointer field of this queue slot.
        let rp_p = unsafe {
            builder
                .build_gep(i8_type, task_p, &[i64_type.const_int(16, false)], "rp_p")
                .or_llvm_err()?
        };
        let result_ptr_val = builder
            .build_load(i64_type, rp_p, "result_ptr")
            .or_llvm_err()?
            .into_int_value();
        // head = (head + 1) % cap (unsigned rem — head/cap are always non-negative)
        let head_inc = builder
            .build_int_add(head, i64_type.const_int(1, false), "hi")
            .or_llvm_err()?;
        let new_head = builder
            .build_int_unsigned_rem(head_inc, cap, "nh")
            .or_llvm_err()?;
        builder.build_store(head_p, new_head).or_llvm_err()?;

        // len--
        let cur_len = builder
            .build_load(i64_type, len_p, "cl")
            .or_llvm_err()?
            .into_int_value();
        let new_len = builder
            .build_int_sub(cur_len, i64_type.const_int(1, false), "nl")
            .or_llvm_err()?;
        builder.build_store(len_p, new_len).or_llvm_err()?;

        // Signal not_full condvar (unblocks submitters waiting on full queue)
        builder
            .build_call(cond_signal, &[not_full_cv_p.into()], "")
            .or_llvm_err()?;

        // Unlock before executing task
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(execute_bb)
            .or_llvm_err()?;

        // execute: call the parked callable, store result, set done flag.
        //
        // AOT-INTRINSIC-QUALIFIED-NAME-1 layer 2 (task #14): the parked
        // `func` i64 is a shape-tagged callable descriptor, NOT a bare
        // code address:
        //
        //   bit0 == 0 → pointer to the canonical 16-byte closure object
        //     {fn_ptr @0, env_ptr @8} — the ONE representation every
        //     Verum-level `fn` value has at AOT (NewClosure product;
        //     a zero-capture named fn carries its `$trampoline$` whose
        //     ABI is `i64 (ptr env, i64 arg)` with env == null).  The
        //     call shape mirrors the CallClosure lowering exactly.
        //   bit0 == 1 → raw code pointer (addr | 1) with ABI
        //     `i64 (i64)`; produced ONLY by codegen-internal submitters
        //     that park a known LLVM function address (the
        //     `lower_thread_spawn` fast path and the
        //     `verum_thread_spawn_multi` pack trampoline).
        //
        // The tag can never collide: closure objects come from
        // verum_checked_malloc (>= 8-byte aligned), so their bit0 is
        // always 0.  Pre-fix the worker indirect-called the closure
        // OBJECT as `i64 (i64)` code — a jump into heap data
        // (garbage result or SIGSEGV).  Tier-0's eager
        // `__pool_submit_raw` arm classifies the same shapes
        // explicitly (closure object → call_closure_sync, id →
        // call_function_sync), so the tiers keep one behavioral
        // contract: submit(f, x) … join() == f(x).
        builder.position_at_end(execute_bb);
        let exec_null_bb = ctx.append_basic_block(func, "exec_null");
        let exec_tagged_bb = ctx.append_basic_block(func, "exec_tag");
        let exec_raw_bb = ctx.append_basic_block(func, "exec_raw");
        let exec_closure_bb = ctx.append_basic_block(func, "exec_closure");
        let exec_store_bb = ctx.append_basic_block(func, "exec_store");

        // A missing callable is an execution failure. It cannot publish a
        // completed result, including zero, through the raw completion slot.
        let fn_is_null = builder
            .build_int_compare(
                IntPredicate::EQ,
                func_ptr_val,
                i64_type.const_zero(),
                "fn_null",
            )
            .or_llvm_err()?;
        builder
            .build_conditional_branch(fn_is_null, exec_null_bb, exec_tagged_bb)
            .or_llvm_err()?;

        builder.position_at_end(exec_null_bb);
        self.emit_runtime_failure(module, &builder, "Thread pool task has no callable")?;

        // exec_tag: discriminate raw (bit0=1) vs closure object (bit0=0)
        builder.position_at_end(exec_tagged_bb);
        let fn_tag = builder
            .build_and(func_ptr_val, i64_type.const_int(1, false), "fn_tag")
            .or_llvm_err()?;
        let is_raw = builder
            .build_int_compare(IntPredicate::NE, fn_tag, i64_type.const_zero(), "is_raw")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_raw, exec_raw_bb, exec_closure_bb)
            .or_llvm_err()?;

        // exec_raw: strip the tag bit, call as `i64 (i64)`
        builder.position_at_end(exec_raw_bb);
        let raw_addr = builder
            .build_and(
                func_ptr_val,
                i64_type.const_int(!1u64, false),
                "raw_addr",
            )
            .or_llvm_err()?;
        let raw_fn_ptr = builder
            .build_int_to_ptr(raw_addr, ptr_type, "raw_fn_ptr")
            .or_llvm_err()?;
        let raw_fn_type = i64_type.fn_type(&[i64_type.into()], false);
        let raw_result = builder
            .build_indirect_call(raw_fn_type, raw_fn_ptr, &[arg_val.into()], "raw_result")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder
            .build_unconditional_branch(exec_store_bb)
            .or_llvm_err()?;

        // exec_closure: unwrap {fn_ptr @0, env @8}, call as
        // `i64 (ptr env, i64 arg)` — the CallClosure/trampoline ABI.
        builder.position_at_end(exec_closure_bb);
        let closure_obj_ptr = builder
            .build_int_to_ptr(func_ptr_val, ptr_type, "closure_obj")
            .or_llvm_err()?;
        let closure_fn = builder
            .build_load(ptr_type, closure_obj_ptr, "closure_fn")
            .or_llvm_err()?
            .into_pointer_value();
        let closure_env = super::runtime::RuntimeLowering::closure_environment(ctx, &builder, closure_obj_ptr)?;
        let closure_fn_type =
            i64_type.fn_type(&[ptr_type.into(), i64_type.into()], false);
        let closure_result = builder
            .build_indirect_call(
                closure_fn_type,
                closure_fn,
                &[closure_env.into(), arg_val.into()],
                "closure_result",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder
            .build_unconditional_branch(exec_store_bb)
            .or_llvm_err()?;

        // exec_store: only actual callback results may complete the task.
        builder.position_at_end(exec_store_bb);
        let result_phi = builder.build_phi(i64_type, "task_result").or_llvm_err()?;
        result_phi.add_incoming(&[
            (&raw_result, exec_raw_bb),
            (&closure_result, exec_closure_bb),
        ]);
        let result = result_phi.as_basic_value().into_int_value();

        let publish_bb = ctx.append_basic_block(func, "publish_result");
        let has_receipt = builder.build_int_compare(
            IntPredicate::NE, result_ptr_val, i64_type.const_zero(), "has_receipt",
        ).or_llvm_err()?;
        builder.build_conditional_branch(has_receipt, publish_bb, loop_bb).or_llvm_err()?;
        builder.position_at_end(publish_bb);
        let result_p = builder
            .build_int_to_ptr(result_ptr_val, ptr_type, "rp")
            .or_llvm_err()?;
        builder.build_store(result_p, result).or_llvm_err()?;

        // Set done flag at done_ptr (atomic store release)
        // SAFETY: a receipt owns two consecutive words, result then done.
        let done_p_ptr = unsafe {
            builder.build_in_bounds_gep(i64_type, result_p, &[i64_type.const_int(1, false)], "dp")
                .or_llvm_err()?
        };
        let store = builder
            .build_store(done_p_ptr, i64_type.const_int(1, false))
            .or_llvm_err()?;
        store
            .set_atomic_ordering(verum_llvm::AtomicOrdering::Release)
            .or_llvm_err()?;

        // Loop back
        builder.build_unconditional_branch(loop_bb).or_llvm_err()?;

        // exit: unlock and return
        builder.position_at_end(exit_bb);
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;
        Ok(())
    }

    /// verum_pool_create(num_workers: i64) -> i64
    /// Alloc pool struct (72 bytes), task queue, thread array. Spawn workers.
    fn emit_pool_create(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let _i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let func = self.get_or_declare_fn(
            module,
            "verum_pool_create",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let spawn_fn = self.get_or_declare_fn(
            module,
            "verum_thread_spawn",
            i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
        );
        // pool_worker_entry is a C function — declare as extern
        let worker_entry_fn = self.get_or_declare_fn(
            module,
            "pool_worker_entry",
            i64_type.fn_type(&[i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let spawn_loop = ctx.append_basic_block(func, "spawn_loop");
        let spawn_done = ctx.append_basic_block(func, "spawn_done");

        builder.position_at_end(entry);
        let num_workers = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();

        // Reject workless and overflowing allocations before creating any resources.
        let valid = ctx.append_basic_block(func, "valid_workers");
        let invalid = ctx.append_basic_block(func, "invalid_workers");
        let positive = builder.build_int_compare(IntPredicate::SGT, num_workers, i64_type.const_zero(), "positive").or_llvm_err()?;
        let fits = builder.build_int_compare(IntPredicate::SLE, num_workers,
            i64_type.const_int(verum_vbc::intrinsics::registry::PoolOperation::MAX_WORKERS as u64, false), "fits_thread_array").or_llvm_err()?;
        let count_ok = builder.build_and(positive, fits, "count_ok").or_llvm_err()?;
        builder.build_conditional_branch(count_ok, valid, invalid).or_llvm_err()?;
        builder.position_at_end(invalid);
        self.emit_runtime_failure(module, &builder, "invalid blocking worker count")?;
        builder.position_at_end(valid);

        // Alloc pool struct (80 bytes), zero-init
        // Layout: queue_ptr(0), cap(8), head(16), tail(24), len(32),
        //  mutex(40:i32), not_empty_cv(44:i32), thread_ptrs(48), num_workers(56),
        //  shutdown(64), not_full_cv(72:i32), pad(76)
        let pool_ptr = builder
            .build_call(alloc_fn, &[i64_type.const_int(80, false).into()], "pool")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_memset(
                pool_ptr,
                1,
                i8_type.const_zero(),
                i64_type.const_int(80, false),
            )
            .or_llvm_err()?;

        let queue_sz = i64_type.const_int(POOL_QUEUE_CAPACITY * POOL_ENTRY_BYTES, false);
        let queue_ptr = builder
            .build_call(alloc_fn, &[queue_sz.into()], "queue")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_memset(queue_ptr, 1, i8_type.const_zero(), queue_sz)
            .or_llvm_err()?;

        // Store task_queue ptr at offset 0
        let queue_i64 = builder
            .build_ptr_to_int(queue_ptr, i64_type, "qi64")
            .or_llvm_err()?;
        builder.build_store(pool_ptr, queue_i64).or_llvm_err()?;

        // Store queue_capacity=1024 at offset 8
        // SAFETY: GEP into the pool struct at offset 8 (queue capacity)
        let cap_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(8, false)], "cap_p")
                .or_llvm_err()?
        };
        builder
            .build_store(cap_p, i64_type.const_int(POOL_QUEUE_CAPACITY, false))
            .or_llvm_err()?;

        // head=0, tail=0, len=0 already zeroed (offsets 16, 24, 32)
        // mutex=0, condvar=0 already zeroed (offsets 40, 44)

        // Alloc thread array: num_workers * 8
        let threads_sz = builder
            .build_int_mul(num_workers, i64_type.const_int(8, false), "tsz")
            .or_llvm_err()?;
        let threads_ptr = builder
            .build_call(alloc_fn, &[threads_sz.into()], "threads")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_memset(threads_ptr, 1, i8_type.const_zero(), threads_sz)
            .or_llvm_err()?;

        // Store thread_ptrs at offset 48
        let threads_i64 = builder
            .build_ptr_to_int(threads_ptr, i64_type, "ti64")
            .or_llvm_err()?;
        // SAFETY: GEP into the pool struct at offset 48 (thread handles array pointer)
        let tp_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(48, false)], "tp_p")
                .or_llvm_err()?
        };
        builder.build_store(tp_p, threads_i64).or_llvm_err()?;

        // Store num_workers at offset 56
        // SAFETY: GEP into the pool struct at offset 56 (num_workers field)
        let nw_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(56, false)], "nw_p")
                .or_llvm_err()?
        };
        builder.build_store(nw_p, num_workers).or_llvm_err()?;

        // shutdown=0 already zeroed (offset 64)

        // Get pool as i64 for spawn arg
        let pool_i64 = builder
            .build_ptr_to_int(pool_ptr, i64_type, "pi64")
            .or_llvm_err()?;

        // Get worker_entry as i64 function pointer
        let worker_ptr = builder
            .build_ptr_to_int(
                worker_entry_fn.as_global_value().as_pointer_value(),
                i64_type,
                "wptr",
            )
            .or_llvm_err()?;

        builder
            .build_unconditional_branch(spawn_loop)
            .or_llvm_err()?;

        // spawn_loop: for i in 0..num_workers
        builder.position_at_end(spawn_loop);
        let i_phi = builder.build_phi(i64_type, "i").or_llvm_err()?;
        i_phi.add_incoming(&[(&i64_type.const_zero(), valid)]);
        let i_val = i_phi.as_basic_value().into_int_value();
        let done = builder
            .build_int_compare(IntPredicate::SGE, i_val, num_workers, "done")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(done, spawn_done, {
                let spawn_body = ctx.append_basic_block(func, "spawn_body");
                spawn_body
            })
            .or_llvm_err()?;

        // spawn_body
        let spawn_body = func.get_last_basic_block().or_internal("no basic block")?;
        builder.position_at_end(spawn_body);
        // Spawn worker: verum_thread_spawn(worker_entry, pool_i64)
        let tid = builder
            .build_call(spawn_fn, &[worker_ptr.into(), pool_i64.into()], "tid")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        // Store thread handle: threads_ptr[i] = tid
        let off = builder
            .build_int_mul(i_val, i64_type.const_int(8, false), "off")
            .or_llvm_err()?;
        // SAFETY: GEP into the thread handles array at slot[i]; i < num_workers, within allocated buffer
        let slot = unsafe {
            builder
                .build_gep(i8_type, threads_ptr, &[off], "slot")
                .or_llvm_err()?
        };
        builder.build_store(slot, tid).or_llvm_err()?;

        let next_i = builder
            .build_int_add(i_val, i64_type.const_int(1, false), "ni")
            .or_llvm_err()?;
        i_phi.add_incoming(&[(&next_i, spawn_body)]);
        builder
            .build_unconditional_branch(spawn_loop)
            .or_llvm_err()?;

        // spawn_done: return pool ptr as i64
        builder.position_at_end(spawn_done);
        builder.build_return(Some(&pool_i64)).or_llvm_err()?;
        Ok(())
    }

    /// Enqueue a callback; only a submission whose caller owns a result creates a receipt.
    fn emit_pool_enqueue(&self, module: &Module<'ctx>, callable_query: FunctionValue<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let _void_type = ctx.void_type();

        self.ensure_sync_helpers_declared(module)?;
        let func = self.get_or_declare_fn(
            module,
            "verum_pool_enqueue",
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into(), ctx.bool_type().into()], false),
        );
        func.set_linkage(verum_llvm::module::Linkage::Internal);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;
        let cond_signal = module
            .get_function("verum_cond_signal")
            .or_missing_fn("verum_cond_signal")?;
        let cond_wait = module
            .get_function("verum_cond_wait")
            .or_missing_fn("verum_cond_wait")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let wait_loop = ctx.append_basic_block(func, "wait_not_full");
        let do_submit = ctx.append_basic_block(func, "do_submit");
        builder.position_at_end(entry);

        let pool_i64 = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let func_arg = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let arg = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();
        let wants_receipt = func.get_nth_param(3).or_internal("missing completion policy")?.into_int_value();

        // Only the compiler's raw code callback or an environment-free Verum
        // function may cross this word-only boundary. Check before enqueue:
        // the originating frame is still live even for an indirect callback.
        let admitted = ctx.append_basic_block(func, "admitted");
        let refused = ctx.append_basic_block(func, "refused_callback");
        let eligible = builder.build_call(callable_query, &[func_arg.into()], "captureless").or_llvm_err()?
            .basic_value_or("callable environment query returns a Bool")?.into_int_value();
        builder.build_conditional_branch(eligible, admitted, refused).or_llvm_err()?;
        builder.position_at_end(refused);
        self.emit_runtime_failure(module, &builder, verum_vbc::intrinsics::registry::PoolOperation::CAPTURE_REFUSAL)?;
        builder.position_at_end(admitted);

        let pool_ptr = builder
            .build_int_to_ptr(pool_i64, ptr_type, "pool_ptr")
            .or_llvm_err()?;

        // Mutex at offset 40, not_empty condvar at offset 44, not_full condvar at offset 72
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let mtx_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(40, false)], "mtx_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let cv_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(44, false)], "cv_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let nf_cv_p = unsafe {
            builder
                .build_gep(
                    i8_type,
                    pool_ptr,
                    &[i64_type.const_int(72, false)],
                    "nf_cv_p",
                )
                .or_llvm_err()?
        };

        let allocate = ctx.append_basic_block(func, "allocate_receipt");
        let enqueue = ctx.append_basic_block(func, "enqueue");
        builder.build_conditional_branch(wants_receipt, allocate, enqueue).or_llvm_err()?;
        builder.position_at_end(allocate);
        // A joinable receipt owns two words, result and release-published done.
        let handle_ptr = builder
            .build_call(alloc_fn, &[i64_type.const_int(16, false).into()], "handle")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_memset(
                handle_ptr,
                1,
                i8_type.const_zero(),
                i64_type.const_int(16, false),
            )
            .or_llvm_err()?;

        let allocated = builder
            .build_ptr_to_int(handle_ptr, i64_type, "hi64")
            .or_llvm_err()?;
        builder.build_unconditional_branch(enqueue).or_llvm_err()?;
        builder.position_at_end(enqueue);
        let receipt = builder.build_phi(i64_type, "receipt").or_llvm_err()?;
        receipt.add_incoming(&[(&allocated, allocate), (&i64_type.const_zero(), admitted)]);
        let handle_i64 = receipt.as_basic_value().into_int_value();

        // SAFETY: GEP into the pool struct at offset 8 (queue capacity)
        let cap_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(8, false)], "cap_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the pool struct at offset 32 (queue length)
        let len_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(32, false)], "len_p")
                .or_llvm_err()?
        };

        // Lock
        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;

        // Overflow protection: while len >= cap, wait on not_full condvar
        builder
            .build_unconditional_branch(wait_loop)
            .or_llvm_err()?;

        builder.position_at_end(wait_loop);
        let wl_len = builder
            .build_load(i64_type, len_p, "wl_len")
            .or_llvm_err()?
            .into_int_value();
        let wl_cap = builder
            .build_load(i64_type, cap_p, "wl_cap")
            .or_llvm_err()?
            .into_int_value();
        let is_full = builder
            .build_int_compare(IntPredicate::UGE, wl_len, wl_cap, "is_full")
            .or_llvm_err()?;
        let wait_body = ctx.append_basic_block(func, "wait_body");
        builder
            .build_conditional_branch(is_full, wait_body, do_submit)
            .or_llvm_err()?;

        builder.position_at_end(wait_body);
        builder
            .build_call(cond_wait, &[nf_cv_p.into(), mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(wait_loop)
            .or_llvm_err()?;

        // do_submit: queue has space, store task
        builder.position_at_end(do_submit);

        // Load queue fields
        let queue_p = builder
            .build_load(i64_type, pool_ptr, "queue_i64")
            .or_llvm_err()?
            .into_int_value();
        let queue_ptr_v = builder
            .build_int_to_ptr(queue_p, ptr_type, "queue_ptr")
            .or_llvm_err()?;
        // SAFETY: GEP into the pool struct at offset 24 (queue tail)
        let tail_p = unsafe {
            builder
                .build_gep(
                    i8_type,
                    pool_ptr,
                    &[i64_type.const_int(24, false)],
                    "tail_p",
                )
                .or_llvm_err()?
        };
        let tail = builder
            .build_load(i64_type, tail_p, "tail")
            .or_llvm_err()?
            .into_int_value();
        let cap = builder
            .build_load(i64_type, cap_p, "cap")
            .or_llvm_err()?
            .into_int_value();

        // Store the callable, argument and optional receipt in one queue slot.
        let task_off = builder
            .build_int_mul(tail, i64_type.const_int(POOL_ENTRY_BYTES, false), "toff")
            .or_llvm_err()?;
        // SAFETY: GEP into the task queue ring buffer at task[tail]; tail < cap, within allocated buffer
        let task_p = unsafe {
            builder
                .build_gep(i8_type, queue_ptr_v, &[task_off], "task_p")
                .or_llvm_err()?
        };
        // task.func_ptr at +0
        builder.build_store(task_p, func_arg).or_llvm_err()?;
        // task.arg at +8
        // SAFETY: offset 8 is the argument field of this queue slot.
        let arg_p = unsafe {
            builder
                .build_gep(i8_type, task_p, &[i64_type.const_int(8, false)], "arg_p")
                .or_llvm_err()?
        };
        builder.build_store(arg_p, arg).or_llvm_err()?;
        // task.result_ptr at +16
        // SAFETY: offset 16 is the completion pointer field of this queue slot.
        let rp_p = unsafe {
            builder
                .build_gep(i8_type, task_p, &[i64_type.const_int(16, false)], "rp_p")
                .or_llvm_err()?
        };
        builder.build_store(rp_p, handle_i64).or_llvm_err()?;

        // tail = (tail + 1) % cap (unsigned rem — always non-negative)
        let tail_inc = builder
            .build_int_add(tail, i64_type.const_int(1, false), "ti")
            .or_llvm_err()?;
        let new_tail = builder
            .build_int_unsigned_rem(tail_inc, cap, "nt")
            .or_llvm_err()?;
        builder.build_store(tail_p, new_tail).or_llvm_err()?;

        // len++
        let len = builder
            .build_load(i64_type, len_p, "len")
            .or_llvm_err()?
            .into_int_value();
        let new_len = builder
            .build_int_add(len, i64_type.const_int(1, false), "nl")
            .or_llvm_err()?;
        builder.build_store(len_p, new_len).or_llvm_err()?;

        // Signal not_empty condvar (wake workers), unlock
        builder
            .build_call(cond_signal, &[cv_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;

        // Return handle as i64
        builder.build_return(Some(&handle_i64)).or_llvm_err()?;
        Ok(())
    }

    /// verum_pool_await(handle: i64) -> i64
    /// Adaptive wait: spin 64 iterations, then sched_yield() loop.
    /// Avoids hot spin (CPU waste) while keeping latency low for fast tasks.
    fn emit_pool_await(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let _i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let func = self.get_or_declare_fn(
            module,
            "verum_pool_await",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let dealloc_fn = self.get_or_declare_fn(
            module,
            "verum_dealloc",
            void_type.fn_type(&[ptr_type.into(), i64_type.into()], false),
        );
        // **Canonical ABI** (task #12): route through
        // `syscall_registry::get_or_declare` so `sched_yield` gets the
        // canonical Verum i64-everywhere signature (matches the rest
        // of the codebase including the Linux/macOS direct-syscall
        // wrappers in `runtime.rs:8927`).  Pre-fix the ad-hoc
        // `get_or_declare_fn(...)` declared `sched_yield` as `i32 ()`
        // here while the registry / direct-syscall sites used `i64 ()`,
        // tripping LLVM verification:
        //   Call parameter type does not match function signature!
        //     i32 declared vs i64 callsite (or vice versa)
        // Architectural rule: every POSIX/libc symbol MUST flow through
        // the canonical `syscall_registry::get_or_declare` so the
        // registry rejects ABI drift before returning a function handle.
        let sched_yield_fn =
            super::syscall_registry::get_or_declare(module, ctx, "sched_yield")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let spin_phase = ctx.append_basic_block(func, "spin_phase");
        let yield_phase = ctx.append_basic_block(func, "yield_phase");
        let done_bb = ctx.append_basic_block(func, "done");

        builder.position_at_end(entry);
        let handle_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let handle_ptr = builder
            .build_int_to_ptr(handle_i64, ptr_type, "handle_ptr")
            .or_llvm_err()?;
        // done flag at offset 8
        // SAFETY: GEP into the 16-byte handle struct at offset 8 (done flag)
        let done_p = unsafe {
            builder
                .build_gep(
                    i8_type,
                    handle_ptr,
                    &[i64_type.const_int(8, false)],
                    "done_p",
                )
                .or_llvm_err()?
        };
        builder
            .build_unconditional_branch(spin_phase)
            .or_llvm_err()?;

        // spin_phase: spin up to 64 times (fast path for short tasks)
        builder.position_at_end(spin_phase);
        let spin_count = builder.build_phi(i64_type, "sc").or_llvm_err()?;
        spin_count.add_incoming(&[(&i64_type.const_zero(), entry)]);
        let sc_val = spin_count.as_basic_value().into_int_value();

        // Atomic load acquire — matches worker's atomic store release on done flag
        let done_load = builder.build_load(i64_type, done_p, "dv").or_llvm_err()?;
        done_load
            .as_instruction_value()
            .or_internal("expected instruction")?
            .set_atomic_ordering(verum_llvm::AtomicOrdering::Acquire)
            .or_llvm_err()?;
        let done_val = done_load.into_int_value();
        let is_done = builder
            .build_int_compare(IntPredicate::NE, done_val, i64_type.const_zero(), "is_done")
            .or_llvm_err()?;

        let spin_cont = ctx.append_basic_block(func, "spin_cont");
        builder
            .build_conditional_branch(is_done, done_bb, spin_cont)
            .or_llvm_err()?;

        builder.position_at_end(spin_cont);
        let sc_next = builder
            .build_int_add(sc_val, i64_type.const_int(1, false), "scn")
            .or_llvm_err()?;
        spin_count.add_incoming(&[(&sc_next, spin_cont)]);
        let exhausted = builder
            .build_int_compare(
                IntPredicate::SGE,
                sc_next,
                i64_type.const_int(64, false),
                "ex",
            )
            .or_llvm_err()?;
        builder
            .build_conditional_branch(exhausted, yield_phase, spin_phase)
            .or_llvm_err()?;

        // yield_phase: sched_yield() + check (CPU-friendly for long tasks)
        builder.position_at_end(yield_phase);
        builder.build_call(sched_yield_fn, &[], "").or_llvm_err()?;
        // Atomic load acquire for done flag
        let done_load2 = builder.build_load(i64_type, done_p, "dv2").or_llvm_err()?;
        done_load2
            .as_instruction_value()
            .or_internal("expected instruction")?
            .set_atomic_ordering(verum_llvm::AtomicOrdering::Acquire)
            .or_llvm_err()?;
        let done_val2 = done_load2.into_int_value();
        let is_done2 = builder
            .build_int_compare(
                IntPredicate::NE,
                done_val2,
                i64_type.const_zero(),
                "is_done2",
            )
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_done2, done_bb, yield_phase)
            .or_llvm_err()?;

        // done: load result from offset 0, dealloc, return
        builder.position_at_end(done_bb);
        let result = builder
            .build_load(i64_type, handle_ptr, "result")
            .or_llvm_err()?
            .into_int_value();
        builder
            .build_call(
                dealloc_fn,
                &[handle_ptr.into(), i64_type.const_int(16, false).into()],
                "",
            )
            .or_llvm_err()?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_pool_destroy(pool: i64) -> void
    /// Set shutdown=1, broadcast condvar, join all workers, dealloc.
    fn emit_pool_destroy(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        self.ensure_sync_helpers_declared(module)?;
        let func = self.get_or_declare_fn(
            module,
            "verum_pool_destroy",
            void_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let cond_broadcast = module
            .get_function("verum_cond_broadcast")
            .or_missing_fn("verum_cond_broadcast")?;
        let mutex_lock = module
            .get_function("verum_mutex_lock")
            .or_missing_fn("verum_mutex_lock")?;
        let mutex_unlock = module
            .get_function("verum_mutex_unlock")
            .or_missing_fn("verum_mutex_unlock")?;
        let join_fn = self.get_or_declare_fn(
            module,
            "verum_thread_join",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        let dealloc_fn = self.get_or_declare_fn(
            module,
            "verum_dealloc",
            void_type.fn_type(&[ptr_type.into(), i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let join_loop = ctx.append_basic_block(func, "join_loop");
        let join_done = ctx.append_basic_block(func, "join_done");

        builder.position_at_end(entry);
        let pool_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let pool_ptr = builder
            .build_int_to_ptr(pool_i64, ptr_type, "pool_ptr")
            .or_llvm_err()?;

        // Set shutdown=1 at offset 64
        // SAFETY: GEP into the pool struct at offset 64 (shutdown flag) to signal worker threads to exit
        let shutdown_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(64, false)], "sd_p")
                .or_llvm_err()?
        };
        // Lock, broadcast condvar, unlock to wake workers
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let mtx_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(40, false)], "mtx_p")
                .or_llvm_err()?
        };
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let cv_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(44, false)], "cv_p")
                .or_llvm_err()?
        };
        builder
            .build_call(mutex_lock, &[mtx_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_store(shutdown_p, i64_type.const_int(1, false))
            .or_llvm_err()?;

        builder
            .build_call(cond_broadcast, &[cv_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_call(mutex_unlock, &[mtx_p.into()], "")
            .or_llvm_err()?;

        // Load num_workers and thread_ptrs
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let nw_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(56, false)], "nw_p")
                .or_llvm_err()?
        };
        let num_workers = builder
            .build_load(i64_type, nw_p, "nw")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let tp_p = unsafe {
            builder
                .build_gep(i8_type, pool_ptr, &[i64_type.const_int(48, false)], "tp_p")
                .or_llvm_err()?
        };
        let threads_i64 = builder
            .build_load(i64_type, tp_p, "ti64")
            .or_llvm_err()?
            .into_int_value();
        let threads_ptr = builder
            .build_int_to_ptr(threads_i64, ptr_type, "threads_ptr")
            .or_llvm_err()?;

        builder
            .build_unconditional_branch(join_loop)
            .or_llvm_err()?;

        // join_loop: for i in 0..num_workers { join(threads[i]); }
        builder.position_at_end(join_loop);
        let i_phi = builder.build_phi(i64_type, "i").or_llvm_err()?;
        i_phi.add_incoming(&[(&i64_type.const_zero(), entry)]);
        let i_val = i_phi.as_basic_value().into_int_value();
        let done = builder
            .build_int_compare(IntPredicate::SGE, i_val, num_workers, "done")
            .or_llvm_err()?;
        let join_body = ctx.append_basic_block(func, "join_body");
        builder
            .build_conditional_branch(done, join_done, join_body)
            .or_llvm_err()?;

        builder.position_at_end(join_body);
        let off = builder
            .build_int_mul(i_val, i64_type.const_int(8, false), "off")
            .or_llvm_err()?;
        // SAFETY: GEP into a struct or object at a fixed slot offset; the object was allocated with the expected layout
        let slot = unsafe {
            builder
                .build_gep(i8_type, threads_ptr, &[off], "slot")
                .or_llvm_err()?
        };
        let tid = builder
            .build_load(i64_type, slot, "tid")
            .or_llvm_err()?
            .into_int_value();
        builder
            .build_call(join_fn, &[tid.into()], "")
            .or_llvm_err()?;
        let next_i = builder
            .build_int_add(i_val, i64_type.const_int(1, false), "ni")
            .or_llvm_err()?;
        i_phi.add_incoming(&[(&next_i, join_body)]);
        builder
            .build_unconditional_branch(join_loop)
            .or_llvm_err()?;

        // join_done: dealloc everything
        builder.position_at_end(join_done);
        // Dealloc queue
        let queue_i64 = builder
            .build_load(i64_type, pool_ptr, "qi64")
            .or_llvm_err()?
            .into_int_value();
        let queue_ptr = builder
            .build_int_to_ptr(queue_i64, ptr_type, "qp")
            .or_llvm_err()?;
        builder
            .build_call(
                dealloc_fn,
                &[queue_ptr.into(), i64_type.const_int(POOL_QUEUE_CAPACITY * POOL_ENTRY_BYTES, false).into()],
                "",
            )
            .or_llvm_err()?;
        // Dealloc threads
        let tsz = builder
            .build_int_mul(num_workers, i64_type.const_int(8, false), "tsz")
            .or_llvm_err()?;
        builder
            .build_call(dealloc_fn, &[threads_ptr.into(), tsz.into()], "")
            .or_llvm_err()?;
        // Dealloc pool (80 bytes: includes not_full condvar at offset 72)
        builder
            .build_call(
                dealloc_fn,
                &[pool_ptr.into(), i64_type.const_int(80, false).into()],
                "",
            )
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_pool_global() -> i64
    /// Lazy-init global pool using CAS pattern.
    fn emit_pool_global(
        &self, module: &Module<'ctx>,
        intrinsics: &super::native_intrinsic::NativeIntrinsicImplementations<'ctx>,
    ) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _ptr_type = ctx.ptr_type(AddressSpace::default());

        let func =
            self.get_or_declare_fn(module, "verum_pool_global", i64_type.fn_type(&[], false));
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let Some(ncpu_fn) = intrinsics.get("num_cpus") else {
            let builder = ctx.create_builder();
            builder.position_at_end(ctx.append_basic_block(func, "unsupported_cpu_query"));
            self.emit_runtime_failure(module, &builder,
                "Global worker pool requires an available processor-count implementation")?;
            return Ok(());
        };

        // Global variable for the pool pointer
        let global_pool = if let Some(g) = module.get_global("__verum_global_pool") {
            g
        } else {
            let g = module.add_global(i64_type, None, "__verum_global_pool");
            g.set_initializer(&i64_type.const_zero());
            g
        };

        let create_fn = self.get_or_declare_fn(
            module,
            "verum_pool_create",
            i64_type.fn_type(&[i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let create_bb = ctx.append_basic_block(func, "create");
        let done_bb = ctx.append_basic_block(func, "done");

        builder.position_at_end(entry);
        let gp = global_pool.as_pointer_value();
        let cur = builder
            .build_load(i64_type, gp, "cur")
            .or_llvm_err()?
            .into_int_value();
        let is_null = builder
            .build_int_compare(IntPredicate::EQ, cur, i64_type.const_zero(), "is_null")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_null, create_bb, done_bb)
            .or_llvm_err()?;

        // create: CAS(global, 0, new_pool)
        builder.position_at_end(create_bb);
        // CPU count via the ONE authority (AOT-NUM-CPUS-LEG-1) — the
        // previous inline sysconf here was ALSO a no-libc violation on
        // Linux (libc sysconf symbol); verum_num_cpus does libSystem
        // sysconf on darwin and a direct sched_getaffinity syscall on
        // Linux. Pool sizing keeps its own [2, 64] clamp.
        let num_cpus = {
            let ncpu = builder
                .build_call(ncpu_fn, &[], "ncpu")
                .or_llvm_err()?
                .basic_value_or("expected basic value")?
                .into_int_value();
            // Clamp: min 2, max 64
            let min_2 = builder
                .build_int_compare(IntPredicate::SLT, ncpu, i64_type.const_int(2, false), "lt2")
                .or_llvm_err()?;
            let clamped_low: verum_llvm::values::IntValue = builder
                .build_select(min_2, i64_type.const_int(2, false), ncpu, "cl")
                .or_llvm_err()?
                .into_int_value();
            let max_64 = builder
                .build_int_compare(
                    IntPredicate::SGT,
                    clamped_low,
                    i64_type.const_int(64, false),
                    "gt64",
                )
                .or_llvm_err()?;
            let result: verum_llvm::values::IntValue = builder
                .build_select(max_64, i64_type.const_int(64, false), clamped_low, "ch")
                .or_llvm_err()?
                .into_int_value();
            result
        };
        let new_pool = builder
            .build_call(create_fn, &[num_cpus.into()], "new_pool")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        // CAS: if still 0, store new_pool
        let cas = builder
            .build_cmpxchg(
                gp,
                i64_type.const_zero(),
                new_pool,
                verum_llvm::AtomicOrdering::AcquireRelease,
                verum_llvm::AtomicOrdering::Acquire,
            )
            .or_llvm_err()?;
        let success = builder
            .build_extract_value(cas, 1, "ok")
            .or_llvm_err()?
            .into_int_value();
        // If CAS failed, another thread already created it — destroy ours
        let cas_ok = ctx.append_basic_block(func, "cas_ok");
        let cas_fail = ctx.append_basic_block(func, "cas_fail");
        builder
            .build_conditional_branch(success, cas_ok, cas_fail)
            .or_llvm_err()?;

        builder.position_at_end(cas_ok);
        builder.build_unconditional_branch(done_bb).or_llvm_err()?;

        builder.position_at_end(cas_fail);
        // Destroy the pool we just created (lost the race)
        let destroy_fn = self.get_or_declare_fn(
            module,
            "verum_pool_destroy",
            ctx.void_type().fn_type(&[i64_type.into()], false),
        );
        builder
            .build_call(destroy_fn, &[new_pool.into()], "")
            .or_llvm_err()?;
        builder.build_unconditional_branch(done_bb).or_llvm_err()?;

        // done: load and return current global pool
        builder.position_at_end(done_bb);
        let result = builder
            .build_load(i64_type, gp, "result")
            .or_llvm_err()?
            .into_int_value();
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// Adapt the declaration-owned local/global submission ABIs to one queue.
    fn emit_pool_submissions(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        use verum_vbc::intrinsics::registry::PoolOperation;
        let ctx = self.context;
        let word = ctx.i64_type();
        let global = module.get_function("verum_pool_global").or_missing_fn("verum_pool_global")?;
        let enqueue = module.get_function("verum_pool_enqueue").or_missing_fn("verum_pool_enqueue")?;
        let builder = ctx.create_builder();
        for op in [PoolOperation::Submit, PoolOperation::GlobalSubmit, PoolOperation::Dispatch, PoolOperation::GlobalDispatch, PoolOperation::GlobalDispatchAsync] {
            let params = [word.into(); 3];
            let params = &params[..usize::from(op.parameter_count())];
            let abi = if op.is_dispatch() { ctx.void_type().fn_type(params, false) } else { word.fn_type(params, false) };
            let function = self.get_or_declare_fn(module, &format!("verum_{}", op.name()), abi);
            if function.count_basic_blocks() > 0 { continue; }
            builder.position_at_end(ctx.append_basic_block(function, "entry"));
            let mut arguments = verum_common::List::with_capacity(4);
            if op.is_global_submission() {
                let pool = builder.build_call(global, &[], "pool").or_llvm_err()?.basic_value_or("missing global pool")?;
                arguments.push(pool.into());
            }
            arguments.extend(function.get_param_iter().map(verum_llvm::values::BasicMetadataValueEnum::from));
            arguments.push(ctx.bool_type().const_int(u64::from(!op.is_dispatch()), false).into());
            let receipt = builder.build_call(enqueue, &arguments, "receipt").or_llvm_err()?;
            if op.is_dispatch() {
                builder.build_return(None).or_llvm_err()?;
            } else {
                let receipt = receipt.basic_value_or("missing pool receipt")?;
                builder.build_return(Some(&receipt)).or_llvm_err()?;
            }
        }
        Ok(())
    }

    // ========================================================================
    // Async I/O — submit + poll + syscall wrappers
    // ========================================================================

    fn emit_async_io_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.emit_async_accept(module)?;
        self.emit_async_read(module)?;
        self.emit_async_write(module)?;
        Ok(())
    }

    /// verum_async_accept(engine: i64, listen_fd: i64, timeout: i64) -> i64
    /// Submit listen_fd for READ, poll with timeout, accept if ready.
    fn emit_async_accept(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let func = self.get_or_declare_fn(
            module,
            "verum_async_accept",
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let submit_fn = self.get_or_declare_fn(
            module,
            "verum_io_submit",
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false),
        );
        let poll_fn = self.get_or_declare_fn(
            module,
            "verum_io_poll",
            i64_type.fn_type(
                &[
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                ],
                false,
            ),
        );
        let accept_fn = self.get_or_declare_fn(
            module,
            "accept",
            i64_type.fn_type(&[i64_type.into(), ptr_type.into(), ptr_type.into()], false),
        );
        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let poll_ok = ctx.append_basic_block(func, "poll_ok");
        let ret_err = ctx.append_basic_block(func, "ret_err");

        builder.position_at_end(entry);
        let engine = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let listen_fd = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let timeout = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();

        // Submit listen_fd for READ (events=1)
        builder
            .build_call(
                submit_fn,
                &[
                    engine.into(),
                    listen_fd.into(),
                    i64_type.const_int(1, false).into(),
                ],
                "",
            )
            .or_llvm_err()?;

        // Allocate result buffer for 1 kevent (32 bytes)
        let result_buf = builder
            .build_call(alloc_fn, &[i64_type.const_int(32, false).into()], "rbuf")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        let result_i64 = builder
            .build_ptr_to_int(result_buf, i64_type, "ri64")
            .or_llvm_err()?;

        // Poll with timeout
        let count = builder
            .build_call(
                poll_fn,
                &[
                    engine.into(),
                    result_i64.into(),
                    i64_type.const_int(1, false).into(),
                    timeout.into(),
                ],
                "count",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let ready = builder
            .build_int_compare(IntPredicate::SGT, count, i64_type.const_zero(), "ready")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(ready, poll_ok, ret_err)
            .or_llvm_err()?;

        // poll_ok: accept the connection.  call_native_i64 handles
        // the i32 fd → i64 sext for POSIX accept's `int` return.
        builder.position_at_end(poll_ok);
        let cfd = self.call_native_i64(
            &builder,
            accept_fn,
            &[
                listen_fd.into(),
                ptr_type.const_null().into(),
                ptr_type.const_null().into(),
            ],
            "cfd",
        )?;
        builder.build_return(Some(&cfd)).or_llvm_err()?;

        // ret_err: return -1
        builder.position_at_end(ret_err);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;
        Ok(())
    }

    /// verum_async_read(engine: i64, fd: i64, buf: i64, len: i64, timeout: i64) -> i64
    /// Submit fd for READ, poll, then read().
    fn emit_async_read(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let func = self.get_or_declare_fn(
            module,
            "verum_async_read",
            i64_type.fn_type(
                &[
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                ],
                false,
            ),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let submit_fn = self.get_or_declare_fn(
            module,
            "verum_io_submit",
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false),
        );
        let poll_fn = self.get_or_declare_fn(
            module,
            "verum_io_poll",
            i64_type.fn_type(
                &[
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                ],
                false,
            ),
        );
        // **No libc** (per `docs/architecture/no-libc-architecture.md`):
        // route through `verum_internal_read` wrapper which dispatches
        // to direct syscall on Linux / libSystem on macOS / kernel32+
        // ntdll on Windows.  Pre-fix this site declared bare `read`
        // with i64 ABI, conflicting with `runtime.rs::libsys_extern`'s
        // POSIX-correct `read(i32, ptr, i64) -> i64` declaration —
        // visible as "Call parameter type does not match function
        // signature!" verifier errors (#96).
        let read_fn = self.get_or_declare_fn(
            module,
            "verum_internal_read",
            i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
        );
        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let poll_ok = ctx.append_basic_block(func, "poll_ok");
        let ret_err = ctx.append_basic_block(func, "ret_err");

        builder.position_at_end(entry);
        let engine = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let fd = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let buf_i64 = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();
        let len = func
            .get_nth_param(3)
            .or_internal("missing param 3")?
            .into_int_value();
        let timeout = func
            .get_nth_param(4)
            .or_internal("missing param 4")?
            .into_int_value();

        // Submit fd for READ (events=1)
        builder
            .build_call(
                submit_fn,
                &[
                    engine.into(),
                    fd.into(),
                    i64_type.const_int(1, false).into(),
                ],
                "",
            )
            .or_llvm_err()?;

        // Alloc result buffer for poll (32 bytes for 1 kevent)
        let result_buf = builder
            .build_call(alloc_fn, &[i64_type.const_int(32, false).into()], "rbuf")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        let result_i64 = builder
            .build_ptr_to_int(result_buf, i64_type, "ri64")
            .or_llvm_err()?;

        // Poll
        let count = builder
            .build_call(
                poll_fn,
                &[
                    engine.into(),
                    result_i64.into(),
                    i64_type.const_int(1, false).into(),
                    timeout.into(),
                ],
                "count",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let ready = builder
            .build_int_compare(IntPredicate::SGT, count, i64_type.const_zero(), "ready")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(ready, poll_ok, ret_err)
            .or_llvm_err()?;

        // poll_ok: read().  call_native_i64 handles the i64 fd → i32
        // POSIX truncation if `read` was declared with native i32 fd.
        builder.position_at_end(poll_ok);
        let buf_ptr = builder
            .build_int_to_ptr(buf_i64, ptr_type, "buf_ptr")
            .or_llvm_err()?;
        let bytes_read = self.call_native_i64(
            &builder,
            read_fn,
            &[fd.into(), buf_ptr.into(), len.into()],
            "nread",
        )?;
        builder.build_return(Some(&bytes_read)).or_llvm_err()?;

        // ret_err: return -1
        builder.position_at_end(ret_err);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;
        Ok(())
    }

    /// verum_async_write(engine: i64, fd: i64, buf: i64, len: i64, timeout: i64) -> i64
    /// Submit fd for WRITE, poll, then write().
    fn emit_async_write(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let func = self.get_or_declare_fn(
            module,
            "verum_async_write",
            i64_type.fn_type(
                &[
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                ],
                false,
            ),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let submit_fn = self.get_or_declare_fn(
            module,
            "verum_io_submit",
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false),
        );
        let poll_fn = self.get_or_declare_fn(
            module,
            "verum_io_poll",
            i64_type.fn_type(
                &[
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                ],
                false,
            ),
        );
        // **No libc**: route through `verum_internal_write` wrapper.
        // See note at the analogous `verum_internal_read` site.
        let write_fn = self.get_or_declare_fn(
            module,
            "verum_internal_write",
            i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
        );
        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let poll_ok = ctx.append_basic_block(func, "poll_ok");
        let ret_err = ctx.append_basic_block(func, "ret_err");

        builder.position_at_end(entry);
        let engine = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let fd = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let buf_i64 = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();
        let len = func
            .get_nth_param(3)
            .or_internal("missing param 3")?
            .into_int_value();
        let timeout = func
            .get_nth_param(4)
            .or_internal("missing param 4")?
            .into_int_value();

        // Submit fd for WRITE (events=2)
        builder
            .build_call(
                submit_fn,
                &[
                    engine.into(),
                    fd.into(),
                    i64_type.const_int(2, false).into(),
                ],
                "",
            )
            .or_llvm_err()?;

        // Alloc result buffer for poll
        let result_buf = builder
            .build_call(alloc_fn, &[i64_type.const_int(32, false).into()], "rbuf")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        let result_i64 = builder
            .build_ptr_to_int(result_buf, i64_type, "ri64")
            .or_llvm_err()?;

        // Poll
        let count = builder
            .build_call(
                poll_fn,
                &[
                    engine.into(),
                    result_i64.into(),
                    i64_type.const_int(1, false).into(),
                    timeout.into(),
                ],
                "count",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let ready = builder
            .build_int_compare(IntPredicate::SGT, count, i64_type.const_zero(), "ready")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(ready, poll_ok, ret_err)
            .or_llvm_err()?;

        // poll_ok: write().
        builder.position_at_end(poll_ok);
        let buf_ptr = builder
            .build_int_to_ptr(buf_i64, ptr_type, "buf_ptr")
            .or_llvm_err()?;
        let bytes_written = self.call_native_i64(
            &builder,
            write_fn,
            &[fd.into(), buf_ptr.into(), len.into()],
            "nwrite",
        )?;
        builder.build_return(Some(&bytes_written)).or_llvm_err()?;

        // ret_err: return -1
        builder.position_at_end(ret_err);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // Generators — stackful coroutines via threads + mutex/condvar
    // ========================================================================
    //

    // VerumGenerator layout (112 bytes):
    //  offset 0: gen_func (i64 — function pointer)
    //  offset 8: gen_arg (i64)
    //  offset 16: num_args (i64)
    //  offset 24: args_ptr (i64 — ptr to args array)
    //  offset 32: value (i64 — yielded/returned value)
    //  offset 40: status (i64 — 0=created, 1=running, 2=yielded, 3=completed)
    //  offset 48: GenMutex lock (i32 atomic)
    //  offset 52: GenCondVar cv_caller (i32)
    //  offset 56: GenCondVar cv_gen (i32)
    //  offset 64: thread_handle (i64 — pthread/thread id)

    fn emit_generators_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.emit_gen_create(module)?;
        self.emit_gen_yield_decl(module)?;
        self.emit_gen_next(module)?;
        self.emit_gen_has_next(module)?;
        self.emit_gen_next_maybe(module)?;
        self.emit_gen_close(module)?;
        Ok(())
    }

    /// verum_gen_create(func: i64, num_args: i64, args: ptr) -> i64
    /// Alloc 112 bytes, zero-init, store func/num_args, copy args, spawn thread.
    fn emit_gen_create(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let _i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into(), ptr_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_gen_create", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let memcpy_fn = super::runtime::RuntimeLowering::new(ctx).get_or_declare_memcpy(module);
        let gen_mtx_init_fn = self.get_or_declare_fn(
            module,
            "gen_mtx_init",
            ctx.void_type().fn_type(&[ptr_type.into()], false),
        );
        let gen_cv_init_fn = self.get_or_declare_fn(
            module,
            "gen_cv_init",
            ctx.void_type().fn_type(&[ptr_type.into()], false),
        );
        // Use pthread_create directly (NOT verum_thread_spawn which detaches!)
        // Generators need joinable threads for gen_close → pthread_join
        let pthread_create_fn = self.get_or_declare_fn(
            module,
            "pthread_create",
            // POSIX: int pthread_create(...) — i32 return. The FFI
            // declaration (core/sys/darwin/libsystem.vr) already says
            // Int32; an i64 here collides at the module level (#46).
            ctx.i32_type().fn_type(
                &[
                    ptr_type.into(),
                    ptr_type.into(),
                    ptr_type.into(),
                    ptr_type.into(),
                ],
                false,
            ),
        );

        // gen_thread_entry has signature void*(void*) — matches pthread entry
        let gen_thread_entry_fn = self.get_or_declare_fn(
            module,
            "gen_thread_entry",
            ptr_type.fn_type(&[ptr_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let copy_args = ctx.append_basic_block(func, "copy_args");
        let no_args = ctx.append_basic_block(func, "no_args");
        let spawn = ctx.append_basic_block(func, "spawn");
        builder.position_at_end(entry);

        let fn_ptr = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let num_args = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let args = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_pointer_value();

        // VerumGenerator: 64 bytes (verified with sizeof)
        //  0: func_ptr, 8: num_args, 16: args, 24: yielded_value,
        //  32: status, 40: mtx(i32), 44: cv_caller(i32), 48: cv_gen(i32), 56: thread(ptr)

        // Alloc 64 bytes, zero-init
        let gen_ptr = builder
            .build_call(alloc_fn, &[i64_type.const_int(64, false).into()], "gen")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_memset(
                gen_ptr,
                1,
                i8_type.const_zero(),
                i64_type.const_int(64, false),
            )
            .or_llvm_err()?;

        // Store func at offset 0
        builder.build_store(gen_ptr, fn_ptr).or_llvm_err()?;

        // Store num_args at offset 8
        // SAFETY: GEP into the 64-byte generator struct at offset 8 (num_args field)
        let nargs_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(8, false)], "nargs_p")
                .or_llvm_err()?
        };
        builder.build_store(nargs_p, num_args).or_llvm_err()?;

        // Init GenMutex at offset 40, GenCondVar cv_caller at offset 44, cv_gen at offset 48
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let mutex_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(40, false)], "mtx_p")
                .or_llvm_err()?
        };
        builder
            .build_call(gen_mtx_init_fn, &[mutex_p.into()], "")
            .or_llvm_err()?;
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let cv_caller_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(44, false)], "cv_c_p")
                .or_llvm_err()?
        };
        builder
            .build_call(gen_cv_init_fn, &[cv_caller_p.into()], "")
            .or_llvm_err()?;
        // SAFETY: GEP into the generator struct at offset 48 (cv_gen condvar)
        let cv_gen_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(48, false)], "cv_g_p")
                .or_llvm_err()?
        };
        builder
            .build_call(gen_cv_init_fn, &[cv_gen_p.into()], "")
            .or_llvm_err()?;

        // Copy args if num_args > 0
        let has_args = builder
            .build_int_compare(
                IntPredicate::SGT,
                num_args,
                i64_type.const_zero(),
                "has_args",
            )
            .or_llvm_err()?;
        builder
            .build_conditional_branch(has_args, copy_args, no_args)
            .or_llvm_err()?;

        // copy_args: alloc num_args*8, memcpy, store at offset 16 (args ptr)
        builder.position_at_end(copy_args);
        let args_sz = builder
            .build_int_mul(num_args, i64_type.const_int(8, false), "asz")
            .or_llvm_err()?;
        let args_copy = builder
            .build_call(alloc_fn, &[args_sz.into()], "acpy")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_call(
                memcpy_fn,
                &[args_copy.into(), args.into(), args_sz.into()],
                "",
            )
            .or_llvm_err()?;
        let args_i64 = builder
            .build_ptr_to_int(args_copy, i64_type, "ai64")
            .or_llvm_err()?;
        // SAFETY: GEP into the generator struct at offset 16 (args_ptr field) to store copied arguments
        let argsp_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(16, false)], "argsp")
                .or_llvm_err()?
        };
        builder.build_store(argsp_p, args_i64).or_llvm_err()?;
        builder.build_unconditional_branch(spawn).or_llvm_err()?;

        // no_args: just continue
        builder.position_at_end(no_args);
        builder.build_unconditional_branch(spawn).or_llvm_err()?;

        // spawn: call pthread_create(&tid, NULL, gen_thread_entry, gen_ptr)
        builder.position_at_end(spawn);
        let gen_i64 = builder
            .build_ptr_to_int(gen_ptr, i64_type, "gi64")
            .or_llvm_err()?;

        // Alloc tid on stack for pthread_create
        let tid_alloca = builder.build_alloca(i64_type, "tid_slot").or_llvm_err()?;
        builder
            .build_store(tid_alloca, i64_type.const_zero())
            .or_llvm_err()?;

        builder
            .build_call(
                pthread_create_fn,
                &[
                    tid_alloca.into(),
                    ptr_type.const_null().into(),
                    gen_thread_entry_fn
                        .as_global_value()
                        .as_pointer_value()
                        .into(),
                    gen_ptr.into(),
                ],
                "",
            )
            .or_llvm_err()?;

        // Load tid, store at offset 56 (thread field)
        let tid = builder
            .build_load(i64_type, tid_alloca, "tid")
            .or_llvm_err()?;
        // SAFETY: GEP into the generator struct at offset 56 (thread handle)
        let th_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(56, false)], "th_p")
                .or_llvm_err()?
        };
        builder.build_store(th_p, tid).or_llvm_err()?;

        builder.build_return(Some(&gen_i64)).or_llvm_err()?;
        Ok(())
    }

    /// verum_gen_yield — declared as extern (C body needs _Thread_local)
    fn emit_gen_yield_decl(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let void_type = ctx.void_type();
        if module.get_function("verum_gen_yield").is_none() {
            module.add_function(
                "verum_gen_yield",
                void_type.fn_type(&[i64_type.into()], false),
                None,
            );
        }
        Ok(())
    }

    /// verum_gen_next(handle: i64) -> i64
    /// Lock, set status=1, signal cv_gen, wait on cv_caller, load value, unlock.
    fn emit_gen_next(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_gen_next", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        // Generator uses GenMutex/GenCondVar (NOT VerumMutex/VerumCondVar!)
        // Different protocol: gen_mtx_lock/gen_cv_wait vs verum_mutex_lock/verum_cond_wait
        let gen_lock_fn = self.get_or_declare_fn(
            module,
            "gen_mtx_lock",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let gen_unlock_fn = self.get_or_declare_fn(
            module,
            "gen_mtx_unlock",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let gen_signal_fn = self.get_or_declare_fn(
            module,
            "gen_cv_signal",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let gen_wait_fn = self.get_or_declare_fn(
            module,
            "gen_cv_wait",
            void_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let wait_loop = ctx.append_basic_block(func, "wait_loop");
        let done = ctx.append_basic_block(func, "done");
        builder.position_at_end(entry);

        let handle = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let gen_ptr = builder
            .build_int_to_ptr(handle, ptr_type, "gen")
            .or_llvm_err()?;

        // VerumGenerator offsets (verified with offsetof):
        //  0: func_ptr, 8: num_args, 16: args, 24: yielded_value,
        //  32: status, 40: mtx, 44: cv_caller, 48: cv_gen, 56: thread

        // Lock GenMutex at offset 40
        // SAFETY: GEP into the generator struct at offset 40 (mutex)
        let mutex_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(40, false)], "mtx")
                .or_llvm_err()?
        };
        builder
            .build_call(gen_lock_fn, &[mutex_p.into()], "")
            .or_llvm_err()?;

        // Set status=1 (GEN_STATUS_RUNNING) at offset 32
        // SAFETY: GEP into the generator struct at offset 32 (status field)
        let status_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(32, false)], "st_p")
                .or_llvm_err()?
        };
        builder
            .build_store(status_p, i64_type.const_int(1, false))
            .or_llvm_err()?;

        // Signal cv_gen at offset 48 (wake generator thread)
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let cv_gen_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(48, false)], "cvg")
                .or_llvm_err()?
        };
        builder
            .build_call(gen_signal_fn, &[cv_gen_p.into()], "")
            .or_llvm_err()?;

        // Wait on cv_caller at offset 44 until status != 1 (yielded or completed)
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let cv_caller_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(44, false)], "cvc")
                .or_llvm_err()?
        };
        builder
            .build_unconditional_branch(wait_loop)
            .or_llvm_err()?;

        builder.position_at_end(wait_loop);
        builder
            .build_call(gen_wait_fn, &[cv_caller_p.into(), mutex_p.into()], "")
            .or_llvm_err()?;
        let status = builder
            .build_load(i64_type, status_p, "st")
            .or_llvm_err()?
            .into_int_value();
        let still_running = builder
            .build_int_compare(
                IntPredicate::EQ,
                status,
                i64_type.const_int(1, false),
                "run",
            )
            .or_llvm_err()?;
        builder
            .build_conditional_branch(still_running, wait_loop, done)
            .or_llvm_err()?;

        // done: check if completed. If status==3, return 0 (caller treats as None).
        // If status==2 (YIELDED), load value normally.
        builder.position_at_end(done);
        let final_status = builder
            .build_load(i64_type, status_p, "fst")
            .or_llvm_err()?
            .into_int_value();
        let is_completed = builder
            .build_int_compare(
                IntPredicate::EQ,
                final_status,
                i64_type.const_int(3, false),
                "comp",
            )
            .or_llvm_err()?;
        let yield_bb = ctx.append_basic_block(func, "yield_val");
        let completed_bb = ctx.append_basic_block(func, "completed_val");
        builder
            .build_conditional_branch(is_completed, completed_bb, yield_bb)
            .or_llvm_err()?;

        builder.position_at_end(yield_bb);
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let value_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(24, false)], "val_p")
                .or_llvm_err()?
        };
        let value = builder
            .build_load(i64_type, value_p, "val")
            .or_llvm_err()?
            .into_int_value();
        builder
            .build_call(gen_unlock_fn, &[mutex_p.into()], "")
            .or_llvm_err()?;
        builder.build_return(Some(&value)).or_llvm_err()?;

        builder.position_at_end(completed_bb);
        builder
            .build_call(gen_unlock_fn, &[mutex_p.into()], "")
            .or_llvm_err()?;
        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;
        Ok(())
    }

    /// verum_gen_has_next(handle: i64) -> i64
    /// Load status, return (status != 3) as i64.
    fn emit_gen_has_next(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_gen_has_next", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let handle = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let gen_ptr = builder
            .build_int_to_ptr(handle, ptr_type, "gen")
            .or_llvm_err()?;

        // Load status at offset 32
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let status_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(32, false)], "st_p")
                .or_llvm_err()?
        };
        let status = builder
            .build_load(i64_type, status_p, "st")
            .or_llvm_err()?
            .into_int_value();

        // return (status != 3) as i64
        let not_completed = builder
            .build_int_compare(IntPredicate::NE, status, i64_type.const_int(3, false), "nc")
            .or_llvm_err()?;
        let result = builder
            .build_int_z_extend(not_completed, i64_type, "res")
            .or_llvm_err()?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_gen_next_maybe(handle: i64, out_tag: ptr, out_value: ptr)
    /// If has_next, call next, store tag=1+value. Else tag=0.
    fn emit_gen_next_maybe(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type =
            void_type.fn_type(&[i64_type.into(), ptr_type.into(), ptr_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_gen_next_maybe", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let has_next_fn = self.get_or_declare_fn(
            module,
            "verum_gen_has_next",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        let next_fn = self.get_or_declare_fn(
            module,
            "verum_gen_next",
            i64_type.fn_type(&[i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let has_bb = ctx.append_basic_block(func, "has");
        let none_bb = ctx.append_basic_block(func, "none");
        builder.position_at_end(entry);

        let handle = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let out_tag = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_pointer_value();
        let out_value = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_pointer_value();

        // Check has_next
        let hn = builder
            .build_call(has_next_fn, &[handle.into()], "hn")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let has = builder
            .build_int_compare(IntPredicate::NE, hn, i64_type.const_zero(), "has")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(has, has_bb, none_bb)
            .or_llvm_err()?;

        // has: call next, then check status to detect completion
        builder.position_at_end(has_bb);
        let val = builder
            .build_call(next_fn, &[handle.into()], "val")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        // After next(), check if the generator completed (status==3 means
        // the value is the completion sentinel, not a real yield)
        let gen_ptr = builder
            .build_int_to_ptr(handle, ptr_type, "gp")
            .or_llvm_err()?;
        // SAFETY: GEP into the generator struct at offset 32 (status field) to check completion
        let status_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(32, false)], "sp2")
                .or_llvm_err()?
        };
        let st = builder
            .build_load(i64_type, status_p, "st2")
            .or_llvm_err()?
            .into_int_value();
        let completed = builder
            .build_int_compare(IntPredicate::EQ, st, i64_type.const_int(3, false), "cmp")
            .or_llvm_err()?;
        let some_bb = ctx.append_basic_block(func, "some");
        builder
            .build_conditional_branch(completed, none_bb, some_bb)
            .or_llvm_err()?;

        builder.position_at_end(some_bb);
        builder
            .build_store(out_tag, i64_type.const_int(1, false))
            .or_llvm_err()?;
        builder.build_store(out_value, val).or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;

        // none: store tag=0
        builder.position_at_end(none_bb);
        builder
            .build_store(out_tag, i64_type.const_zero())
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    /// verum_gen_close(handle: i64)
    /// Set status=3, signal cv_gen, join thread, dealloc.
    fn emit_gen_close(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = void_type.fn_type(&[i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_gen_close", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        // Use GenMutex/GenCondVar functions (NOT VerumMutex!)
        let gen_lock_fn = self.get_or_declare_fn(
            module,
            "gen_mtx_lock",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let gen_unlock_fn = self.get_or_declare_fn(
            module,
            "gen_mtx_unlock",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let gen_signal_fn = self.get_or_declare_fn(
            module,
            "gen_cv_signal",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let pthread_join_fn = self.get_or_declare_fn(
            module,
            "pthread_join",
            // POSIX: int pthread_join(...) — i32 return (#46).
            ctx.i32_type().fn_type(&[ptr_type.into(), ptr_type.into()], false),
        );
        let dealloc_fn = self.get_or_declare_fn(
            module,
            "verum_dealloc",
            void_type.fn_type(&[ptr_type.into(), i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let dealloc_args = ctx.append_basic_block(func, "dealloc_args");
        let finish = ctx.append_basic_block(func, "finish");
        builder.position_at_end(entry);

        let handle = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let gen_ptr = builder
            .build_int_to_ptr(handle, ptr_type, "gen")
            .or_llvm_err()?;

        // VerumGenerator: mtx=40, status=32, cv_gen=48, thread=56

        // Lock GenMutex at offset 40
        // SAFETY: GEP into the generator struct at offset 40 (mutex) for stop
        let mutex_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(40, false)], "mtx")
                .or_llvm_err()?
        };
        builder
            .build_call(gen_lock_fn, &[mutex_p.into()], "")
            .or_llvm_err()?;

        // Set status=3 (GEN_STATUS_COMPLETED) at offset 32
        // SAFETY: GEP into the generator struct at offset 32 (status field) to set COMPLETED
        let status_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(32, false)], "st_p")
                .or_llvm_err()?
        };
        builder
            .build_store(status_p, i64_type.const_int(3, false))
            .or_llvm_err()?;

        // Signal cv_gen at offset 48 to wake generator thread
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let cv_gen_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(48, false)], "cvg")
                .or_llvm_err()?
        };
        builder
            .build_call(gen_signal_fn, &[cv_gen_p.into()], "")
            .or_llvm_err()?;

        // Unlock
        builder
            .build_call(gen_unlock_fn, &[mutex_p.into()], "")
            .or_llvm_err()?;

        // Join thread — load pthread_t from offset 56
        // SAFETY: GEP into the 64-byte generator struct at offset 56 (thread handle)
        let th_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(56, false)], "th_p")
                .or_llvm_err()?
        };
        let th = builder
            .build_load(ptr_type, th_p, "th")
            .or_llvm_err()?
            .into_pointer_value();
        builder
            .build_call(
                pthread_join_fn,
                &[th.into(), ptr_type.const_null().into()],
                "",
            )
            .or_llvm_err()?;

        // Dealloc args array if present (offset 24)
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let argsp_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(24, false)], "argsp")
                .or_llvm_err()?
        };
        let args_i64 = builder
            .build_load(i64_type, argsp_p, "args_i64")
            .or_llvm_err()?
            .into_int_value();
        let has_args = builder
            .build_int_compare(IntPredicate::NE, args_i64, i64_type.const_zero(), "ha")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(has_args, dealloc_args, finish)
            .or_llvm_err()?;

        // dealloc_args: free args array
        builder.position_at_end(dealloc_args);
        let args_ptr = builder
            .build_int_to_ptr(args_i64, ptr_type, "aptr")
            .or_llvm_err()?;
        // SAFETY: GEP into the generator/coroutine state struct at offset 16 to read the argument count; the struct layout is defined by the coroutine ABI
        let nargs_p = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(16, false)], "nap")
                .or_llvm_err()?
        };
        let nargs = builder
            .build_load(i64_type, nargs_p, "na")
            .or_llvm_err()?
            .into_int_value();
        let args_sz = builder
            .build_int_mul(nargs, i64_type.const_int(8, false), "asz")
            .or_llvm_err()?;
        builder
            .build_call(dealloc_fn, &[args_ptr.into(), args_sz.into()], "")
            .or_llvm_err()?;
        builder.build_unconditional_branch(finish).or_llvm_err()?;

        // finish: dealloc generator struct
        builder.position_at_end(finish);
        builder
            .build_call(
                dealloc_fn,
                &[gen_ptr.into(), i64_type.const_int(112, false).into()],
                "",
            )
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // Threading — LLVM IR bodies for spawn/join/is_done
    // ========================================================================
    //

    // VerumThread layout (48 bytes used, full struct ~80 bytes):
    //  offset 0: func_ptr (i64)
    //  offset 8: arg (i64)
    //  offset 16: result (i64)
    //  offset 24: done (i64 atomic — 0=running, 1=done)
    //  offset 32: VerumMutex (i32)
    //  offset 36: VerumCondVar (i32)
    //  offset 40: thread_id (i64 — platform thread handle)

    fn emit_threading_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.emit_thread_spawn_ir(module)?;
        self.emit_thread_join_ir(module)?;
        self.emit_thread_is_done_ir(module)?;
        // NOTE: `emit_thread_spawn_multi_decl` removed — declared the
        // stale 3-arg `(i64, ptr, i32) -> i64` ABI which collided with
        // the current 1-arg packed-pointer trampoline emitted by
        // `emit_thread_spawn_multi_ir` (line ~18915, `(i64) -> i64`).
        // Both decls hit the LLVM module, the signature-mismatch gate
        // surfaced the conflict, and AOT crashed at the first call
        // site that picked the wrong shape.  Trampoline body emission
        // remains in `emit_thread_spawn_multi_ir` (called from line
        // ~656 via the runtime-IR setup chain).  Task #19 (memory §G)
        // close-out for the verum_thread_spawn_multi family.
        Ok(())
    }

    /// verum_thread_spawn(func: i64, arg: i64) -> i64
    /// Alloc 48-byte thread struct, store func+arg, init sync, pthread_create.
    fn emit_thread_spawn_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_thread_spawn", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let mutex_init_fn = self.get_or_declare_fn(
            module,
            "verum_mutex_init",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let cond_init_fn = self.get_or_declare_fn(
            module,
            "verum_cond_init",
            void_type.fn_type(&[ptr_type.into()], false),
        );

        // Declare pthread_create (extern) and entry trampoline
        let pthread_create_fn = self.get_or_declare_fn(
            module,
            "pthread_create",
            // POSIX: int pthread_create(...) — i32 return. The FFI
            // declaration (core/sys/darwin/libsystem.vr) already says
            // Int32; an i64 here collides at the module level (#46).
            ctx.i32_type().fn_type(
                &[
                    ptr_type.into(),
                    ptr_type.into(),
                    ptr_type.into(),
                    ptr_type.into(),
                ],
                false,
            ),
        );
        let trampoline_fn = self.get_or_declare_fn(
            module,
            "verum_thread_entry_darwin",
            ptr_type.fn_type(&[ptr_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let fn_ptr = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let arg = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        // VerumThread struct layout (verified with offsetof):
        //  offset 0: done (i32 atomic, 4 bytes)
        //  offset 8: result (i64, 8 bytes)
        //  offset 16: join_mutex (i32, 4 bytes)
        //  offset 20: join_cond (i32, 4 bytes)
        //  offset 24: func (i64/ptr, 8 bytes)
        //  offset 32: arg (i64, 8 bytes)
        //  Total: 40 bytes

        // Alloc 40 bytes, zero-init
        let th_ptr = builder
            .build_call(alloc_fn, &[i64_type.const_int(40, false).into()], "th")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder
            .build_memset(
                th_ptr,
                1,
                i8_type.const_zero(),
                i64_type.const_int(40, false),
            )
            .or_llvm_err()?;

        // Store func at offset 24
        // SAFETY: GEP into the 40-byte thread struct at offset 24 (func_ptr field)
        let func_p = unsafe {
            builder
                .build_gep(i8_type, th_ptr, &[i64_type.const_int(24, false)], "func_p")
                .or_llvm_err()?
        };
        builder.build_store(func_p, fn_ptr).or_llvm_err()?;

        // Store arg at offset 32
        // SAFETY: GEP into the 40-byte thread struct at offset 32 (arg field)
        let arg_p = unsafe {
            builder
                .build_gep(i8_type, th_ptr, &[i64_type.const_int(32, false)], "arg_p")
                .or_llvm_err()?
        };
        builder.build_store(arg_p, arg).or_llvm_err()?;

        // Init mutex at offset 16
        // SAFETY: GEP into the 40-byte thread struct at offset 16 (join_mutex)
        let mutex_p = unsafe {
            builder
                .build_gep(i8_type, th_ptr, &[i64_type.const_int(16, false)], "mtx_p")
                .or_llvm_err()?
        };
        builder
            .build_call(mutex_init_fn, &[mutex_p.into()], "")
            .or_llvm_err()?;

        // Init condvar at offset 20
        // SAFETY: GEP into the 40-byte thread struct at offset 20 (join_condvar)
        let cv_p = unsafe {
            builder
                .build_gep(i8_type, th_ptr, &[i64_type.const_int(20, false)], "cv_p")
                .or_llvm_err()?
        };
        builder
            .build_call(cond_init_fn, &[cv_p.into()], "")
            .or_llvm_err()?;

        // pthread_create — pass th_ptr as arg, trampoline as entry
        let tid_alloca = builder.build_alloca(i64_type, "tid_slot").or_llvm_err()?;
        builder
            .build_store(tid_alloca, i64_type.const_zero())
            .or_llvm_err()?;

        builder
            .build_call(
                pthread_create_fn,
                &[
                    tid_alloca.into(),
                    ptr_type.const_null().into(),
                    trampoline_fn.as_global_value().as_pointer_value().into(),
                    th_ptr.into(),
                ],
                "",
            )
            .or_llvm_err()?;

        // Return thread struct as i64
        let result = builder
            .build_ptr_to_int(th_ptr, i64_type, "res")
            .or_llvm_err()?;
        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_thread_join(thread: i64) -> i64
    /// Lock, while !done cond_wait, unlock. Load result. pthread_join. Return result.
    fn emit_thread_join_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_thread_join", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_lock_fn = self.get_or_declare_fn(
            module,
            "verum_mutex_lock",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let mutex_unlock_fn = self.get_or_declare_fn(
            module,
            "verum_mutex_unlock",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let cond_wait_fn = self.get_or_declare_fn(
            module,
            "verum_cond_wait",
            void_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
        );
        let pthread_join_fn = self.get_or_declare_fn(
            module,
            "pthread_join",
            // POSIX: int pthread_join(...) — i32 return (#46).
            ctx.i32_type().fn_type(&[ptr_type.into(), ptr_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let check_bb = ctx.append_basic_block(func, "check");
        let wait_bb = ctx.append_basic_block(func, "wait");
        let done_bb = ctx.append_basic_block(func, "done");
        builder.position_at_end(entry);

        let th_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let th_ptr = builder
            .build_int_to_ptr(th_i64, ptr_type, "th")
            .or_llvm_err()?;

        // VerumThread offsets: done=0, result=8, mutex=16, condvar=20, func=24, arg=32

        // Lock mutex at offset 16
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let mutex_p = unsafe {
            builder
                .build_gep(i8_type, th_ptr, &[i64_type.const_int(16, false)], "mtx")
                .or_llvm_err()?
        };
        builder
            .build_call(mutex_lock_fn, &[mutex_p.into()], "")
            .or_llvm_err()?;

        // Condvar at offset 20
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let cv_p = unsafe {
            builder
                .build_gep(i8_type, th_ptr, &[i64_type.const_int(20, false)], "cv")
                .or_llvm_err()?
        };

        // Done flag at offset 0 (i32 atomic, but we load i64 and mask)
        let done_p = th_ptr; // offset 0
        builder.build_unconditional_branch(check_bb).or_llvm_err()?;

        // check: atomic load done (i32 at offset 0) with acquire ordering
        builder.position_at_end(check_bb);
        let i32_type = ctx.i32_type();
        let done_val = builder
            .build_load(i32_type, done_p, "dv")
            .or_llvm_err()?
            .into_int_value();
        // NOTE: This load should be atomic acquire. LLVM's load instruction
        // with non-atomic ordering may not see the release store from thread_entry.
        // The verum_cond_wait call provides the memory barrier, so after waking
        // from cond_wait, the done flag should be visible. The first check
        // before any wait might miss it, but the loop handles that correctly.
        let is_done = builder
            .build_int_compare(IntPredicate::NE, done_val, i32_type.const_zero(), "id")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_done, done_bb, wait_bb)
            .or_llvm_err()?;

        // wait: cond_wait, then go back to check
        builder.position_at_end(wait_bb);
        builder
            .build_call(cond_wait_fn, &[cv_p.into(), mutex_p.into()], "")
            .or_llvm_err()?;
        builder.build_unconditional_branch(check_bb).or_llvm_err()?;

        // done: unlock, load result, pthread_join, return
        builder.position_at_end(done_bb);
        builder
            .build_call(mutex_unlock_fn, &[mutex_p.into()], "")
            .or_llvm_err()?;

        // Load result at offset 8
        // SAFETY: GEP into the 40-byte thread struct at offset 8 (result field)
        let result_p = unsafe {
            builder
                .build_gep(i8_type, th_ptr, &[i64_type.const_int(8, false)], "res_p")
                .or_llvm_err()?
        };
        let result = builder
            .build_load(i64_type, result_p, "res")
            .or_llvm_err()?
            .into_int_value();

        // Note: C thread_spawn uses pthread_detach, so no pthread_join needed.
        // But if LLVM IR spawned the thread without detach, we'd need to join.
        // For compatibility with C entry trampoline (which sets done+signals condvar),
        // we skip pthread_join (thread is detached).
        let tid = i64_type.const_zero(); // placeholder
        let tid_ptr = builder
            .build_int_to_ptr(tid, ptr_type, "tid_ptr")
            .or_llvm_err()?;
        builder
            .build_call(
                pthread_join_fn,
                &[tid_ptr.into(), ptr_type.const_null().into()],
                "",
            )
            .or_llvm_err()?;

        builder.build_return(Some(&result)).or_llvm_err()?;
        Ok(())
    }

    /// verum_thread_is_done(thread: i64) -> i64
    /// Load done flag (atomic), return as i64.
    fn emit_thread_is_done_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_thread_is_done", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let th_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let th_ptr = builder
            .build_int_to_ptr(th_i64, ptr_type, "th")
            .or_llvm_err()?;

        // Load done flag at offset 0 (i32 atomic)
        let i32_type = ctx.i32_type();
        let done_val = builder
            .build_load(i32_type, th_ptr, "dv")
            .or_llvm_err()?
            .into_int_value();
        let done_i64 = builder
            .build_int_z_extend(done_val, i64_type, "d64")
            .or_llvm_err()?;

        builder.build_return(Some(&done_i64)).or_llvm_err()?;
        Ok(())
    }

    // NOTE: `emit_thread_spawn_multi_decl` (the stale 3-arg
    // `(i64, ptr, i32) -> i64` extern declaration for
    // `verum_thread_spawn_multi`) was removed — it conflicted with the
    // current 1-arg packed-pointer trampoline body emitted by
    // `emit_thread_spawn_multi_ir` (`(i64) -> i64`).  The trampoline
    // declares its own canonical signature via `get_or_declare_fn`;
    // the duplicate `emit_thread_spawn_multi_decl` was leftover from
    // a pre-trampoline ABI shape.  Closes task #19 (memory §G)
    // signature-mismatch line for `verum_thread_spawn_multi`.

    // ========================================================================
    // Process spawn — full LLVM IR (fork/exec/pipe/dup2)
    // ========================================================================

    /// Ensure POSIX process syscalls are declared.
    fn ensure_process_syscalls_declared(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let decls: &[(&str, verum_llvm::types::FunctionType<'ctx>)] = &[
            ("pipe", i64_type.fn_type(&[ptr_type.into()], false)),
            ("fork", i64_type.fn_type(&[], false)),
            (
                "dup2",
                i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
            ),
            (
                "execvp",
                i64_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
            ),
            ("close", i64_type.fn_type(&[i64_type.into()], false)),
            (
                "read",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            ),
            (
                "waitpid",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            ),
        ];
        for (name, fn_type) in decls {
            if module.get_function(name).is_none() {
                module.add_function(name, *fn_type, None);
            }
        }

        // _exit is noreturn
        if module.get_function("verum_internal_exit_i64").is_none() {
            let ft = void_type.fn_type(&[i64_type.into()], false);
            let f = module.add_function("verum_internal_exit_i64", ft, None);
            f.add_attribute(
                AttributeLoc::Function,
                ctx.create_string_attribute("noreturn", ""),
            );
        }
        Ok(())
    }

    fn emit_process_spawn_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_process_syscalls_declared(module)?;
        self.emit_verum_process_spawn(module)?;
        self.emit_verum_process_run(module)?;
        self.emit_verum_process_spawn_cmd(module)?;
        self.emit_verum_process_exec(module)?;
        Ok(())
    }

    /// verum_process_spawn(program: ptr, argv: ptr, argc: i64,
    ///  cap_stdout: i64, cap_stderr: i64,
    ///  out_stdout_fd: ptr, out_stderr_fd: ptr) -> i64 (pid or -1)
    ///
    /// Forks a child process. If cap_stdout/cap_stderr are non-zero, creates pipes
    /// and redirects child stdout/stderr. Stores read-end fds via out pointers.
    fn emit_verum_process_spawn(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(
            &[
                ptr_type.into(),
                ptr_type.into(),
                i64_type.into(),
                i64_type.into(),
                i64_type.into(),
                ptr_type.into(),
                ptr_type.into(),
            ],
            false,
        );
        let func = self.get_or_declare_fn(module, "verum_process_spawn", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        // POSIX pipe(2): Use __libc_pipe if user defined their own `pipe` function.
        // Check by param count: POSIX pipe has 1 param, user pipe typically has 2+.
        let pipe_fn = {
            let existing = module.get_function("pipe");
            match existing {
                Some(f) if f.count_params() == 1 => f,
                _ => {
                    // User's pipe has different arity — need a separate POSIX declaration
                    module.get_function("__libc_pipe").unwrap_or_else(|| {
                        let i64_type = ctx.i64_type();
                        let ptr_type = ctx.ptr_type(AddressSpace::default());
                        module.add_function(
                            "__libc_pipe",
                            i64_type.fn_type(&[ptr_type.into()], false),
                            None,
                        )
                    })
                }
            }
        };
        let fork_fn = module.get_function("fork").or_missing_fn("fork")?;
        let dup2_fn = module.get_function("dup2").or_missing_fn("dup2")?;
        let execvp_fn = module.get_function("execvp").or_missing_fn("execvp")?;
        let close_fn = module.get_function("verum_internal_close").or_missing_fn("verum_internal_close")?;
        let exit_fn = module
            .get_function("verum_internal_exit_i64")
            .or_missing_fn("_exit")?;

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let setup_stdout = ctx.append_basic_block(func, "setup_stdout");
        let after_stdout = ctx.append_basic_block(func, "after_stdout");
        let setup_stderr = ctx.append_basic_block(func, "setup_stderr");
        let after_stderr = ctx.append_basic_block(func, "after_stderr");
        let do_fork = ctx.append_basic_block(func, "do_fork");
        let child_block = ctx.append_basic_block(func, "child");
        let parent_block = ctx.append_basic_block(func, "parent");
        let fork_fail = ctx.append_basic_block(func, "fork_fail");

        builder.position_at_end(entry);
        let program = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let argv = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_pointer_value();
        let _argc = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();
        let cap_stdout = func
            .get_nth_param(3)
            .or_internal("missing param 3")?
            .into_int_value();
        let cap_stderr = func
            .get_nth_param(4)
            .or_internal("missing param 4")?
            .into_int_value();
        let out_stdout_fd = func
            .get_nth_param(5)
            .or_internal("missing param 5")?
            .into_pointer_value();
        let out_stderr_fd = func
            .get_nth_param(6)
            .or_internal("missing param 6")?
            .into_pointer_value();

        // Allocate pipe fd arrays: [read_fd, write_fd] as i32 pairs (POSIX pipe writes int[2])
        let i32_type = ctx.i32_type();
        let pipe_arr_type = ctx.struct_type(&[i32_type.into(), i32_type.into()], false);
        let stdout_pipe = builder
            .build_alloca(pipe_arr_type, "stdout_pipe")
            .or_llvm_err()?;
        let stderr_pipe = builder
            .build_alloca(pipe_arr_type, "stderr_pipe")
            .or_llvm_err()?;
        builder
            .build_store(stdout_pipe, pipe_arr_type.const_zero())
            .or_llvm_err()?;
        builder
            .build_store(stderr_pipe, pipe_arr_type.const_zero())
            .or_llvm_err()?;

        // Store -1 as default output fds
        builder
            .build_store(out_stdout_fd, i64_type.const_all_ones())
            .or_llvm_err()?;
        builder
            .build_store(out_stderr_fd, i64_type.const_all_ones())
            .or_llvm_err()?;

        let want_stdout = builder
            .build_int_compare(IntPredicate::NE, cap_stdout, i64_type.const_zero(), "ws")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(want_stdout, setup_stdout, after_stdout)
            .or_llvm_err()?;

        // setup_stdout: pipe(stdout_pipe)
        builder.position_at_end(setup_stdout);
        builder
            .build_call(pipe_fn, &[stdout_pipe.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(after_stdout)
            .or_llvm_err()?;

        builder.position_at_end(after_stdout);
        let want_stderr = builder
            .build_int_compare(IntPredicate::NE, cap_stderr, i64_type.const_zero(), "we")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(want_stderr, setup_stderr, after_stderr)
            .or_llvm_err()?;

        // setup_stderr: pipe(stderr_pipe)
        builder.position_at_end(setup_stderr);
        builder
            .build_call(pipe_fn, &[stderr_pipe.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(after_stderr)
            .or_llvm_err()?;

        builder.position_at_end(after_stderr);
        builder.build_unconditional_branch(do_fork).or_llvm_err()?;

        // do_fork
        builder.position_at_end(do_fork);
        let pid = builder
            .build_call(fork_fn, &[], "pid")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        let is_error = builder
            .build_int_compare(IntPredicate::SLT, pid, i64_type.const_zero(), "is_error")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_error, fork_fail, child_block)
            .or_llvm_err()?;

        // fork_fail
        builder.position_at_end(fork_fail);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;

        // child: check pid==0, dup2 pipes, execvp, _exit(127)
        builder.position_at_end(child_block);
        let is_child = builder
            .build_int_compare(IntPredicate::EQ, pid, i64_type.const_zero(), "is_child")
            .or_llvm_err()?;
        let child_exec = ctx.append_basic_block(func, "child_exec");
        builder
            .build_conditional_branch(is_child, child_exec, parent_block)
            .or_llvm_err()?;

        builder.position_at_end(child_exec);
        // If cap_stdout: close stdout_pipe[0] (read end), dup2 stdout_pipe[1] -> 1
        let child_stdout_cap = ctx.append_basic_block(func, "child_stdout_cap");
        let child_after_stdout = ctx.append_basic_block(func, "child_after_stdout");
        builder
            .build_conditional_branch(want_stdout, child_stdout_cap, child_after_stdout)
            .or_llvm_err()?;

        builder.position_at_end(child_stdout_cap);
        let so_read = builder
            .build_struct_gep(pipe_arr_type, stdout_pipe, 0, "so_r")
            .or_llvm_err()?;
        let so_read_fd: verum_llvm::values::BasicValueEnum = builder
            .build_int_s_extend(
                builder
                    .build_load(i32_type, so_read, "so_rf32")
                    .or_llvm_err()?
                    .into_int_value(),
                i64_type,
                "so_rf",
            )
            .or_llvm_err()?
            .into();
        builder
            .build_call(close_fn, &[so_read_fd.into()], "")
            .or_llvm_err()?;
        let so_write = builder
            .build_struct_gep(pipe_arr_type, stdout_pipe, 1, "so_w")
            .or_llvm_err()?;
        let so_write_fd: verum_llvm::values::BasicValueEnum = builder
            .build_int_s_extend(
                builder
                    .build_load(i32_type, so_write, "so_wf32")
                    .or_llvm_err()?
                    .into_int_value(),
                i64_type,
                "so_wf",
            )
            .or_llvm_err()?
            .into();
        builder
            .build_call(
                dup2_fn,
                &[so_write_fd.into(), i64_type.const_int(1, false).into()],
                "",
            )
            .or_llvm_err()?;
        builder
            .build_call(close_fn, &[so_write_fd.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(child_after_stdout)
            .or_llvm_err()?;

        builder.position_at_end(child_after_stdout);
        // If cap_stderr: close stderr_pipe[0] (read end), dup2 stderr_pipe[1] -> 2
        let child_stderr_cap = ctx.append_basic_block(func, "child_stderr_cap");
        let child_after_stderr = ctx.append_basic_block(func, "child_after_stderr");
        builder
            .build_conditional_branch(want_stderr, child_stderr_cap, child_after_stderr)
            .or_llvm_err()?;

        builder.position_at_end(child_stderr_cap);
        let se_read = builder
            .build_struct_gep(pipe_arr_type, stderr_pipe, 0, "se_r")
            .or_llvm_err()?;
        let se_read_fd: verum_llvm::values::BasicValueEnum = builder
            .build_int_s_extend(
                builder
                    .build_load(i32_type, se_read, "se_rf32")
                    .or_llvm_err()?
                    .into_int_value(),
                i64_type,
                "se_rf",
            )
            .or_llvm_err()?
            .into();
        builder
            .build_call(close_fn, &[se_read_fd.into()], "")
            .or_llvm_err()?;
        let se_write = builder
            .build_struct_gep(pipe_arr_type, stderr_pipe, 1, "se_w")
            .or_llvm_err()?;
        let se_write_fd: verum_llvm::values::BasicValueEnum = builder
            .build_int_s_extend(
                builder
                    .build_load(i32_type, se_write, "se_wf32")
                    .or_llvm_err()?
                    .into_int_value(),
                i64_type,
                "se_wf",
            )
            .or_llvm_err()?
            .into();
        builder
            .build_call(
                dup2_fn,
                &[se_write_fd.into(), i64_type.const_int(2, false).into()],
                "",
            )
            .or_llvm_err()?;
        builder
            .build_call(close_fn, &[se_write_fd.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(child_after_stderr)
            .or_llvm_err()?;

        builder.position_at_end(child_after_stderr);
        // execvp(program, argv)
        builder
            .build_call(execvp_fn, &[program.into(), argv.into()], "")
            .or_llvm_err()?;
        // If execvp returns, _exit(127)
        builder
            .build_call(exit_fn, &[i64_type.const_int(127, false).into()], "")
            .or_llvm_err()?;
        builder.build_unreachable().or_llvm_err()?;

        // parent: close write ends, store read fds
        builder.position_at_end(parent_block);
        let par_stdout_cap = ctx.append_basic_block(func, "par_stdout_cap");
        let par_after_stdout = ctx.append_basic_block(func, "par_after_stdout");
        builder
            .build_conditional_branch(want_stdout, par_stdout_cap, par_after_stdout)
            .or_llvm_err()?;

        builder.position_at_end(par_stdout_cap);
        let pso_write = builder
            .build_struct_gep(pipe_arr_type, stdout_pipe, 1, "pso_w")
            .or_llvm_err()?;
        let pso_write_fd: verum_llvm::values::BasicValueEnum = builder
            .build_int_s_extend(
                builder
                    .build_load(i32_type, pso_write, "pso_wf32")
                    .or_llvm_err()?
                    .into_int_value(),
                i64_type,
                "pso_wf",
            )
            .or_llvm_err()?
            .into();
        builder
            .build_call(close_fn, &[pso_write_fd.into()], "")
            .or_llvm_err()?;
        let pso_read = builder
            .build_struct_gep(pipe_arr_type, stdout_pipe, 0, "pso_r")
            .or_llvm_err()?;
        let pso_read_fd: verum_llvm::values::BasicValueEnum = builder
            .build_int_s_extend(
                builder
                    .build_load(i32_type, pso_read, "pso_rf32")
                    .or_llvm_err()?
                    .into_int_value(),
                i64_type,
                "pso_rf",
            )
            .or_llvm_err()?
            .into();
        builder
            .build_store(out_stdout_fd, pso_read_fd)
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(par_after_stdout)
            .or_llvm_err()?;

        builder.position_at_end(par_after_stdout);
        let par_stderr_cap = ctx.append_basic_block(func, "par_stderr_cap");
        let par_after_stderr = ctx.append_basic_block(func, "par_after_stderr");
        builder
            .build_conditional_branch(want_stderr, par_stderr_cap, par_after_stderr)
            .or_llvm_err()?;

        builder.position_at_end(par_stderr_cap);
        let pse_write = builder
            .build_struct_gep(pipe_arr_type, stderr_pipe, 1, "pse_w")
            .or_llvm_err()?;
        let pse_write_fd: verum_llvm::values::BasicValueEnum = builder
            .build_int_s_extend(
                builder
                    .build_load(i32_type, pse_write, "pse_wf32")
                    .or_llvm_err()?
                    .into_int_value(),
                i64_type,
                "pse_wf",
            )
            .or_llvm_err()?
            .into();
        builder
            .build_call(close_fn, &[pse_write_fd.into()], "")
            .or_llvm_err()?;
        let pse_read = builder
            .build_struct_gep(pipe_arr_type, stderr_pipe, 0, "pse_r")
            .or_llvm_err()?;
        let pse_read_fd: verum_llvm::values::BasicValueEnum = builder
            .build_int_s_extend(
                builder
                    .build_load(i32_type, pse_read, "pse_rf32")
                    .or_llvm_err()?
                    .into_int_value(),
                i64_type,
                "pse_rf",
            )
            .or_llvm_err()?
            .into();
        builder
            .build_store(out_stderr_fd, pse_read_fd)
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(par_after_stderr)
            .or_llvm_err()?;

        builder.position_at_end(par_after_stderr);
        builder.build_return(Some(&pid)).or_llvm_err()?;
        Ok(())
    }

    /// verum_process_run(program: ptr, argv: ptr, argc: i64,
    ///  out_status: ptr, out_stdout: ptr, out_stderr: ptr) -> i64
    ///
    /// Spawns process with stdout+stderr capture, waits for it, reads output.
    /// Returns 0 on success, -1 on failure.
    fn emit_verum_process_run(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(
            &[
                ptr_type.into(),
                ptr_type.into(),
                i64_type.into(),
                ptr_type.into(),
                ptr_type.into(),
                ptr_type.into(),
            ],
            false,
        );
        let func = self.get_or_declare_fn(module, "verum_process_run", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        // Ensure dependencies exist
        let spawn_fn = self.get_or_declare_fn(
            module,
            "verum_process_spawn",
            i64_type.fn_type(
                &[
                    ptr_type.into(),
                    ptr_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                    ptr_type.into(),
                    ptr_type.into(),
                ],
                false,
            ),
        );
        let fd_read_all_fn = self.get_or_declare_fn(
            module,
            "verum_fd_read_all",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        let wait_fn = self.get_or_declare_fn(
            module,
            "verum_process_wait",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        let fd_close_fn = self.get_or_declare_fn(
            module,
            "verum_fd_close",
            ctx.void_type().fn_type(&[i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let spawn_ok = ctx.append_basic_block(func, "spawn_ok");
        let spawn_fail = ctx.append_basic_block(func, "spawn_fail");

        builder.position_at_end(entry);
        let program = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let argv = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_pointer_value();
        let argc = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();
        let out_status = func
            .get_nth_param(3)
            .or_internal("missing param 3")?
            .into_pointer_value();
        let out_stdout = func
            .get_nth_param(4)
            .or_internal("missing param 4")?
            .into_pointer_value();
        let out_stderr = func
            .get_nth_param(5)
            .or_internal("missing param 5")?
            .into_pointer_value();

        // Allocate fd output slots
        let stdout_fd_alloca = builder.build_alloca(i64_type, "stdout_fd").or_llvm_err()?;
        let stderr_fd_alloca = builder.build_alloca(i64_type, "stderr_fd").or_llvm_err()?;
        builder
            .build_store(stdout_fd_alloca, i64_type.const_all_ones())
            .or_llvm_err()?;
        builder
            .build_store(stderr_fd_alloca, i64_type.const_all_ones())
            .or_llvm_err()?;

        // Spawn with stdout+stderr capture
        let one = i64_type.const_int(1, false);
        let pid = builder
            .build_call(
                spawn_fn,
                &[
                    program.into(),
                    argv.into(),
                    argc.into(),
                    one.into(),
                    one.into(),
                    stdout_fd_alloca.into(),
                    stderr_fd_alloca.into(),
                ],
                "pid",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();

        let pid_ok = builder
            .build_int_compare(IntPredicate::SGE, pid, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(pid_ok, spawn_ok, spawn_fail)
            .or_llvm_err()?;

        builder.position_at_end(spawn_fail);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;

        builder.position_at_end(spawn_ok);
        // Read stdout
        let stdout_fd = builder
            .build_load(i64_type, stdout_fd_alloca, "sofd")
            .or_llvm_err()?
            .into_int_value();
        let stdout_data = builder
            .build_call(fd_read_all_fn, &[stdout_fd.into()], "so_data")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder.build_store(out_stdout, stdout_data).or_llvm_err()?;
        builder
            .build_call(fd_close_fn, &[stdout_fd.into()], "")
            .or_llvm_err()?;

        // Read stderr
        let stderr_fd = builder
            .build_load(i64_type, stderr_fd_alloca, "sefd")
            .or_llvm_err()?
            .into_int_value();
        let stderr_data = builder
            .build_call(fd_read_all_fn, &[stderr_fd.into()], "se_data")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder.build_store(out_stderr, stderr_data).or_llvm_err()?;
        builder
            .build_call(fd_close_fn, &[stderr_fd.into()], "")
            .or_llvm_err()?;

        // Wait for child
        let status = builder
            .build_call(wait_fn, &[pid.into()], "status")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();
        builder.build_store(out_status, status).or_llvm_err()?;

        builder
            .build_return(Some(&i64_type.const_zero()))
            .or_llvm_err()?;
        Ok(())
    }

    /// verum_process_spawn_cmd(program: ptr, args_list: i64,
    ///  cap_stdout: i64, cap_stderr: i64) -> i64 (pid or -1)
    ///
    /// Parses List<Text> header to build argv, then calls verum_process_spawn.
    /// List layout (NewG): header at i64* with [obj_hdr(3), ptr(3), len(4), cap(5)]
    /// Offsets: ptr at byte 24, len at byte 32.
    fn emit_verum_process_spawn_cmd(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(
            &[
                ptr_type.into(),
                i64_type.into(),
                i64_type.into(),
                i64_type.into(),
            ],
            false,
        );
        let func = self.get_or_declare_fn(module, "verum_process_spawn_cmd", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let text_get_ptr_fn = self.get_or_declare_fn(
            module,
            "verum_text_get_ptr",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let spawn_fn = self.get_or_declare_fn(
            module,
            "verum_process_spawn",
            i64_type.fn_type(
                &[
                    ptr_type.into(),
                    ptr_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                    i64_type.into(),
                    ptr_type.into(),
                    ptr_type.into(),
                ],
                false,
            ),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let build_argv_loop = ctx.append_basic_block(func, "build_argv");
        let build_done = ctx.append_basic_block(func, "build_done");
        let do_spawn = ctx.append_basic_block(func, "do_spawn");

        builder.position_at_end(entry);
        let program = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let args_list = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();
        let cap_stdout = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();
        let cap_stderr = func
            .get_nth_param(3)
            .or_internal("missing param 3")?
            .into_int_value();

        // Parse List<Text> header: args_list is i64 (pointer to list object)
        let list_ptr = builder
            .build_int_to_ptr(args_list, ptr_type, "list_ptr")
            .or_llvm_err()?;
        // len at byte offset 32 (field index 4)
        // SAFETY: GEP into the 48-byte list header at offset 32 (len field) to read the argv list length
        let len_ptr = unsafe {
            builder
                .build_gep(i8_type, list_ptr, &[i64_type.const_int(32, false)], "len_p")
                .or_llvm_err()?
        };
        let argc = builder
            .build_load(i64_type, len_ptr, "argc")
            .or_llvm_err()?
            .into_int_value();
        // backing array ptr at byte offset 24 (field index 3)
        // SAFETY: GEP into the 48-byte list header at offset 24 (data pointer) to access the argv backing array
        let backing_ptr_ptr = unsafe {
            builder
                .build_gep(i8_type, list_ptr, &[i64_type.const_int(24, false)], "bp_p")
                .or_llvm_err()?
        };
        let backing_i64 = builder
            .build_load(i64_type, backing_ptr_ptr, "bp_i64")
            .or_llvm_err()?
            .into_int_value();
        let backing = builder
            .build_int_to_ptr(backing_i64, ptr_type, "backing")
            .or_llvm_err()?;

        // Allocate argv array: (argc + 2) pointers — [program, arg0, arg1, ..., NULL]
        let argc_plus2 = builder
            .build_int_add(argc, i64_type.const_int(2, false), "ap2")
            .or_llvm_err()?;
        let argv_size = builder
            .build_int_mul(argc_plus2, i64_type.const_int(8, false), "avs")
            .or_llvm_err()?;
        let argv_buf = builder
            .build_call(alloc_fn, &[argv_size.into()], "argv")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();

        // argv[0] = program
        builder.build_store(argv_buf, program).or_llvm_err()?;

        // Loop: argv[i+1] = verum_text_get_ptr(backing[i])
        let has_args = builder
            .build_int_compare(IntPredicate::SGT, argc, i64_type.const_zero(), "ha")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(has_args, build_argv_loop, build_done)
            .or_llvm_err()?;

        builder.position_at_end(build_argv_loop);
        let i_phi = builder.build_phi(i64_type, "i").or_llvm_err()?;
        i_phi.add_incoming(&[(&i64_type.const_zero(), entry)]);
        let i_val = i_phi.as_basic_value().into_int_value();

        // backing[i] is an i64 (Text value) at offset i*8
        // SAFETY: GEP into an allocated buffer; the offset is computed from validated lengths that do not exceed the buffer capacity
        let elem_ptr = unsafe {
            builder
                .build_gep(i64_type, backing, &[i_val], "elem_p")
                .or_llvm_err()?
        };
        let text_val = builder
            .build_load(i64_type, elem_ptr, "tv")
            .or_llvm_err()?
            .into_int_value();
        let cstr = builder
            .build_call(text_get_ptr_fn, &[text_val.into()], "cs")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();

        // argv[i+1] = cstr
        let idx_plus1 = builder
            .build_int_add(i_val, i64_type.const_int(1, false), "ip1")
            .or_llvm_err()?;
        // SAFETY: GEP into the argv pointer array at index i+1; i < argc, array allocated for argc+2 pointers
        let argv_slot = unsafe {
            builder
                .build_gep(ptr_type, argv_buf, &[idx_plus1], "avs")
                .or_llvm_err()?
        };
        builder.build_store(argv_slot, cstr).or_llvm_err()?;

        let next_i = builder
            .build_int_add(i_val, i64_type.const_int(1, false), "ni")
            .or_llvm_err()?;
        let done = builder
            .build_int_compare(IntPredicate::UGE, next_i, argc, "done")
            .or_llvm_err()?;
        i_phi.add_incoming(&[(&next_i, build_argv_loop)]);
        builder
            .build_conditional_branch(done, build_done, build_argv_loop)
            .or_llvm_err()?;

        // build_done: set argv[argc+1] = null, call spawn
        builder.position_at_end(build_done);
        let null_idx = builder
            .build_int_add(argc, i64_type.const_int(1, false), "ni2")
            .or_llvm_err()?;
        // SAFETY: GEP to write the null terminator at argv[argc+1]; array allocated for argc+2 pointers
        let null_slot = unsafe {
            builder
                .build_gep(ptr_type, argv_buf, &[null_idx], "ns")
                .or_llvm_err()?
        };
        builder
            .build_store(null_slot, ptr_type.const_null())
            .or_llvm_err()?;

        builder.build_unconditional_branch(do_spawn).or_llvm_err()?;

        // do_spawn: allocate output fd slots, call verum_process_spawn
        builder.position_at_end(do_spawn);
        let out_stdout_alloca = builder.build_alloca(i64_type, "out_so").or_llvm_err()?;
        let out_stderr_alloca = builder.build_alloca(i64_type, "out_se").or_llvm_err()?;
        builder
            .build_store(out_stdout_alloca, i64_type.const_all_ones())
            .or_llvm_err()?;
        builder
            .build_store(out_stderr_alloca, i64_type.const_all_ones())
            .or_llvm_err()?;

        let total_argc = builder
            .build_int_add(argc, i64_type.const_int(1, false), "ta")
            .or_llvm_err()?;
        let pid = builder
            .build_call(
                spawn_fn,
                &[
                    program.into(),
                    argv_buf.into(),
                    total_argc.into(),
                    cap_stdout.into(),
                    cap_stderr.into(),
                    out_stdout_alloca.into(),
                    out_stderr_alloca.into(),
                ],
                "pid",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();

        // Allocate result struct: [pid, stdout_fd, stderr_fd] (3 × i64 = 24 bytes)
        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let result_ptr = builder
            .build_call(alloc_fn, &[i64_type.const_int(24, false).into()], "rp")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        // Store pid at [0]
        builder.build_store(result_ptr, pid).or_llvm_err()?;
        // Store stdout_fd at [1]
        let stdout_fd = builder
            .build_load(i64_type, out_stdout_alloca, "sofd")
            .or_llvm_err()?;
        // SAFETY: GEP into the 24-byte result struct [pid, stdout_fd, stderr_fd] at slot 1
        let slot1 = unsafe {
            builder
                .build_gep(i64_type, result_ptr, &[i64_type.const_int(1, false)], "s1")
                .or_llvm_err()?
        };
        builder.build_store(slot1, stdout_fd).or_llvm_err()?;
        // Store stderr_fd at [2]
        let stderr_fd = builder
            .build_load(i64_type, out_stderr_alloca, "sefd")
            .or_llvm_err()?;
        // SAFETY: GEP into the 24-byte result struct [pid, stdout_fd, stderr_fd] at slot 2
        let slot2 = unsafe {
            builder
                .build_gep(i64_type, result_ptr, &[i64_type.const_int(2, false)], "s2")
                .or_llvm_err()?
        };
        builder.build_store(slot2, stderr_fd).or_llvm_err()?;
        // Return pointer as i64
        let result_i64 = builder
            .build_ptr_to_int(result_ptr, i64_type, "ri64")
            .or_llvm_err()?;
        builder.build_return(Some(&result_i64)).or_llvm_err()?;
        Ok(())
    }

    /// verum_process_exec(program: ptr, args_list: i64) -> i64 (exit status or -1)
    ///
    /// Spawns process, captures stdout+stderr, waits, returns WEXITSTATUS.
    fn emit_verum_process_exec(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let i8_type = ctx.i8_type();

        let fn_type = i64_type.fn_type(&[ptr_type.into(), i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_process_exec", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let alloc_fn = self.get_or_declare_fn(
            module,
            "verum_alloc",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let text_get_ptr_fn = self.get_or_declare_fn(
            module,
            "verum_text_get_ptr",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        let run_fn = self.get_or_declare_fn(
            module,
            "verum_process_run",
            i64_type.fn_type(
                &[
                    ptr_type.into(),
                    ptr_type.into(),
                    i64_type.into(),
                    ptr_type.into(),
                    ptr_type.into(),
                    ptr_type.into(),
                ],
                false,
            ),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let build_loop = ctx.append_basic_block(func, "build_loop");
        let build_done = ctx.append_basic_block(func, "build_done");
        let run_ok = ctx.append_basic_block(func, "run_ok");
        let run_fail = ctx.append_basic_block(func, "run_fail");

        builder.position_at_end(entry);
        let program = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let args_list = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        // Parse List<Text> header
        let list_ptr = builder
            .build_int_to_ptr(args_list, ptr_type, "lp")
            .or_llvm_err()?;
        // SAFETY: GEP into the 48-byte list header at offset 32 (len field) to read the argv list length
        let len_ptr = unsafe {
            builder
                .build_gep(i8_type, list_ptr, &[i64_type.const_int(32, false)], "len_p")
                .or_llvm_err()?
        };
        let argc = builder
            .build_load(i64_type, len_ptr, "argc")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: GEP into the 48-byte list header at offset 24 (data pointer) to access the argv backing array
        let bp_ptr = unsafe {
            builder
                .build_gep(i8_type, list_ptr, &[i64_type.const_int(24, false)], "bp_p")
                .or_llvm_err()?
        };
        let backing_i64 = builder
            .build_load(i64_type, bp_ptr, "bi64")
            .or_llvm_err()?
            .into_int_value();
        let backing = builder
            .build_int_to_ptr(backing_i64, ptr_type, "backing")
            .or_llvm_err()?;

        // Build argv: [program, arg0, ..., NULL]
        let argc_plus2 = builder
            .build_int_add(argc, i64_type.const_int(2, false), "ap2")
            .or_llvm_err()?;
        let argv_size = builder
            .build_int_mul(argc_plus2, i64_type.const_int(8, false), "avs")
            .or_llvm_err()?;
        let argv_buf = builder
            .build_call(alloc_fn, &[argv_size.into()], "argv")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        builder.build_store(argv_buf, program).or_llvm_err()?;

        let has_args = builder
            .build_int_compare(IntPredicate::SGT, argc, i64_type.const_zero(), "ha")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(has_args, build_loop, build_done)
            .or_llvm_err()?;

        builder.position_at_end(build_loop);
        let i_phi = builder.build_phi(i64_type, "i").or_llvm_err()?;
        i_phi.add_incoming(&[(&i64_type.const_zero(), entry)]);
        let i_val = i_phi.as_basic_value().into_int_value();

        // SAFETY: GEP into the args list backing array at index i; i < argc, within allocated list
        let elem_ptr = unsafe {
            builder
                .build_gep(i64_type, backing, &[i_val], "ep")
                .or_llvm_err()?
        };
        let text_val = builder
            .build_load(i64_type, elem_ptr, "tv")
            .or_llvm_err()?
            .into_int_value();
        let cstr = builder
            .build_call(text_get_ptr_fn, &[text_val.into()], "cs")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_pointer_value();
        let ip1 = builder
            .build_int_add(i_val, i64_type.const_int(1, false), "ip1")
            .or_llvm_err()?;
        // SAFETY: GEP into the argv pointer array at index i+1; i < argc, array allocated for argc+2 entries
        let slot = unsafe {
            builder
                .build_gep(ptr_type, argv_buf, &[ip1], "sl")
                .or_llvm_err()?
        };
        builder.build_store(slot, cstr).or_llvm_err()?;

        let next_i = builder
            .build_int_add(i_val, i64_type.const_int(1, false), "ni")
            .or_llvm_err()?;
        let done = builder
            .build_int_compare(IntPredicate::UGE, next_i, argc, "done")
            .or_llvm_err()?;
        i_phi.add_incoming(&[(&next_i, build_loop)]);
        builder
            .build_conditional_branch(done, build_done, build_loop)
            .or_llvm_err()?;

        builder.position_at_end(build_done);
        // Set null terminator
        let null_idx = builder
            .build_int_add(argc, i64_type.const_int(1, false), "nidx")
            .or_llvm_err()?;
        // SAFETY: GEP to write the null terminator at argv[argc+1]; array allocated for argc+2 entries
        let null_slot = unsafe {
            builder
                .build_gep(ptr_type, argv_buf, &[null_idx], "ns")
                .or_llvm_err()?
        };
        builder
            .build_store(null_slot, ptr_type.const_null())
            .or_llvm_err()?;

        // Call verum_process_run
        let status_alloca = builder.build_alloca(i64_type, "status").or_llvm_err()?;
        let stdout_alloca = builder.build_alloca(i64_type, "stdout_out").or_llvm_err()?;
        let stderr_alloca = builder.build_alloca(i64_type, "stderr_out").or_llvm_err()?;
        builder
            .build_store(status_alloca, i64_type.const_zero())
            .or_llvm_err()?;
        builder
            .build_store(stdout_alloca, i64_type.const_zero())
            .or_llvm_err()?;
        builder
            .build_store(stderr_alloca, i64_type.const_zero())
            .or_llvm_err()?;

        let total_argc = builder
            .build_int_add(argc, i64_type.const_int(1, false), "ta")
            .or_llvm_err()?;
        let rc = builder
            .build_call(
                run_fn,
                &[
                    program.into(),
                    argv_buf.into(),
                    total_argc.into(),
                    status_alloca.into(),
                    stdout_alloca.into(),
                    stderr_alloca.into(),
                ],
                "rc",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();

        let ok = builder
            .build_int_compare(IntPredicate::EQ, rc, i64_type.const_zero(), "ok")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(ok, run_ok, run_fail)
            .or_llvm_err()?;

        builder.position_at_end(run_fail);
        builder
            .build_return(Some(&i64_type.const_all_ones()))
            .or_llvm_err()?;

        // Extract WEXITSTATUS: (status >> 8) & 0xFF
        builder.position_at_end(run_ok);
        let raw_status = builder
            .build_load(i64_type, status_alloca, "rs")
            .or_llvm_err()?
            .into_int_value();
        let shifted = builder
            .build_right_shift(raw_status, i64_type.const_int(8, false), false, "sh")
            .or_llvm_err()?;
        let masked = builder
            .build_and(shifted, i64_type.const_int(0xFF, false), "wes")
            .or_llvm_err()?;
        builder.build_return(Some(&masked)).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // Exception/Defer — extern declarations
    // ========================================================================

    /// Exception and defer functions are tightly coupled to ExecutionContext layout.
    /// They remain as extern declarations resolved at link time.
    /// The declarations are also emitted by emit_io_declarations() and emit_defer(),
    /// but this method ensures all are present regardless of call order.
    fn emit_exception_defer_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let decls: &[(&str, verum_llvm::types::FunctionType<'ctx>)] = &[
            ("verum_exception_push", ptr_type.fn_type(&[], false)),
            ("verum_exception_pop", void_type.fn_type(&[], false)),
            (
                "verum_exception_throw",
                void_type.fn_type(&[i64_type.into()], false),
            ),
            ("verum_exception_get", i64_type.fn_type(&[], false)),
            (
                "verum_defer_push",
                void_type.fn_type(&[ptr_type.into(), i64_type.into()], false),
            ),
            ("verum_defer_pop", void_type.fn_type(&[], false)),
            (
                "verum_defer_run_to",
                void_type.fn_type(&[i64_type.into()], false),
            ),
            ("verum_defer_depth", i64_type.fn_type(&[], false)),
        ];
        for (name, fn_type) in decls {
            if module.get_function(name).is_none() {
                module.add_function(name, *fn_type, None);
            }
        }
        Ok(())
    }

    // ========================================================================
    // Futex primitives — LLVM IR (macOS __ulock_wait/__ulock_wake)
    // ========================================================================

    /// Emit verum_futex_wait and verum_futex_wake as LLVM IR.
    ///
    /// macOS uses __ulock_wait/__ulock_wake (private but stable API).
    /// UL_COMPARE_AND_WAIT = 1, ULF_WAKE_ALL = 0x100.
    ///
    /// verum_futex_wait(addr: i64, expected: i64, timeout_ns: i64) -> i64
    /// verum_futex_wake(addr: i64, count: i64) -> i64
    ///
    /// Target-owned futex emission (T2264):
    /// - Darwin (`target_is_darwin`): libSystem `__ulock_wait`/`__ulock_wake`
    ///   with `ULF_NO_ERRNO`, ceil-microsecond positive timeout rounding, and
    ///   canonical `-11` (`-EAGAIN`) / `-110` (`-ETIMEDOUT`) normalization.
    /// - Linux x86_64/aarch64 (`target_is_linux`): direct `SYS_FUTEX` syscall
    ///   (`FUTEX_WAIT_PRIVATE` = 128, `FUTEX_WAKE_PRIVATE` = 129), zero libc /
    ///   zero Darwin `__ulock_*` declarations.
    /// - Unsupported targets: explicit runtime failure trap with zero Darwin
    ///   declarations (compile-time futex lowering sites also refuse early).
    fn emit_futex_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let builder = ctx.create_builder();

        let wait_fn_ty =
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false);
        let wake_fn_ty = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);

        if target_is_darwin(module) {
            // Match VBC FFI declaration from core/sys/darwin/libsystem.vr:
            // __ulock_wait(operation: UInt32, addr: &Byte, value: UInt64, timeout_us: UInt32) -> Int
            let ulock_wait_ty = i64_type.fn_type(
                &[
                    i32_type.into(),
                    ptr_type.into(),
                    i64_type.into(),
                    i32_type.into(),
                ],
                false,
            );
            let ulock_wait_fn = self.get_or_declare_fn(module, "__ulock_wait", ulock_wait_ty);

            // __ulock_wake(operation: UInt32, addr: &Byte, wake_value: UInt64) -> Int
            let ulock_wake_ty =
                i64_type.fn_type(&[i32_type.into(), ptr_type.into(), i64_type.into()], false);
            let ulock_wake_fn = self.get_or_declare_fn(module, "__ulock_wake", ulock_wake_ty);

            // UL_COMPARE_AND_WAIT (1) | ULF_NO_ERRNO (0x0100_0000)
            let ul_wait_op = i32_type.const_int(0x0100_0001, false);
            // UL_COMPARE_AND_WAIT | ULF_NO_ERRNO | ULF_WAKE_ALL (0x100)
            let ul_wake_all_op = i32_type.const_int(0x0100_0101, false);

            // verum_futex_wait(addr: i64, expected: i64, timeout_ns: i64) -> i64
            {
                let func = self.get_or_declare_fn(module, "verum_futex_wait", wait_fn_ty);
                if func.count_basic_blocks() == 0 {
                    let entry = ctx.append_basic_block(func, "entry");
                    let mismatch_bb = ctx.append_basic_block(func, "mismatch");
                    let check_to_bb = ctx.append_basic_block(func, "check_to");
                    let has_timeout = ctx.append_basic_block(func, "has_timeout");
                    let no_timeout = ctx.append_basic_block(func, "no_timeout");
                    let do_call = ctx.append_basic_block(func, "do_call");

                    builder.position_at_end(entry);
                    let addr_i64 = func
                        .get_nth_param(0)
                        .or_internal("missing param 0")?
                        .into_int_value();
                    let expected = func
                        .get_nth_param(1)
                        .or_internal("missing param 1")?
                        .into_int_value();
                    let timeout_ns = func
                        .get_nth_param(2)
                        .or_internal("missing param 2")?
                        .into_int_value();

                    let addr_ptr = builder
                        .build_int_to_ptr(addr_i64, ptr_type, "addr_ptr")
                        .or_llvm_err()?;

                    // Value-mismatch pre-check mirroring the interpreter's -EAGAIN (-11).
                    let cur = builder
                        .build_load(i32_type, addr_ptr, "cur")
                        .or_llvm_err()?
                        .into_int_value();
                    let expected_i32 = builder
                        .build_int_truncate(expected, i32_type, "expected32")
                        .or_llvm_err()?;
                    let matches = builder
                        .build_int_compare(IntPredicate::EQ, cur, expected_i32, "val_match")
                        .or_llvm_err()?;
                    builder
                        .build_conditional_branch(matches, check_to_bb, mismatch_bb)
                        .or_llvm_err()?;

                    builder.position_at_end(mismatch_bb);
                    builder
                        .build_return(Some(&i64_type.const_int((-11i64) as u64, true)))
                        .or_llvm_err()?;

                    builder.position_at_end(check_to_bb);
                    let has_to = builder
                        .build_int_compare(
                            IntPredicate::SGT,
                            timeout_ns,
                            i64_type.const_zero(),
                            "has_to",
                        )
                        .or_llvm_err()?;
                    builder
                        .build_conditional_branch(has_to, has_timeout, no_timeout)
                        .or_llvm_err()?;

                    // has_timeout: ceil(timeout_ns / 1000), clamped to [1, u32::MAX]
                    // so positive sub-microsecond timeouts never collapse to 0 (infinite).
                    builder.position_at_end(has_timeout);
                    let max_ns_for_u32_us =
                        i64_type.const_int((u32::MAX as u64) * 1000, false);
                    let too_large = builder
                        .build_int_compare(
                            IntPredicate::UGE,
                            timeout_ns,
                            max_ns_for_u32_us,
                            "to_overflow",
                        )
                        .or_llvm_err()?;
                    let rounded_ns = builder
                        .build_int_add(timeout_ns, i64_type.const_int(999, false), "rounded_ns")
                        .or_llvm_err()?;
                    let ceil_us = builder
                        .build_int_unsigned_div(
                            rounded_ns,
                            i64_type.const_int(1000, false),
                            "ceil_us",
                        )
                        .or_llvm_err()?;
                    let timeout_us = builder
                        .build_select(
                            too_large,
                            i64_type.const_int(u32::MAX as u64, false),
                            ceil_us,
                            "timeout_us",
                        )
                        .or_llvm_err()?
                        .into_int_value();
                    builder.build_unconditional_branch(do_call).or_llvm_err()?;

                    // no_timeout: 0 means wait indefinitely in __ulock_wait.
                    builder.position_at_end(no_timeout);
                    let zero_timeout = i64_type.const_zero();
                    builder.build_unconditional_branch(do_call).or_llvm_err()?;

                    builder.position_at_end(do_call);
                    let to_phi = builder.build_phi(i64_type, "to").or_llvm_err()?;
                    to_phi.add_incoming(&[(&timeout_us, has_timeout), (&zero_timeout, no_timeout)]);
                    let to_val = to_phi.as_basic_value().into_int_value();
                    let to_i32 = builder
                        .build_int_truncate(to_val, i32_type, "to32")
                        .or_llvm_err()?;

                    let expected_u32_zext = builder
                        .build_and(
                            expected,
                            i64_type.const_int(0xFFFF_FFFF, false),
                            "expected_u32",
                        )
                        .or_llvm_err()?;
                    let raw_ret = builder
                        .build_call(
                            ulock_wait_fn,
                            &[
                                ul_wait_op.into(),
                                addr_ptr.into(),
                                expected_u32_zext.into(),
                                to_i32.into(),
                            ],
                            "ret",
                        )
                        .or_llvm_err()?
                        .basic_value_or("expected basic value")?
                        .into_int_value();

                    // __ulock_wait returns C `int` (-errno with ULF_NO_ERRNO).
                    // Sign-extend from i32 so negative returns stay negative on arm64/x86_64.
                    let ret_i32 = builder
                        .build_int_truncate(raw_ret, i32_type, "ret32")
                        .or_llvm_err()?;
                    let ret = builder
                        .build_int_s_extend(ret_i32, i64_type, "ret64")
                        .or_llvm_err()?;

                    // Canonicalize Darwin -ETIMEDOUT (-60) -> -110 and -EAGAIN (-35) -> -11.
                    let ok = builder
                        .build_int_compare(IntPredicate::SGE, ret, i64_type.const_zero(), "ok")
                        .or_llvm_err()?;
                    let is_etimedout = builder
                        .build_int_compare(
                            IntPredicate::EQ,
                            ret,
                            i64_type.const_int((-60i64) as u64, true),
                            "is_etimedout",
                        )
                        .or_llvm_err()?;
                    let is_eagain = builder
                        .build_int_compare(
                            IntPredicate::EQ,
                            ret,
                            i64_type.const_int((-35i64) as u64, true),
                            "is_eagain",
                        )
                        .or_llvm_err()?;
                    let mapped_eagain = builder
                        .build_select(
                            is_eagain,
                            i64_type.const_int((-11i64) as u64, true),
                            ret,
                            "mapped_eagain",
                        )
                        .or_llvm_err()?
                        .into_int_value();
                    let mapped_err = builder
                        .build_select(
                            is_etimedout,
                            i64_type.const_int((-110i64) as u64, true),
                            mapped_eagain,
                            "mapped_err",
                        )
                        .or_llvm_err()?
                        .into_int_value();
                    let result = builder
                        .build_select(ok, i64_type.const_zero(), mapped_err, "result")
                        .or_llvm_err()?;
                    builder.build_return(Some(&result)).or_llvm_err()?;
                }
            }

            // verum_futex_wake(addr: i64, count: i64) -> i64
            {
                let func = self.get_or_declare_fn(module, "verum_futex_wake", wake_fn_ty);
                if func.count_basic_blocks() == 0 {
                    let entry = ctx.append_basic_block(func, "entry");
                    let noop_bb = ctx.append_basic_block(func, "noop");
                    let wake_bb = ctx.append_basic_block(func, "wake");

                    builder.position_at_end(entry);
                    let addr_i64 = func
                        .get_nth_param(0)
                        .or_internal("missing param 0")?
                        .into_int_value();
                    let count = func
                        .get_nth_param(1)
                        .or_internal("missing param 1")?
                        .into_int_value();

                    let has_count = builder
                        .build_int_compare(
                            IntPredicate::SGT,
                            count,
                            i64_type.const_zero(),
                            "has_count",
                        )
                        .or_llvm_err()?;
                    builder
                        .build_conditional_branch(has_count, wake_bb, noop_bb)
                        .or_llvm_err()?;

                    builder.position_at_end(noop_bb);
                    builder
                        .build_return(Some(&i64_type.const_zero()))
                        .or_llvm_err()?;

                    builder.position_at_end(wake_bb);
                    let addr_ptr = builder
                        .build_int_to_ptr(addr_i64, ptr_type, "addr_ptr")
                        .or_llvm_err()?;
                    let is_all = builder
                        .build_int_compare(
                            IntPredicate::SGT,
                            count,
                            i64_type.const_int(1, false),
                            "is_all",
                        )
                        .or_llvm_err()?;
                    let flag = builder
                        .build_select(is_all, ul_wake_all_op, ul_wait_op, "flag")
                        .or_llvm_err()?;

                    builder
                        .build_call(
                            ulock_wake_fn,
                            &[flag.into(), addr_ptr.into(), i64_type.const_zero().into()],
                            "",
                        )
                        .or_llvm_err()?;

                    builder
                        .build_return(Some(&i64_type.const_zero()))
                        .or_llvm_err()?;
                }
            }
        } else if target_is_linux(module)
            && (super::target_triple::target_is_x86_64(module) || target_is_aarch64(module))
        {
            // Linux direct syscall path: SYS_futex (x86_64 = 202, aarch64 = 98).
            // FUTEX_WAIT_PRIVATE = 128, FUTEX_WAKE_PRIVATE = 129.
            const FUTEX_WAIT_PRIVATE: u64 = 128;
            const FUTEX_WAKE_PRIVATE: u64 = 129;

            // verum_futex_wait(addr: i64, expected: i64, timeout_ns: i64) -> i64
            {
                let func = self.get_or_declare_fn(module, "verum_futex_wait", wait_fn_ty);
                if func.count_basic_blocks() == 0 {
                    let entry = ctx.append_basic_block(func, "entry");
                    let has_timeout = ctx.append_basic_block(func, "has_timeout");
                    let no_timeout = ctx.append_basic_block(func, "no_timeout");
                    let do_call = ctx.append_basic_block(func, "do_call");

                    builder.position_at_end(entry);
                    let addr_i64 = func
                        .get_nth_param(0)
                        .or_internal("missing param 0")?
                        .into_int_value();
                    let expected = func
                        .get_nth_param(1)
                        .or_internal("missing param 1")?
                        .into_int_value();
                    let timeout_ns = func
                        .get_nth_param(2)
                        .or_internal("missing param 2")?
                        .into_int_value();

                    // Allocate `struct timespec { tv_sec: i64, tv_nsec: i64 }` in entry block.
                    let ts_ty = i64_type.array_type(2);
                    let ts_alloca = builder.build_alloca(ts_ty, "timespec").or_llvm_err()?;

                    let has_to = builder
                        .build_int_compare(
                            IntPredicate::SGT,
                            timeout_ns,
                            i64_type.const_zero(),
                            "has_to",
                        )
                        .or_llvm_err()?;
                    builder
                        .build_conditional_branch(has_to, has_timeout, no_timeout)
                        .or_llvm_err()?;

                    builder.position_at_end(has_timeout);
                    let billion = i64_type.const_int(1_000_000_000, false);
                    let tv_sec = builder
                        .build_int_signed_div(timeout_ns, billion, "tv_sec")
                        .or_llvm_err()?;
                    let tv_nsec = builder
                        .build_int_signed_rem(timeout_ns, billion, "tv_nsec")
                        .or_llvm_err()?;
                    let zero_idx = i64_type.const_zero();
                    let one_idx = i64_type.const_int(1, false);
                    // SAFETY: `ts_alloca` is a 2-element `[2 x i64]` stack slot.
                    let sec_ptr = unsafe {
                        builder
                            .build_in_bounds_gep(ts_ty, ts_alloca, &[zero_idx, zero_idx], "sec_ptr")
                            .or_llvm_err()?
                    };
                    let nsec_ptr = unsafe {
                        builder
                            .build_in_bounds_gep(ts_ty, ts_alloca, &[zero_idx, one_idx], "nsec_ptr")
                            .or_llvm_err()?
                    };
                    builder.build_store(sec_ptr, tv_sec).or_llvm_err()?;
                    builder.build_store(nsec_ptr, tv_nsec).or_llvm_err()?;
                    let ts_ptr_i64 = builder
                        .build_ptr_to_int(ts_alloca, i64_type, "ts_ptr")
                        .or_llvm_err()?;
                    builder.build_unconditional_branch(do_call).or_llvm_err()?;

                    builder.position_at_end(no_timeout);
                    let null_ts = i64_type.const_zero();
                    builder.build_unconditional_branch(do_call).or_llvm_err()?;

                    builder.position_at_end(do_call);
                    let ts_phi = builder.build_phi(i64_type, "ts_arg").or_llvm_err()?;
                    ts_phi.add_incoming(&[(&ts_ptr_i64, has_timeout), (&null_ts, no_timeout)]);
                    let ts_arg = ts_phi.as_basic_value().into_int_value();
                    let expected_u32 = builder
                        .build_and(
                            expected,
                            i64_type.const_int(0xFFFF_FFFF, false),
                            "expected_u32",
                        )
                        .or_llvm_err()?;
                    let ret = super::syscall_registry::emit_named_linux_syscall(
                        &builder,
                        ctx,
                        module,
                        "SYS_FUTEX",
                        &[
                            addr_i64,
                            i64_type.const_int(FUTEX_WAIT_PRIVATE, false),
                            expected_u32,
                            ts_arg,
                            i64_type.const_zero(),
                            i64_type.const_zero(),
                        ],
                    )?;
                    builder.build_return(Some(&ret)).or_llvm_err()?;
                }
            }

            // verum_futex_wake(addr: i64, count: i64) -> i64
            {
                let func = self.get_or_declare_fn(module, "verum_futex_wake", wake_fn_ty);
                if func.count_basic_blocks() == 0 {
                    let entry = ctx.append_basic_block(func, "entry");
                    let noop_bb = ctx.append_basic_block(func, "noop");
                    let wake_bb = ctx.append_basic_block(func, "wake");

                    builder.position_at_end(entry);
                    let addr_i64 = func
                        .get_nth_param(0)
                        .or_internal("missing param 0")?
                        .into_int_value();
                    let count = func
                        .get_nth_param(1)
                        .or_internal("missing param 1")?
                        .into_int_value();

                    let has_count = builder
                        .build_int_compare(
                            IntPredicate::SGT,
                            count,
                            i64_type.const_zero(),
                            "has_count",
                        )
                        .or_llvm_err()?;
                    builder
                        .build_conditional_branch(has_count, wake_bb, noop_bb)
                        .or_llvm_err()?;

                    builder.position_at_end(noop_bb);
                    builder
                        .build_return(Some(&i64_type.const_zero()))
                        .or_llvm_err()?;

                    builder.position_at_end(wake_bb);
                    let max_i32 = i64_type.const_int(i32::MAX as u64, false);
                    let over_max = builder
                        .build_int_compare(IntPredicate::SGT, count, max_i32, "over_max")
                        .or_llvm_err()?;
                    let clamped = builder
                        .build_select(over_max, max_i32, count, "clamped_count")
                        .or_llvm_err()?
                        .into_int_value();
                    let ret = super::syscall_registry::emit_named_linux_syscall(
                        &builder,
                        ctx,
                        module,
                        "SYS_FUTEX",
                        &[
                            addr_i64,
                            i64_type.const_int(FUTEX_WAKE_PRIVATE, false),
                            clamped,
                            i64_type.const_zero(),
                            i64_type.const_zero(),
                            i64_type.const_zero(),
                        ],
                    )?;
                    builder.build_return(Some(&ret)).or_llvm_err()?;
                }
            }
        } else {
            // Unsupported target: never declare Darwin __ulock_* symbols.
            // Emit explicit failure traps so non-futex programs still lower;
            // futex call/instruction lowering sites also refuse at compile time.
            for (name, fn_ty) in [
                ("verum_futex_wait", wait_fn_ty),
                ("verum_futex_wake", wake_fn_ty),
            ] {
                let func = self.get_or_declare_fn(module, name, fn_ty);
                if func.count_basic_blocks() == 0 {
                    let entry = ctx.append_basic_block(func, "entry");
                    builder.position_at_end(entry);
                    self.emit_runtime_failure(
                        module,
                        &builder,
                        "native futex is unsupported on this target",
                    )?;
                }
            }
        }
        Ok(())
    }

    // ========================================================================
    // Context system — LLVM IR implementations
    // ========================================================================

    fn emit_context_system_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        use super::error::LlvmLoweringError;
        use verum_llvm::memory_buffer::MemoryBuffer;
        let bytes = MemoryBuffer::create_from_memory_range_copy(
            include_bytes!("context_slots.ll"), "VBC context bindings",
        );
        let ir = self.context.create_module_from_ir(bytes)
            .map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
        if module.get_global_metadata_size("verum.runtime.context_slots") != 0 {
            for entry in ir.get_functions().filter(|entry| {
                entry.count_basic_blocks() != 0
                    && entry.get_linkage() == verum_llvm::module::Linkage::External
            }) {
                let name = entry.get_name().to_str().map_err(|error| LlvmLoweringError::internal(error.to_string()))?;
                let installed = module.get_function(name).filter(|function| {
                    function.count_basic_blocks() != 0 && function.get_type() == entry.get_type()
                });
                if installed.is_none() {
                    return Err(LlvmLoweringError::internal(format!("incomplete installed context runtime at {name}")));
                }
            }
            return Ok(());
        }
        ir.set_triple(&module.get_triple());
        ir.set_data_layout(&module.get_data_layout());
        if super::target_triple::target_is_linux(module) || super::target_triple::target_is_freebsd(module) {
            // ELF initial-exec addresses the thread's loader-assigned storage
            // directly, including in PIC code, without a libc TLS resolver.
            for name in ["context.head", "context.depth"] {
                let global = ir.get_global(name).or_internal("missing context TLS storage")?;
                global.set_thread_local_mode(Some(verum_llvm::ThreadLocalMode::InitialExecTLSModel));
            }
        }
        module.link_in_module(ir).map_err(|error| LlvmLoweringError::internal(error.to_string()))
    }

    // ========================================================================
    // I/O declarations — exception handling extern declarations
    // ========================================================================

    fn emit_io_declarations(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        // Exception handling — extern declarations resolved at link time
        let decls: &[(&str, verum_llvm::types::FunctionType<'ctx>)] = &[
            ("verum_exception_push", ptr_type.fn_type(&[], false)),
            ("verum_exception_pop", void_type.fn_type(&[], false)),
            (
                "verum_exception_throw",
                void_type.fn_type(&[i64_type.into()], false),
            ),
            ("verum_exception_get", i64_type.fn_type(&[], false)),
        ];
        for (name, fn_type) in decls {
            if module.get_function(name).is_none() {
                module.add_function(name, *fn_type, None);
            }
        }
        Ok(())
    }

    // ========================================================================
    // Time functions
    // ========================================================================

    // ========================================================================
    // macOS — libSystem FFI declarations
    // ========================================================================

    // ========================================================================
    // GROUP 1: TLS + get_or_create_context — full LLVM IR
    // ========================================================================

    /// ExecutionContext layout constants (verified with offsetof).
    // One byte per exception slot records the issuing operation. The original
    // execution-context fields and jump-buffer layout keep their offsets.
    const EC_EXCEPTION_ORIGINS: u64 = 239168;
    const EXCEPTION_CAPACITY: u64 = 1024;
    // Encoded runtime type tag for explicit thrown values: 0 = untyped,
    // (type_id + 1) = exact VBC TypeId. Appended after origins so every
    // existing ExecutionContext offset stays unchanged.
    const EC_EXCEPTION_PENDING_TYPE: u64 = Self::EC_EXCEPTION_ORIGINS + Self::EXCEPTION_CAPACITY;
    const EC_EXCEPTION_TYPE_IDS: u64 = Self::EC_EXCEPTION_PENDING_TYPE + 8;
    const EC_EXCEPTION_LAST_TYPE: u64 =
        Self::EC_EXCEPTION_TYPE_IDS + Self::EXCEPTION_CAPACITY * 8;
    const EC_SIZE: u64 = Self::EC_EXCEPTION_LAST_TYPE + 8;
    const EXCEPTION_RAW: u64 = 1;
    const EXCEPTION_RUNTIME_PANIC: u64 = 2;
    const EXCEPTION_LOCATED_PANIC: u64 = 3;
    #[allow(dead_code)] // parked, T0310
    const EC_CACHED_EPOCH: u64 = 0;
    const EC_EXECUTION_TIER: u64 = 8;
    const EC_STACK_FRAMES: u64 = 16;
    const EC_STACK_DEPTH: u64 = 6160;
    const EC_CONTEXTS: u64 = 6168;
    const EC_CONTEXT_COUNT: u64 = 7704;
    #[allow(dead_code)] // parked, T0310
    const EC_THREAD_NAME: u64 = 7720;
    const EC_TLS_SLOTS: u64 = 7728;
    const EC_EXCEPTION_HANDLERS: u64 = 9776;
    const TLS_SLOT_COUNT: u64 = (Self::EC_EXCEPTION_HANDLERS - Self::EC_TLS_SLOTS) / 8;
    const EC_EXCEPTION_HANDLER_COUNT: u64 = 222768;
    const EC_DEFERS: u64 = 222776;
    const EC_DEFER_COUNT: u64 = 239160;
    const EC_EXCEPTION_ENTRY_SIZE: u64 = 208;
    const EC_DEFER_ENTRY_SIZE: u64 = 16;
    const EC_DEFER_CAPACITY: u64 =
        (Self::EC_DEFER_COUNT - Self::EC_DEFERS) / Self::EC_DEFER_ENTRY_SIZE;
    const EC_CONTEXT_ENTRY_SIZE: u64 = 24;
    const EC_STACK_FRAME_SIZE: u64 = 24;

    fn emit_tls_and_context_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i32_type = ctx.i32_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        // Global TLS key + initialized flag
        if module.get_global("__verum_tls_key").is_none() {
            let g = module.add_global(i64_type, None, "__verum_tls_key");
            g.set_initializer(&i64_type.const_zero());
            g.set_linkage(verum_llvm::module::Linkage::Internal);
        }
        if module.get_global("__verum_tls_initialized").is_none() {
            let g = module.add_global(i64_type, None, "__verum_tls_initialized");
            g.set_initializer(&i64_type.const_zero());
            g.set_linkage(verum_llvm::module::Linkage::Internal);
        }
        // Global for current_generator (GROUP 8)
        if module.get_global("__verum_current_generator").is_none() {
            let g = module.add_global(ptr_type, None, "__verum_current_generator");
            g.set_initializer(&ptr_type.const_null());
            g.set_linkage(verum_llvm::module::Linkage::Internal);
            if !target_is_linux(module) {
                g.set_thread_local(true);
            }
        }

        // On Linux (no-libc freestanding ELF), avoid pthread_key_* AND avoid
        // uninitialized %fs/tpidr_el0 TLS segments before CRT setup: maintain a
        // lock-protected BSS (tid -> ctx) table keyed by direct SYS_gettid,
        // with a lock-free fast-path slot for the main thread.
        if target_is_linux(module) {
            let i32_type = ctx.i32_type();
            const LINUX_TLS_SLOTS: u32 = 256;
            let tids_ty = i64_type.array_type(LINUX_TLS_SLOTS);
            let ctxs_ty = ptr_type.array_type(LINUX_TLS_SLOTS);
            let fast_tid_g = module.get_global("__verum_linux_fast_tid").unwrap_or_else(|| {
                let g = module.add_global(i64_type, None, "__verum_linux_fast_tid");
                g.set_initializer(&i64_type.const_zero());
                g.set_linkage(verum_llvm::module::Linkage::Internal);
                g
            });
            let fast_ctx_g = module.get_global("__verum_linux_fast_ctx").unwrap_or_else(|| {
                let g = module.add_global(ptr_type, None, "__verum_linux_fast_ctx");
                g.set_initializer(&ptr_type.const_null());
                g.set_linkage(verum_llvm::module::Linkage::Internal);
                g
            });
            let lock_g = module.get_global("__verum_linux_tls_lock").unwrap_or_else(|| {
                let g = module.add_global(i32_type, None, "__verum_linux_tls_lock");
                g.set_initializer(&i32_type.const_zero());
                g.set_linkage(verum_llvm::module::Linkage::Internal);
                g
            });
            let tids_g = module.get_global("__verum_linux_tls_tids").unwrap_or_else(|| {
                let g = module.add_global(tids_ty, None, "__verum_linux_tls_tids");
                g.set_initializer(&tids_ty.const_zero());
                g.set_linkage(verum_llvm::module::Linkage::Internal);
                g
            });
            let ctxs_g = module.get_global("__verum_linux_tls_ctxs").unwrap_or_else(|| {
                let g = module.add_global(ctxs_ty, None, "__verum_linux_tls_ctxs");
                g.set_initializer(&ctxs_ty.const_zero());
                g.set_linkage(verum_llvm::module::Linkage::Internal);
                g
            });

            // 1. tls_init(): no-op on freestanding Linux
            {
                let func = self.get_or_declare_fn(module, "tls_init", void_type.fn_type(&[], false));
                if func.count_basic_blocks() == 0 {
                    let builder = ctx.create_builder();
                    let entry = ctx.append_basic_block(func, "entry");
                    builder.position_at_end(entry);
                    builder.build_return(None).or_llvm_err()?;
                }
            }

            // 2. get_or_create_context() -> ptr (freestanding Linux SYS_gettid table)
            {
                let func = self.get_or_declare_fn(
                    module,
                    "get_or_create_context",
                    ptr_type.fn_type(&[], false),
                );
                if func.count_basic_blocks() == 0 {
                    let alloc_fn = self.get_or_declare_fn(
                        module,
                        "verum_alloc",
                        ptr_type.fn_type(&[i64_type.into()], false),
                    );
                    let builder = ctx.create_builder();
                    let entry = ctx.append_basic_block(func, "entry");
                    let fast_hit = ctx.append_basic_block(func, "fast_hit");
                    let spin = ctx.append_basic_block(func, "spin");
                    let scan = ctx.append_basic_block(func, "scan");
                    let check_slot = ctx.append_basic_block(func, "check_slot");
                    let hit_slot = ctx.append_basic_block(func, "hit_slot");
                    let check_empty = ctx.append_basic_block(func, "check_empty");
                    let alloc_slot = ctx.append_basic_block(func, "alloc_slot");
                    let set_fast = ctx.append_basic_block(func, "set_fast");
                    let finish_alloc = ctx.append_basic_block(func, "finish_alloc");
                    let next_slot = ctx.append_basic_block(func, "next_slot");
                    let overflow_fallback = ctx.append_basic_block(func, "overflow_fallback");

                    builder.position_at_end(entry);
                    let tid = super::syscall_registry::emit_named_linux_syscall(
                        &builder,
                        ctx,
                        module,
                        "SYS_GETTID",
                        &[],
                    )?;
                    let ft = builder
                        .build_load(i64_type, fast_tid_g.as_pointer_value(), "ft")
                        .or_llvm_err()?
                        .into_int_value();
                    let is_fast = builder
                        .build_int_compare(IntPredicate::EQ, ft, tid, "is_fast")
                        .or_llvm_err()?;
                    builder
                        .build_conditional_branch(is_fast, fast_hit, spin)
                        .or_llvm_err()?;

                    builder.position_at_end(fast_hit);
                    let fc = builder
                        .build_load(ptr_type, fast_ctx_g.as_pointer_value(), "fc")
                        .or_llvm_err()?;
                    builder.build_return(Some(&fc)).or_llvm_err()?;

                    builder.position_at_end(spin);
                    let cas = builder
                        .build_cmpxchg(
                            lock_g.as_pointer_value(),
                            i32_type.const_zero(),
                            i32_type.const_int(1, false),
                            verum_llvm::AtomicOrdering::Acquire,
                            verum_llvm::AtomicOrdering::Monotonic,
                        )
                        .or_llvm_err()?;
                    let ok = builder
                        .build_extract_value(cas, 1, "ok")
                        .or_llvm_err()?
                        .into_int_value();
                    builder
                        .build_conditional_branch(ok, scan, spin)
                        .or_llvm_err()?;

                    builder.position_at_end(scan);
                    let idx_phi = builder.build_phi(i64_type, "idx").or_llvm_err()?;
                    idx_phi.add_incoming(&[(&i64_type.const_zero(), spin)]);
                    let idx = idx_phi.as_basic_value().into_int_value();
                    let in_bounds = builder
                        .build_int_compare(
                            IntPredicate::ULT,
                            idx,
                            i64_type.const_int(LINUX_TLS_SLOTS as u64, false),
                            "in_bounds",
                        )
                        .or_llvm_err()?;
                    builder
                        .build_conditional_branch(in_bounds, check_slot, overflow_fallback)
                        .or_llvm_err()?;

                    builder.position_at_end(check_slot);
                    // SAFETY: `idx < LINUX_TLS_SLOTS` checked immediately above.
                    let tid_slot = unsafe {
                        builder
                            .build_in_bounds_gep(
                                tids_ty,
                                tids_g.as_pointer_value(),
                                &[i64_type.const_zero(), idx],
                                "tid_slot",
                            )
                            .or_llvm_err()?
                    };
                    let slot_tid = builder
                        .build_load(i64_type, tid_slot, "slot_tid")
                        .or_llvm_err()?
                        .into_int_value();
                    let is_match = builder
                        .build_int_compare(IntPredicate::EQ, slot_tid, tid, "is_match")
                        .or_llvm_err()?;
                    builder
                        .build_conditional_branch(is_match, hit_slot, check_empty)
                        .or_llvm_err()?;

                    builder.position_at_end(hit_slot);
                    // SAFETY: `idx < LINUX_TLS_SLOTS` checked above.
                    let ctx_slot_hit = unsafe {
                        builder
                            .build_in_bounds_gep(
                                ctxs_ty,
                                ctxs_g.as_pointer_value(),
                                &[i64_type.const_zero(), idx],
                                "ctx_slot_hit",
                            )
                            .or_llvm_err()?
                    };
                    let found_ctx = builder
                        .build_load(ptr_type, ctx_slot_hit, "found_ctx")
                        .or_llvm_err()?;
                    let unlock = builder
                        .build_store(lock_g.as_pointer_value(), i32_type.const_zero())
                        .or_llvm_err()?;
                    let _ = unlock.set_alignment(4);
                    let _ = unlock.set_atomic_ordering(verum_llvm::AtomicOrdering::Release);
                    builder.build_return(Some(&found_ctx)).or_llvm_err()?;

                    builder.position_at_end(check_empty);
                    let is_empty = builder
                        .build_int_compare(IntPredicate::EQ, slot_tid, i64_type.const_zero(), "is_empty")
                        .or_llvm_err()?;
                    builder
                        .build_conditional_branch(is_empty, alloc_slot, next_slot)
                        .or_llvm_err()?;

                    builder.position_at_end(next_slot);
                    let next_idx = builder
                        .build_int_add(idx, i64_type.const_int(1, false), "next_idx")
                        .or_llvm_err()?;
                    idx_phi.add_incoming(&[(&next_idx, next_slot)]);
                    builder.build_unconditional_branch(scan).or_llvm_err()?;

                    builder.position_at_end(alloc_slot);
                    let new_ctx = builder
                        .build_call(
                            alloc_fn,
                            &[i64_type.const_int(Self::EC_SIZE, false).into()],
                            "new_ctx",
                        )
                        .or_llvm_err()?
                        .basic_value_or("expected basic value")?
                        .into_pointer_value();
                    // SAFETY: GEP into newly allocated execution context at EC_EXECUTION_TIER.
                    let tier_ptr = unsafe {
                        builder
                            .build_gep(
                                i8_type,
                                new_ctx,
                                &[i64_type.const_int(Self::EC_EXECUTION_TIER, false)],
                                "tier_p",
                            )
                            .or_llvm_err()?
                    };
                    builder
                        .build_store(tier_ptr, i8_type.const_int(3, false))
                        .or_llvm_err()?;
                    // SAFETY: `idx < LINUX_TLS_SLOTS` checked above.
                    let ctx_slot_new = unsafe {
                        builder
                            .build_in_bounds_gep(
                                ctxs_ty,
                                ctxs_g.as_pointer_value(),
                                &[i64_type.const_zero(), idx],
                                "ctx_slot_new",
                            )
                            .or_llvm_err()?
                    };
                    builder.build_store(ctx_slot_new, new_ctx).or_llvm_err()?;
                    builder.build_store(tid_slot, tid).or_llvm_err()?;
                    let fast_unset = builder
                        .build_int_compare(
                            IntPredicate::EQ,
                            builder
                                .build_load(i64_type, fast_tid_g.as_pointer_value(), "ft2")
                                .or_llvm_err()?
                                .into_int_value(),
                            i64_type.const_zero(),
                            "fast_unset",
                        )
                        .or_llvm_err()?;
                    builder
                        .build_conditional_branch(fast_unset, set_fast, finish_alloc)
                        .or_llvm_err()?;

                    builder.position_at_end(set_fast);
                    builder
                        .build_store(fast_ctx_g.as_pointer_value(), new_ctx)
                        .or_llvm_err()?;
                    builder
                        .build_store(fast_tid_g.as_pointer_value(), tid)
                        .or_llvm_err()?;
                    builder
                        .build_unconditional_branch(finish_alloc)
                        .or_llvm_err()?;

                    builder.position_at_end(finish_alloc);
                    let unlock = builder
                        .build_store(lock_g.as_pointer_value(), i32_type.const_zero())
                        .or_llvm_err()?;
                    let _ = unlock.set_alignment(4);
                    let _ = unlock.set_atomic_ordering(verum_llvm::AtomicOrdering::Release);
                    builder.build_return(Some(&new_ctx)).or_llvm_err()?;

                    builder.position_at_end(overflow_fallback);
                    let unlock = builder
                        .build_store(lock_g.as_pointer_value(), i32_type.const_zero())
                        .or_llvm_err()?;
                    let _ = unlock.set_alignment(4);
                    let _ = unlock.set_atomic_ordering(verum_llvm::AtomicOrdering::Release);
                    let fallback_ctx = builder
                        .build_load(ptr_type, fast_ctx_g.as_pointer_value(), "fallback_ctx")
                        .or_llvm_err()?;
                    builder.build_return(Some(&fallback_ctx)).or_llvm_err()?;
                }
            }

            let get_context = module
                .get_function("get_or_create_context")
                .or_missing_fn("get_or_create_context")?;
            self.emit_tls_slot_base(module, Some(get_context))?;
            return Ok(());
        }

        // Declare pthread TLS functions — use i64 Verum ABI for all params
        // pthread_key_t is i64 on macOS, matches VBC FFI PthreadKey type
        let pthread_key_create_fn = self.get_or_declare_fn(
            module,
            "pthread_key_create",
            i64_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
        );
        // pthread_getspecific returns ptr, but VBC may declare as i64(i64)
        // Use i64 return to match VBC FFI convention
        let pthread_getspecific_fn = self.get_or_declare_fn(
            module,
            "pthread_getspecific",
            i64_type.fn_type(&[i64_type.into()], false),
        );
        let pthread_setspecific_fn = self.get_or_declare_fn(
            module,
            "pthread_setspecific",
            i64_type.fn_type(&[i64_type.into(), ptr_type.into()], false),
        );

        // 1. tls_init()
        {
            let fn_type = void_type.fn_type(&[], false);
            let func = self.get_or_declare_fn(module, "tls_init", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                let do_init = ctx.append_basic_block(func, "do_init");
                let done = ctx.append_basic_block(func, "done");
                builder.position_at_end(entry);
                let init_g = module
                    .get_global("__verum_tls_initialized")
                    .or_internal("missing __verum_tls_initialized global")?;
                let inited = builder
                    .build_load(i64_type, init_g.as_pointer_value(), "inited")
                    .or_llvm_err()?
                    .into_int_value();
                let is_init = builder
                    .build_int_compare(IntPredicate::NE, inited, i64_type.const_zero(), "ii")
                    .or_llvm_err()?;
                builder
                    .build_conditional_branch(is_init, done, do_init)
                    .or_llvm_err()?;
                builder.position_at_end(do_init);
                let key_g = module
                    .get_global("__verum_tls_key")
                    .or_internal("missing __verum_tls_key global")?;
                builder
                    .build_call(
                        pthread_key_create_fn,
                        &[
                            key_g.as_pointer_value().into(),
                            ptr_type.const_null().into(),
                        ],
                        "",
                    )
                    .or_llvm_err()?;
                builder
                    .build_store(init_g.as_pointer_value(), i64_type.const_int(1, false))
                    .or_llvm_err()?;
                builder.build_unconditional_branch(done).or_llvm_err()?;
                builder.position_at_end(done);
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 2. get_or_create_context() -> ptr
        {
            let fn_type = ptr_type.fn_type(&[], false);
            let func = self.get_or_declare_fn(module, "get_or_create_context", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let tls_init_fn = module.get_function("tls_init").or_missing_fn("tls_init")?;
                let alloc_fn = self.get_or_declare_fn(
                    module,
                    "verum_alloc",
                    ptr_type.fn_type(&[i64_type.into()], false),
                );
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                let have_ctx = ctx.append_basic_block(func, "have_ctx");
                let create_ctx = ctx.append_basic_block(func, "create_ctx");
                builder.position_at_end(entry);
                builder.build_call(tls_init_fn, &[], "").or_llvm_err()?;
                let key_g = module
                    .get_global("__verum_tls_key")
                    .or_internal("missing __verum_tls_key global")?;
                let key_i64 = builder
                    .build_load(i64_type, key_g.as_pointer_value(), "key_i64")
                    .or_llvm_err()?
                    .into_int_value();
                // Adapt key to match VBC-declared pthread_getspecific param type (may be i32 or i64)
                let getspec_param_type = pthread_getspecific_fn.get_type().get_param_types()[0];
                let key: verum_llvm::values::BasicValueEnum = if getspec_param_type.is_int_type()
                    && getspec_param_type.into_int_type().get_bit_width() == 32
                {
                    builder
                        .build_int_truncate(key_i64, ctx.i32_type(), "key32")
                        .or_llvm_err()?
                        .into()
                } else {
                    key_i64.into()
                };
                let existing_val = builder
                    .build_call(pthread_getspecific_fn, &[key.into()], "existing")
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?;
                // Handle both ptr and i64 return types (depends on VBC FFI declaration order)
                let existing = match existing_val {
                    verum_llvm::values::BasicValueEnum::PointerValue(p) => p,
                    verum_llvm::values::BasicValueEnum::IntValue(i) => builder
                        .build_int_to_ptr(i, ptr_type, "ctx_ptr")
                        .or_llvm_err()?,
                    _ => ptr_type.const_null(),
                };
                let is_null = builder.build_is_null(existing, "is_null").or_llvm_err()?;
                builder
                    .build_conditional_branch(is_null, create_ctx, have_ctx)
                    .or_llvm_err()?;
                builder.position_at_end(have_ctx);
                builder.build_return(Some(&existing)).or_llvm_err()?;
                builder.position_at_end(create_ctx);
                let new_ctx = builder
                    .build_call(
                        alloc_fn,
                        &[i64_type.const_int(Self::EC_SIZE, false).into()],
                        "new_ctx",
                    )
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?
                    .into_pointer_value();
                // Zero-init (verum_alloc already zeroes via memset)
                // Set execution_tier = 3
                // SAFETY: GEP into the execution context at the tier offset to set execution tier to AOT (3)
                let tier_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            new_ctx,
                            &[i64_type.const_int(Self::EC_EXECUTION_TIER, false)],
                            "tier_p",
                        )
                        .or_llvm_err()?
                };
                builder
                    .build_store(tier_ptr, i8_type.const_int(3, false))
                    .or_llvm_err()?;
                // Store via pthread_setspecific — adapt key to match VBC-declared param type
                let key2_i64 = builder
                    .build_load(i64_type, key_g.as_pointer_value(), "key2_i64")
                    .or_llvm_err()?
                    .into_int_value();
                let setspec_param_type = pthread_setspecific_fn.get_type().get_param_types()[0];
                let key2: verum_llvm::values::BasicValueEnum = if setspec_param_type.is_int_type()
                    && setspec_param_type.into_int_type().get_bit_width() == 32
                {
                    builder
                        .build_int_truncate(key2_i64, ctx.i32_type(), "key2_32")
                        .or_llvm_err()?
                        .into()
                } else {
                    key2_i64.into()
                };
                builder
                    .build_call(pthread_setspecific_fn, &[key2.into(), new_ctx.into()], "")
                    .or_llvm_err()?;
                builder.build_return(Some(&new_ctx)).or_llvm_err()?;
            }
        }

        let get_context = module.get_function("get_or_create_context").or_missing_fn("get_or_create_context")?;
        self.emit_tls_slot_base(module, Some(get_context))?;
        Ok(())
    }

    // ========================================================================
    // GROUP 2: Stack frames + panic — full LLVM IR
    // ========================================================================

    fn emit_stack_frame_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let get_ctx_fn = self.get_or_declare_fn(
            module,
            "get_or_create_context",
            ptr_type.fn_type(&[], false),
        );

        // 5. verum_push_stack_frame(name: ptr, file: ptr, line: i32, col: i32)
        {
            let fn_type = void_type.fn_type(
                &[
                    ptr_type.into(),
                    ptr_type.into(),
                    i32_type.into(),
                    i32_type.into(),
                ],
                false,
            );
            let func = self.get_or_declare_fn(module, "verum_push_stack_frame", fn_type);
            Self::clear_runtime_body(func)?;
            let builder = ctx.create_builder();
            let entry = ctx.append_basic_block(func, "entry");
            let do_push = ctx.append_basic_block(func, "do_push");
            let done = ctx.append_basic_block(func, "done");
            builder.position_at_end(entry);
            let name = func.get_nth_param(0).or_internal("missing param 0")?;
            let file = func.get_nth_param(1).or_internal("missing param 1")?;
            let line = func.get_nth_param(2).or_internal("missing param 2")?;
            let col = func.get_nth_param(3).or_internal("missing param 3")?;
            let ec = builder
                .build_call(get_ctx_fn, &[], "ctx")
                .or_llvm_err()?
            .basic_value_or("expected basic value")?
                .into_pointer_value();
            // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
            let depth_ptr = unsafe {
                builder
                    .build_gep(
                        i8_type,
                        ec,
                        &[i64_type.const_int(Self::EC_STACK_DEPTH, false)],
                        "dp",
                    )
                    .or_llvm_err()?
            };
            let depth = builder
                .build_load(i64_type, depth_ptr, "depth")
                .or_llvm_err()?
                .into_int_value();
            let max_depth = i64_type.const_int(256, false);
            let in_bounds = builder
                .build_int_compare(IntPredicate::ULT, depth, max_depth, "ib")
                .or_llvm_err()?;
            builder
                .build_conditional_branch(in_bounds, do_push, done)
                .or_llvm_err()?;
            builder.position_at_end(do_push);
            // frame_offset = EC_STACK_FRAMES + depth * 24
            let frame_off = builder
                .build_int_mul(
                    depth,
                    i64_type.const_int(Self::EC_STACK_FRAME_SIZE, false),
                    "fo",
                )
                .or_llvm_err()?;
            let frame_base = builder
                .build_int_add(
                    frame_off,
                    i64_type.const_int(Self::EC_STACK_FRAMES, false),
                    "fb",
                )
                .or_llvm_err()?;
            // SAFETY: GEP into the execution context stack frames region at computed offset; depth < 256 (checked above)
            let frame_ptr = unsafe {
                builder
                    .build_gep(i8_type, ec, &[frame_base], "fp")
                    .or_llvm_err()?
            };
            // Store function_name at offset 0
            builder.build_store(frame_ptr, name).or_llvm_err()?;
            // Store file_name at offset 8
            // SAFETY: GEP into the 24-byte stack frame at offset 8 (file_name field)
            let fp8 = unsafe {
                builder
                    .build_gep(i8_type, frame_ptr, &[i64_type.const_int(8, false)], "fp8")
                    .or_llvm_err()?
            };
            builder.build_store(fp8, file).or_llvm_err()?;
            // Store line at offset 16
            // SAFETY: GEP into the 24-byte stack frame at offset 16 (line number)
            let fp16 = unsafe {
                builder
                    .build_gep(i8_type, frame_ptr, &[i64_type.const_int(16, false)], "fp16")
                    .or_llvm_err()?
            };
            builder.build_store(fp16, line).or_llvm_err()?;
            // Store col at offset 20
            // SAFETY: GEP into the 24-byte stack frame at offset 20 (column number)
            let fp20 = unsafe {
                builder
                    .build_gep(i8_type, frame_ptr, &[i64_type.const_int(20, false)], "fp20")
                    .or_llvm_err()?
            };
            builder.build_store(fp20, col).or_llvm_err()?;
            // Increment depth
            let new_depth = builder
                .build_int_add(depth, i64_type.const_int(1, false), "nd")
                .or_llvm_err()?;
            builder.build_store(depth_ptr, new_depth).or_llvm_err()?;
            builder.build_unconditional_branch(done).or_llvm_err()?;
            builder.position_at_end(done);
            builder.build_return(None).or_llvm_err()?;
        }

        // 6. verum_pop_stack_frame()
        {
            let fn_type = void_type.fn_type(&[], false);
            let func = self.get_or_declare_fn(module, "verum_pop_stack_frame", fn_type);
            Self::clear_runtime_body(func)?;
            let builder = ctx.create_builder();
            let entry = ctx.append_basic_block(func, "entry");
            builder.position_at_end(entry);
            let ec = builder
                .build_call(get_ctx_fn, &[], "ctx")
                .or_llvm_err()?
            .basic_value_or("expected basic value")?
                .into_pointer_value();
            // SAFETY: GEP into the execution context at the stack_depth offset for pop_stack_frame
            let depth_ptr = unsafe {
                builder
                    .build_gep(
                        i8_type,
                        ec,
                        &[i64_type.const_int(Self::EC_STACK_DEPTH, false)],
                        "dp",
                    )
                    .or_llvm_err()?
            };
            let depth = builder
                .build_load(i64_type, depth_ptr, "depth")
                .or_llvm_err()?
                .into_int_value();
            let is_pos = builder
                .build_int_compare(IntPredicate::SGT, depth, i64_type.const_zero(), "ip")
                .or_llvm_err()?;
            let new_depth = builder
                .build_int_sub(depth, i64_type.const_int(1, false), "nd")
                .or_llvm_err()?;
            let final_depth = builder
                .build_select(is_pos, new_depth, i64_type.const_zero(), "fd")
                .or_llvm_err()?;
            builder.build_store(depth_ptr, final_depth).or_llvm_err()?;
            builder.build_return(None).or_llvm_err()?;
        }
        Ok(())
    }

    // 7. verum_panic(msg: ptr, len: i64, …) — body shape selected by
    //  `self.panic_strategy` (sourced from `[runtime].panic`).
    //

    // Both branches first emit "PANIC: " + msg + "\n" to stderr so
    // the user always sees the failure reason regardless of
    // strategy. The branches diverge on what follows:
    //

    //  - Unwind: pass an owned message packet to verum_exception_throw. That function
    //  longjmps to the topmost installed handler if one exists
    //  (running defers via verum_defer_run_to on the way), or
    //  falls through to _exit(134) when no handler is on the
    //  stack. Closes #(unfinished) — pre-fix the body always
    //  took the abort path regardless of `[runtime].panic`.
    //

    //  - Abort: skip exception infrastructure entirely, call
    //  _exit(1) immediately. Defers do NOT run.
    //

    // The choice between the two is honest: `[runtime].panic =
    // "abort"` callers get smaller binaries (no exception-table
    // emission triggered by reachable verum_exception_throw) and
    // immediate process death; `[runtime].panic = "unwind"` callers
    // (the documented default) get catchable panics via
    // try { … } catch { … }.
    fn emit_panic_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let _i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        // verum_panic has multiple signatures in the codebase; handle the common 2-arg version
        let fn_type = void_type.fn_type(
            &[
                ptr_type.into(),
                i64_type.into(),
                ptr_type.into(),
                ctx.i32_type().into(),
            ],
            false,
        );
        let func = self.get_or_declare_fn(module, "verum_panic", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }
        // The name can be held by a same-name IMPOSTOR (a call site
        // speculatively declared `verum_panic` 1-param): defining the
        // canonical 2-param (msg, len) body into it dereferences a
        // missing param and aborts the WHOLE module lowering
        // ("missing param 1", task #22 — the 4th such site, found via
        // the track_caller or_internal trace). Skip the definition;
        // the mismatched declaration resolves at link time.
        if func.count_params() < 2 {
            return Ok(());
        }

        let write_fn = if target_is_linux(module) || target_is_windows(module) {
            self.get_or_declare_fn(
                module,
                "verum_os_write",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            )
        } else {
            self.get_or_declare_fn(
                module,
                "write",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            )
        };

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let msg = func.get_nth_param(0).or_internal("missing param 0")?;
        let len = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_int_value();

        let stderr_fd = i64_type.const_int(2, false);
        // Write "PANIC: "
        let prefix = builder
            .build_global_string_ptr("PANIC: ", "panic_prefix")
            .or_llvm_err()?;
        builder
            .build_call(
                write_fn,
                &[
                    stderr_fd.into(),
                    prefix.as_pointer_value().into(),
                    i64_type.const_int(7, false).into(),
                ],
                "",
            )
            .or_llvm_err()?;
        // Write message
        let has_msg = builder
            .build_int_compare(IntPredicate::SGT, len, i64_type.const_zero(), "hm")
            .or_llvm_err()?;
        let write_len = builder
            .build_select(has_msg, len, i64_type.const_zero(), "wl")
            .or_llvm_err()?;
        builder
            .build_call(
                write_fn,
                &[stderr_fd.into(), msg.into(), write_len.into()],
                "",
            )
            .or_llvm_err()?;
        // Write newline
        let nl = builder.build_global_string_ptr("\n", "nl").or_llvm_err()?;
        builder
            .build_call(
                write_fn,
                &[
                    stderr_fd.into(),
                    nl.as_pointer_value().into(),
                    i64_type.const_int(1, false).into(),
                ],
                "",
            )
            .or_llvm_err()?;

        match self.panic_strategy {
            super::vbc_lowering::PanicStrategy::Unwind => {
                // T1536: private message packet. A catch boundary constructs
                // its own declared public error nominal; no public TypeId is
                // guessed here. Text copies its bytes before stack unwinding.
                let text_fn = self.get_or_declare_fn(
                    module,
                    "verum_text_from_stride",
                    i64_type.fn_type(&[ptr_type.into(), i64_type.into(), i64_type.into()], false),
                );
                let message = builder.build_call(
                    text_fn,
                    &[msg.into(), write_len.into(), i64_type.const_int(1, false).into()],
                    "panic_message",
                ).or_llvm_err()?.basic_value_or("panic message returned void")?;
                let packet_value = self.panic_packet(&builder, module, &[message.into_int_value()])?;
                let throw_fn = self.get_or_declare_fn(
                    module,
                    "verum_exception_raise",
                    void_type.fn_type(&[i64_type.into(), ctx.i8_type().into()], false),
                );
                builder
                    .build_call(throw_fn, &[packet_value.into(),
                        ctx.i8_type().const_int(Self::EXCEPTION_RUNTIME_PANIC, false).into()], "")
                    .or_llvm_err()?;
                builder.build_unreachable().or_llvm_err()?;
            }
            super::vbc_lowering::PanicStrategy::Abort => {
                // Direct abort path — skip exception infrastructure entirely.
                // Exit code 1 matches Tier 0 interpreter; use verum_os_exit
                // (direct SYS_exit_group / ExitProcess) on Linux and Windows.
                let exit_name = if target_is_linux(module) || target_is_windows(module) {
                    "verum_os_exit"
                } else {
                    "_exit"
                };
                let exit_fn = self.get_or_declare_fn(
                    module,
                    exit_name,
                    void_type.fn_type(&[ctx.i32_type().into()], false),
                );
                builder
                    .build_call(exit_fn, &[ctx.i32_type().const_int(1, false).into()], "")
                    .or_llvm_err()?;
                builder.build_unreachable().or_llvm_err()?;
            }
        }
        Ok(())
    }

    /// The two runtime panic issuers create private records with known extents.
    fn panic_packet(&self, b: &Builder<'ctx>, module: &Module<'ctx>, fields: &[IntValue<'ctx>])
        -> super::error::Result<IntValue<'ctx>>
    {
        let ctx = self.context;
        let word = ctx.i64_type();
        let header = super::runtime::RuntimeLowering::OBJECT_HEADER_SIZE;
        let ptr = super::runtime::RuntimeLowering::new(ctx).lower_new_object(b, module, fields.len() as u32)?;
        b.build_store(ptr, ctx.i32_type().const_int(verum_common::layout::SYNTHETIC_RECORD_TYPE_ID as u64, false)).or_llvm_err()?;
        // SAFETY: the exact allocation above contains the native header and all source fields.
        unsafe {
            let field = b.build_in_bounds_gep(ctx.i8_type(), ptr, &[word.const_int(12, false)], "panic_size").or_llvm_err()?;
            b.build_store(field, ctx.i32_type().const_int(header + fields.len() as u64 * 8, false)).or_llvm_err()?;
            for (index, value) in fields.iter().enumerate() {
                let slot = b.build_in_bounds_gep(ctx.i8_type(), ptr, &[word.const_int(header + index as u64 * 8, false)],
                    "panic_field").or_llvm_err()?;
                b.build_store(slot, *value).or_llvm_err()?;
            }
        }
        b.build_ptr_to_int(ptr, word, "panic_packet").or_llvm_err()
    }

    fn emit_located_panic(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let ptr = ctx.ptr_type(AddressSpace::default());
        let void = ctx.void_type();
        let function = self.get_or_declare_fn(module, "verum_panic_at", void.fn_type(&[word.into(); 4], false));
        if function.count_basic_blocks() != 0 { return Ok(()); }
        let b = ctx.create_builder();
        b.position_at_end(ctx.append_basic_block(function, "entry"));
        if self.panic_strategy == super::vbc_lowering::PanicStrategy::Abort {
            let exit_name = if target_is_linux(module) || target_is_windows(module) {
                "verum_os_exit"
            } else {
                "_exit"
            };
            let exit = self.get_or_declare_fn(module, exit_name, void.fn_type(&[ctx.i32_type().into()], false));
            b.build_call(exit, &[ctx.i32_type().const_int(101, false).into()], "").or_llvm_err()?;
        } else {
            let data = self.get_or_declare_fn(module, "verum_text_get_ptr", ptr.fn_type(&[word.into()], false));
            let length = self.get_or_declare_fn(module, "verum_text_byte_len", word.fn_type(&[word.into()], false));
            let copy = self.get_or_declare_fn(module, "verum_text_from_stride", word.fn_type(&[ptr.into(), word.into(), word.into()], false));
            let mut fields = [word.const_zero(); 4];
            for (index, field) in fields.iter_mut().enumerate() {
                let argument = function.get_nth_param(index as u32).or_internal("panic operand")?;
                *field = if index < 2 {
                    let bytes = b.build_call(data, &[argument.into()], "bytes").or_llvm_err()?.basic_value_or("panic text data")?;
                    let size = b.build_call(length, &[argument.into()], "size").or_llvm_err()?.basic_value_or("panic text size")?;
                    b.build_call(copy, &[bytes.into(), size.into(), word.const_int(1, false).into()], "owned_text").or_llvm_err()?
                        .basic_value_or("owned panic text")?.into_int_value()
                } else { argument.into_int_value() };
            }
            let packet = self.panic_packet(&b, module, &fields)?;
            let raise = self.get_or_declare_fn(module, "verum_exception_raise", void.fn_type(&[word.into(), ctx.i8_type().into()], false));
            b.build_call(raise, &[packet.into(), ctx.i8_type().const_int(Self::EXCEPTION_LOCATED_PANIC, false).into()], "").or_llvm_err()?;
        }
        b.build_unreachable().or_llvm_err()?;
        Ok(())
    }

    /// Transfer both Text owners after validating the issuer-specific extent.
    fn emit_panic_unpack(&self, module: &Module<'ctx>) -> super::error::Result<FunctionValue<'ctx>> {
        let ctx = self.context;
        let word = ctx.i64_type();
        let ptr = ctx.ptr_type(AddressSpace::default());
        let fields = ctx.struct_type(&[word.into(); 4], false);
        let function = self.get_or_declare_fn(module, "verum_panic_unpack",
            fields.fn_type(&[word.into(), ctx.i8_type().into()], false));
        function.set_linkage(verum_llvm::module::Linkage::Internal);
        if function.count_basic_blocks() != 0 { return Ok(function); }
        let b = ctx.create_builder();
        b.position_at_end(ctx.append_basic_block(function, "entry"));
        let value = function.get_nth_param(0).or_internal("panic packet")?.into_int_value();
        let packet = b.build_int_to_ptr(value, ptr, "packet").or_llvm_err()?;
        let origin = function.get_nth_param(1).or_internal("panic issuer")?.into_int_value();
        let invalid = ctx.append_basic_block(function, "invalid");
        let plain = ctx.append_basic_block(function, "plain");
        let located = ctx.append_basic_block(function, "located");
        b.build_switch(origin, invalid, &[
            (ctx.i8_type().const_int(Self::EXCEPTION_RUNTIME_PANIC, false), plain),
            (ctx.i8_type().const_int(Self::EXCEPTION_LOCATED_PANIC, false), located),
        ]).or_llvm_err()?;
        b.position_at_end(invalid);
        let trap = self.get_or_declare_fn(module, "llvm.trap", ctx.void_type().fn_type(&[], false));
        b.build_call(trap, &[], "").or_llvm_err()?;
        b.build_unreachable().or_llvm_err()?;
        for (entry, count) in [(plain, 1_u32), (located, 4)] {
            b.position_at_end(entry);
            let header = super::runtime::RuntimeLowering::OBJECT_HEADER_SIZE;
            let bytes = header + u64::from(count) * 8;
            let valid = super::object_storage::matches_os(ctx, &b, packet, bytes)?;
            let take = ctx.append_basic_block(function, "take");
            b.build_conditional_branch(valid, take, invalid).or_llvm_err()?;
            b.position_at_end(take);
            super::object_storage::consume(ctx, &b, packet)?;
            let mut result = fields.const_zero();
            for index in 0..count {
                // SAFETY: the selected panic issuer and exact native receipt prove every slot.
                let slot = unsafe { b.build_in_bounds_gep(ctx.i8_type(), packet,
                    &[word.const_int(header + u64::from(index) * 8, false)], "slot") }.or_llvm_err()?;
                let field = b.build_load(word, slot, "value").or_llvm_err()?;
                result = b.build_insert_value(result, field, index, "result").or_llvm_err()?.into_struct_value();
            }
            if count == 1 {
                let copy = self.get_or_declare_fn(module, "verum_text_from_stride", word.fn_type(&[ptr.into(), word.into(), word.into()], false));
                let empty = b.build_call(copy, &[ptr.const_null().into(), word.const_zero().into(), word.const_int(1, false).into()],
                    "empty_file").or_llvm_err()?.basic_value_or("empty panic file")?;
                result = b.build_insert_value(result, empty, 1, "plain_fields").or_llvm_err()?.into_struct_value();
            }
            super::object_storage::release_os(ctx, &b, module, packet, bytes)?;
            b.build_return(Some(&result)).or_llvm_err()?;
        }
        Ok(function)
    }

    // ========================================================================
    // GROUP 3: Exception handling — full LLVM IR
    // ========================================================================

    fn emit_exception_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let get_ctx_fn = self.get_or_declare_fn(
            module,
            "get_or_create_context",
            ptr_type.fn_type(&[], false),
        );

        let origin_type = i8_type;
        let raise_type = void_type.fn_type(&[i64_type.into(), origin_type.into()], false);
        let raise = self.get_or_declare_fn(module, "verum_exception_raise", raise_type);
        raise.set_linkage(verum_llvm::module::Linkage::Internal);
        let take_origin = self.get_or_declare_fn(
            module,
            "verum_exception_take_origin",
            origin_type.fn_type(&[], false),
        );
        take_origin.set_linkage(verum_llvm::module::Linkage::Internal);
        let set_type = self.get_or_declare_fn(
            module,
            "verum_exception_set_type",
            void_type.fn_type(&[i64_type.into()], false),
        );
        set_type.set_linkage(verum_llvm::module::Linkage::Internal);
        let take_type = self.get_or_declare_fn(
            module,
            "verum_exception_take_type",
            i64_type.fn_type(&[], false),
        );
        take_type.set_linkage(verum_llvm::module::Linkage::Internal);
        let last_type = self.get_or_declare_fn(
            module,
            "verum_exception_last_type",
            i64_type.fn_type(&[], false),
        );
        last_type.set_linkage(verum_llvm::module::Linkage::Internal);
        let trap = self.get_or_declare_fn(module, "llvm.trap", void_type.fn_type(&[], false));

        if set_type.count_basic_blocks() == 0 {
            let b = ctx.create_builder();
            b.position_at_end(ctx.append_basic_block(set_type, "entry"));
            let encoded = set_type
                .get_first_param()
                .or_internal("missing exception type tag")?;
            let ec = b
                .build_call(get_ctx_fn, &[], "ctx")
                .or_llvm_err()?
                .basic_value_or("missing execution context")?
                .into_pointer_value();
            // SAFETY: EC_EXCEPTION_PENDING_TYPE is a fixed 8-byte slot in ExecutionContext.
            let slot = unsafe {
                b.build_gep(
                    i8_type,
                    ec,
                    &[i64_type.const_int(Self::EC_EXCEPTION_PENDING_TYPE, false)],
                    "pending_type_slot",
                )
            }
            .or_llvm_err()?;
            b.build_store(slot, encoded).or_llvm_err()?;
            b.build_return(None).or_llvm_err()?;
        }

        if take_type.count_basic_blocks() == 0 {
            let b = ctx.create_builder();
            b.position_at_end(ctx.append_basic_block(take_type, "entry"));
            let ec = b
                .build_call(get_ctx_fn, &[], "ctx")
                .or_llvm_err()?
                .basic_value_or("missing execution context")?
                .into_pointer_value();
            // SAFETY: EC_EXCEPTION_HANDLER_COUNT is a fixed 8-byte slot in ExecutionContext.
            let count_slot = unsafe {
                b.build_gep(
                    i8_type,
                    ec,
                    &[i64_type.const_int(Self::EC_EXCEPTION_HANDLER_COUNT, false)],
                    "count_slot",
                )
            }
            .or_llvm_err()?;
            let count = b
                .build_load(i64_type, count_slot, "count")
                .or_llvm_err()?
                .into_int_value();
            let in_range = b
                .build_int_compare(
                    IntPredicate::ULT,
                    count,
                    i64_type.const_int(Self::EXCEPTION_CAPACITY, false),
                    "has_type_slot",
                )
                .or_llvm_err()?;
            let valid = ctx.append_basic_block(take_type, "valid_slot");
            let invalid = ctx.append_basic_block(take_type, "invalid_slot");
            b.build_conditional_branch(in_range, valid, invalid)
                .or_llvm_err()?;
            b.position_at_end(invalid);
            b.build_return(Some(&i64_type.const_zero()))
                .or_llvm_err()?;
            b.position_at_end(valid);
            let scaled = b
                .build_int_mul(count, i64_type.const_int(8, false), "type_idx_bytes")
                .or_llvm_err()?;
            let offset = b
                .build_int_add(
                    scaled,
                    i64_type.const_int(Self::EC_EXCEPTION_TYPE_IDS, false),
                    "type_slot_off",
                )
                .or_llvm_err()?;
            // SAFETY: count < EXCEPTION_CAPACITY bounds the slot inside EC_EXCEPTION_TYPE_IDS.
            let slot = unsafe { b.build_gep(i8_type, ec, &[offset], "type_slot") }.or_llvm_err()?;
            let encoded = b.build_load(i64_type, slot, "encoded_type").or_llvm_err()?;
            b.build_store(slot, i64_type.const_zero()).or_llvm_err()?;
            b.build_return(Some(&encoded)).or_llvm_err()?;
        }

        if last_type.count_basic_blocks() == 0 {
            let b = ctx.create_builder();
            b.position_at_end(ctx.append_basic_block(last_type, "entry"));
            let ec = b
                .build_call(get_ctx_fn, &[], "ctx")
                .or_llvm_err()?
                .basic_value_or("missing execution context")?
                .into_pointer_value();
            // SAFETY: EC_EXCEPTION_LAST_TYPE is a fixed 8-byte slot in ExecutionContext.
            let slot = unsafe {
                b.build_gep(
                    i8_type,
                    ec,
                    &[i64_type.const_int(Self::EC_EXCEPTION_LAST_TYPE, false)],
                    "last_type_slot",
                )
            }
            .or_llvm_err()?;
            let encoded = b
                .build_load(i64_type, slot, "encoded_last_type")
                .or_llvm_err()?
                .into_int_value();
            let is_none = b
                .build_int_compare(
                    IntPredicate::EQ,
                    encoded,
                    i64_type.const_zero(),
                    "is_untyped",
                )
                .or_llvm_err()?;
            let decoded = b
                .build_int_sub(encoded, i64_type.const_int(1, false), "decoded_type_id")
                .or_llvm_err()?;
            let result = b
                .build_select(
                    is_none,
                    i64_type.const_int(u64::MAX, false),
                    decoded,
                    "exception_type_id",
                )
                .or_llvm_err()?;
            b.build_return(Some(&result)).or_llvm_err()?;
        }

        self.emit_located_panic(module)?;
        let unpack = self.emit_panic_unpack(module)?;

        // 8. verum_exception_push() -> ptr
        // Returns pointer to jmp_buf for setjmp. Entry: { jmp_buf(192), value(i64), active(i32), defer_depth(i64) } = 208 bytes
        {
            let fn_type = ptr_type.fn_type(&[], false);
            let func = self.get_or_declare_fn(module, "verum_exception_push", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let ec = builder
                    .build_call(get_ctx_fn, &[], "ctx")
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?
                    .into_pointer_value();
                // Load handler count
                // SAFETY: GEP into the execution context at EC_EXCEPTION_HANDLER_COUNT to read the handler stack depth
                let cnt_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            ec,
                            &[i64_type.const_int(Self::EC_EXCEPTION_HANDLER_COUNT, false)],
                            "cnt_p",
                        )
                        .or_llvm_err()?
                };
                let cnt = builder
                    .build_load(i64_type, cnt_ptr, "cnt")
                    .or_llvm_err()?
                    .into_int_value();
                let room = builder.build_int_compare(IntPredicate::ULT, cnt,
                    i64_type.const_int(Self::EXCEPTION_CAPACITY, false), "handler_room").or_llvm_err()?;
                let available = ctx.append_basic_block(func, "available");
                let full = ctx.append_basic_block(func, "full");
                builder.build_conditional_branch(room, available, full).or_llvm_err()?;
                builder.position_at_end(full);
                builder.build_call(trap, &[], "").or_llvm_err()?;
                builder.build_unreachable().or_llvm_err()?;
                builder.position_at_end(available);
                // Compute entry ptr = ec + EC_EXCEPTION_HANDLERS + cnt * 208
                let entry_off = builder
                    .build_int_mul(
                        cnt,
                        i64_type.const_int(Self::EC_EXCEPTION_ENTRY_SIZE, false),
                        "eo",
                    )
                    .or_llvm_err()?;
                let base_off = builder
                    .build_int_add(
                        entry_off,
                        i64_type.const_int(Self::EC_EXCEPTION_HANDLERS, false),
                        "bo",
                    )
                    .or_llvm_err()?;
                // SAFETY: GEP into the execution context exception handler array at handlers[cnt]; cnt is bounded by max handler slots
                let entry_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[base_off], "ep")
                        .or_llvm_err()?
                };
                // Store defer_depth in entry at offset 200 (192 jmp_buf + 8 value)
                // SAFETY: GEP into the execution context at EC_DEFER_COUNT to snapshot the current defer stack depth
                let defer_cnt_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            ec,
                            &[i64_type.const_int(Self::EC_DEFER_COUNT, false)],
                            "dcp",
                        )
                        .or_llvm_err()?
                };
                let defer_depth = builder
                    .build_load(i64_type, defer_cnt_ptr, "dd")
                    .or_llvm_err()?;
                let dd_off = builder
                    .build_int_add(base_off, i64_type.const_int(200, false), "ddo")
                    .or_llvm_err()?;
                // SAFETY: GEP into exception handler entry at offset 200 (defer_depth field) within the entry selected by cnt
                let dd_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[dd_off], "ddp")
                        .or_llvm_err()?
                };
                builder.build_store(dd_ptr, defer_depth).or_llvm_err()?;
                // Increment count
                let new_cnt = builder
                    .build_int_add(cnt, i64_type.const_int(1, false), "nc")
                    .or_llvm_err()?;
                builder.build_store(cnt_ptr, new_cnt).or_llvm_err()?;
                // Return pointer to jmp_buf (offset 0 of entry)
                builder.build_return(Some(&entry_ptr)).or_llvm_err()?;
            }
        }

        // 9. verum_exception_pop()
        {
            let fn_type = void_type.fn_type(&[], false);
            let func = self.get_or_declare_fn(module, "verum_exception_pop", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let ec = builder
                    .build_call(get_ctx_fn, &[], "ctx")
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?
                    .into_pointer_value();
                // SAFETY: GEP into the execution context at EC_EXCEPTION_HANDLER_COUNT to read/decrement the handler count
                let cnt_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            ec,
                            &[i64_type.const_int(Self::EC_EXCEPTION_HANDLER_COUNT, false)],
                            "cnt_p",
                        )
                        .or_llvm_err()?
                };
                let cnt = builder
                    .build_load(i64_type, cnt_ptr, "cnt")
                    .or_llvm_err()?
                    .into_int_value();
                let is_pos = builder
                    .build_int_compare(IntPredicate::SGT, cnt, i64_type.const_zero(), "ip")
                    .or_llvm_err()?;
                let new_cnt = builder
                    .build_int_sub(cnt, i64_type.const_int(1, false), "nc")
                    .or_llvm_err()?;
                let final_cnt = builder
                    .build_select(is_pos, new_cnt, i64_type.const_zero(), "fc")
                    .or_llvm_err()?;
                builder.build_store(cnt_ptr, final_cnt).or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 10. verum_exception_throw(value: i64) — simplified: store value, longjmp
        {
            let fn_type = void_type.fn_type(&[i64_type.into()], false);
            let func = self.get_or_declare_fn(module, "verum_exception_throw", fn_type);
            if func.count_basic_blocks() == 0 {
                let builder = ctx.create_builder();
                builder.position_at_end(ctx.append_basic_block(func, "entry"));
                let value = func
                    .get_first_param()
                    .or_internal("throw operand missing")?;
                builder
                    .build_call(
                        raise,
                        &[
                            value.into(),
                            origin_type.const_int(Self::EXCEPTION_RAW, false).into(),
                        ],
                        "",
                    )
                    .or_llvm_err()?;
                builder.build_unreachable().or_llvm_err()?;
            }
            let func = raise;
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                func.add_attribute(
                    AttributeLoc::Function,
                    ctx.create_string_attribute("noreturn", ""),
                );
                let defer_run_fn = self.get_or_declare_fn(
                    module,
                    "verum_defer_run_to",
                    void_type.fn_type(&[i64_type.into()], false),
                );
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                let do_throw = ctx.append_basic_block(func, "do_throw");
                let no_handler = ctx.append_basic_block(func, "no_handler");
                builder.position_at_end(entry);
                let value = func
                    .get_first_param()
                    .or_internal("missing first param")?
                    .into_int_value();
                let ec = builder
                    .build_call(get_ctx_fn, &[], "ctx")
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?
                    .into_pointer_value();
                // Snapshot and clear any pending explicit throw type tag before
                // running defers or retiring a previous handler slot.
                // SAFETY: EC_EXCEPTION_PENDING_TYPE is a fixed 8-byte slot in ExecutionContext.
                let pending_type_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            ec,
                            &[i64_type.const_int(Self::EC_EXCEPTION_PENDING_TYPE, false)],
                            "pending_type_p",
                        )
                        .or_llvm_err()?
                };
                let raw_pending_type = builder
                    .build_load(i64_type, pending_type_ptr, "raw_pending_type")
                    .or_llvm_err()?
                    .into_int_value();
                builder
                    .build_store(pending_type_ptr, i64_type.const_zero())
                    .or_llvm_err()?;
                let raise_origin = func
                    .get_nth_param(1)
                    .or_internal("exception origin missing")?
                    .into_int_value();
                let is_raw_throw = builder
                    .build_int_compare(
                        IntPredicate::EQ,
                        raise_origin,
                        origin_type.const_int(Self::EXCEPTION_RAW, false),
                        "is_raw_throw",
                    )
                    .or_llvm_err()?;
                let effective_type = builder
                    .build_select(
                        is_raw_throw,
                        raw_pending_type,
                        i64_type.const_zero(),
                        "effective_type",
                    )
                    .or_llvm_err()?;
                // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
                let cnt_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            ec,
                            &[i64_type.const_int(Self::EC_EXCEPTION_HANDLER_COUNT, false)],
                            "cnt_p",
                        )
                        .or_llvm_err()?
                };
                let cnt = builder
                    .build_load(i64_type, cnt_ptr, "cnt")
                    .or_llvm_err()?
                    .into_int_value();
                let has_handler = builder
                    .build_int_compare(IntPredicate::SGT, cnt, i64_type.const_zero(), "hh")
                    .or_llvm_err()?;
                builder
                    .build_conditional_branch(has_handler, do_throw, no_handler)
                    .or_llvm_err()?;

                builder.position_at_end(do_throw);
                // Decrement count
                let new_cnt = builder
                    .build_int_sub(cnt, i64_type.const_int(1, false), "nc")
                    .or_llvm_err()?;
                builder.build_store(cnt_ptr, new_cnt).or_llvm_err()?;
                // Get entry at handlers[new_cnt]
                let entry_off = builder
                    .build_int_mul(
                        new_cnt,
                        i64_type.const_int(Self::EC_EXCEPTION_ENTRY_SIZE, false),
                        "eo",
                    )
                    .or_llvm_err()?;
                let base_off = builder
                    .build_int_add(
                        entry_off,
                        i64_type.const_int(Self::EC_EXCEPTION_HANDLERS, false),
                        "bo",
                    )
                    .or_llvm_err()?;
                // Read defer_depth from entry at offset 200
                let dd_off = builder
                    .build_int_add(base_off, i64_type.const_int(200, false), "ddo")
                    .or_llvm_err()?;
                // SAFETY: GEP into exception handler entry to read the saved defer depth at offset 200
                let dd_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[dd_off], "ddp")
                        .or_llvm_err()?
                };
                let saved_depth = builder.build_load(i64_type, dd_ptr, "sd").or_llvm_err()?;
                // Run defers down to saved depth
                builder
                    .build_call(defer_run_fn, &[saved_depth.into()], "")
                    .or_llvm_err()?;
                // Store exception value at entry offset 192
                let val_off = builder
                    .build_int_add(base_off, i64_type.const_int(192, false), "vo")
                    .or_llvm_err()?;
                // SAFETY: GEP into exception handler entry to store the exception value at offset 192
                let val_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[val_off], "vp")
                        .or_llvm_err()?
                };
                let origin_offset = builder.build_int_add(new_cnt,
                    i64_type.const_int(Self::EC_EXCEPTION_ORIGINS, false), "origin_offset").or_llvm_err()?;
                // SAFETY: this slot belonged to the bounded handler stack before the pop.
                let origin_slot = unsafe { builder.build_gep(i8_type, ec, &[origin_offset], "origin_slot") }.or_llvm_err()?;
                // A v64 handler may have left its packet unread. Retire its own
                // issuer before installing another value in this same slot.
                let previous = builder.build_load(origin_type, origin_slot, "previous_origin")
                    .or_llvm_err()?.into_int_value();
                let occupied = builder.build_int_compare(IntPredicate::NE, previous,
                    origin_type.const_zero(), "occupied").or_llvm_err()?;
                let retire = ctx.append_basic_block(func, "retire_previous");
                let publish = ctx.append_basic_block(func, "publish");
                builder.build_conditional_branch(occupied, retire, publish).or_llvm_err()?;
                builder.position_at_end(retire);
                let discard = self.get_or_declare_fn(module, "verum_exception_discard",
                    void_type.fn_type(&[], false));
                builder.build_call(discard, &[], "").or_llvm_err()?;
                builder.build_unconditional_branch(publish).or_llvm_err()?;
                builder.position_at_end(publish);
                builder.build_store(val_ptr, value).or_llvm_err()?;
                builder.build_store(origin_slot, func.get_nth_param(1).or_internal("exception origin missing")?).or_llvm_err()?;
                let type_idx_off = builder
                    .build_int_mul(new_cnt, i64_type.const_int(8, false), "type_idx_off")
                    .or_llvm_err()?;
                let type_slot_off = builder
                    .build_int_add(
                        type_idx_off,
                        i64_type.const_int(Self::EC_EXCEPTION_TYPE_IDS, false),
                        "type_slot_off",
                    )
                    .or_llvm_err()?;
                // SAFETY: new_cnt belonged to the bounded handler stack before the pop.
                let type_slot = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[type_slot_off], "type_slot")
                        .or_llvm_err()?
                };
                builder.build_store(type_slot, effective_type).or_llvm_err()?;
                // Get jmp_buf pointer (offset 0 of entry)
                // SAFETY: GEP to compute the end-of-buffer position; the offset is the sum of validated lengths that fit within the allocation
                let jmpbuf_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[base_off], "jb")
                        .or_llvm_err()?
                };
                // longjmp — cross-compilation-correct dispatch on the LLVM
                // module's TARGET triple (never host `cfg!`).
                //  * macOS: libSystem `longjmp` (acceptable per the no-libc
                //    boundary rule).
                //  * Linux / other Unix: libc-free via `llvm.eh.sjlj.longjmp`
                //    — the pair of the inline `llvm.eh.sjlj.setjmp` emitted at
                //    TryBegin (vbc_lowering.rs). Lowers to inline asm; no libc
                //    symbol. Takes only the buffer (the non-zero return value
                //    is fixed by the intrinsic). See
                //    `docs/architecture/no-libc-architecture.md`.
                if super::target_triple::target_is_darwin(module) {
                    let longjmp_fn = self.get_or_declare_fn(
                        module,
                        "longjmp",
                        void_type.fn_type(&[ptr_type.into(), i32_type.into()], false),
                    );
                    builder
                        .build_call(
                            longjmp_fn,
                            &[jmpbuf_ptr.into(), i32_type.const_int(1, false).into()],
                            "",
                        )
                        .or_llvm_err()?;
                } else {
                    let sjlj_longjmp_fn =
                        verum_llvm::intrinsics::Intrinsic::find("llvm.eh.sjlj.longjmp")
                            .and_then(|i| i.get_declaration(module, &[]))
                            .ok_or_else(|| {
                                super::error::LlvmLoweringError::internal(
                                    "llvm.eh.sjlj.longjmp intrinsic unavailable",
                                )
                            })?;
                    builder
                        .build_call(sjlj_longjmp_fn, &[jmpbuf_ptr.into()], "")
                        .or_llvm_err()?;
                }
                builder.build_unreachable().or_llvm_err()?;

                builder.position_at_end(no_handler);
                let located = builder.build_int_compare(IntPredicate::EQ,
                    func.get_nth_param(1).or_internal("exception issuer")?.into_int_value(),
                    origin_type.const_int(Self::EXCEPTION_LOCATED_PANIC, false), "public_panic").or_llvm_err()?;
                let code = builder.build_select(located, i32_type.const_int(101, false), i32_type.const_int(134, false),
                    "uncaught_exit_code").or_llvm_err()?;
                // No handler: terminate via target OS exit (SYS_exit_group on Linux)
                let exit_name = if target_is_linux(module) || target_is_windows(module) {
                    "verum_os_exit"
                } else {
                    "_exit"
                };
                let exit_fn = self.get_or_declare_fn(
                    module,
                    exit_name,
                    void_type.fn_type(&[ctx.i32_type().into()], false),
                );
                builder
                    .build_call(exit_fn, &[code.into()], "")
                    .or_llvm_err()?;
                builder.build_unreachable().or_llvm_err()?;
            }
        }

        // Consume the origin before cleanup or another handler can reenter.
        if take_origin.count_basic_blocks() == 0 {
            let builder = ctx.create_builder();
            builder.position_at_end(ctx.append_basic_block(take_origin, "entry"));
            let ec = builder
                .build_call(get_ctx_fn, &[], "ctx")
                .or_llvm_err()?
                .basic_value_or("missing execution context")?
                .into_pointer_value();
            // SAFETY: the execution context owns its fixed handler-count field.
            let count_slot = unsafe {
                builder.build_gep(
                    i8_type,
                    ec,
                    &[i64_type.const_int(Self::EC_EXCEPTION_HANDLER_COUNT, false)],
                    "count_slot",
                )
            }
            .or_llvm_err()?;
            let count = builder
                .build_load(i64_type, count_slot, "count")
                .or_llvm_err()?
                .into_int_value();
            let in_range = builder
                .build_int_compare(
                    IntPredicate::ULT,
                    count,
                    i64_type.const_int(Self::EXCEPTION_CAPACITY, false),
                    "has_slot",
                )
                .or_llvm_err()?;
            let valid = ctx.append_basic_block(take_origin, "valid_slot");
            let invalid = ctx.append_basic_block(take_origin, "invalid_slot");
            builder
                .build_conditional_branch(in_range, valid, invalid)
                .or_llvm_err()?;
            builder.position_at_end(invalid);
            builder
                .build_return(Some(&origin_type.const_zero()))
                .or_llvm_err()?;
            builder.position_at_end(valid);
            let offset = builder
                .build_int_add(
                    count,
                    i64_type.const_int(Self::EC_EXCEPTION_ORIGINS, false),
                    "origin_offset",
                )
                .or_llvm_err()?;
            // SAFETY: count is bounded by the capacity of the context-owned origin array.
            let slot =
                unsafe { builder.build_gep(i8_type, ec, &[offset], "origin") }.or_llvm_err()?;
            let origin = builder
                .build_load(origin_type, slot, "issuer")
                .or_llvm_err()?;
            builder
                .build_store(slot, origin_type.const_zero())
                .or_llvm_err()?;
            builder.build_return(Some(&origin)).or_llvm_err()?;
        }

        // Read the existing one-word exception value. The public getter transfers
        // the legacy representation, while dispositions take its issuer as well.
        {
            let fn_type = i64_type.fn_type(&[], false);
            let func = self.get_or_declare_fn(module, "verum_exception_value", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let ec = builder
                    .build_call(get_ctx_fn, &[], "ctx")
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?
                    .into_pointer_value();
                // Read from handlers[count] (the just-popped entry)
                // SAFETY: GEP into the execution context at EC_EXCEPTION_HANDLER_COUNT to find the current handler
                let cnt_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            ec,
                            &[i64_type.const_int(Self::EC_EXCEPTION_HANDLER_COUNT, false)],
                            "cnt_p",
                        )
                        .or_llvm_err()?
                };
                let cnt = builder
                    .build_load(i64_type, cnt_ptr, "cnt")
                    .or_llvm_err()?
                    .into_int_value();
                let entry_off = builder
                    .build_int_mul(
                        cnt,
                        i64_type.const_int(Self::EC_EXCEPTION_ENTRY_SIZE, false),
                        "eo",
                    )
                    .or_llvm_err()?;
                let val_off = builder
                    .build_int_add(
                        entry_off,
                        i64_type.const_int(Self::EC_EXCEPTION_HANDLERS + 192, false),
                        "vo",
                    )
                    .or_llvm_err()?;
                // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
                let val_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[val_off], "vp")
                        .or_llvm_err()?
                };
                let val = builder.build_load(i64_type, val_ptr, "val").or_llvm_err()?;
                builder.build_store(val_ptr, i64_type.const_zero()).or_llvm_err()?;
                builder.build_return(Some(&val)).or_llvm_err()?;
            }
        }
        let read = self.get_or_declare_fn(
            module,
            "verum_exception_value",
            i64_type.fn_type(&[], false),
        );
        read.set_linkage(verum_llvm::module::Linkage::Internal);
        self.emit_secondary_exception_report(module, take_origin, read, unpack)?;
        let fields = ctx.struct_type(&[i64_type.into(); 4], false);
        let take = self.get_or_declare_fn(module, "verum_exception_take_panic", fields.fn_type(&[], false));
        if take.count_basic_blocks() == 0 {
            let b = ctx.create_builder();
            b.position_at_end(ctx.append_basic_block(take, "entry"));
            let origin = b.build_call(take_origin, &[], "origin").or_llvm_err()?.basic_value_or("panic issuer")?.into_int_value();
            let decode = ctx.append_basic_block(take, "panic");
            let forward = ctx.append_basic_block(take, "forward_throw");
            let invalid = ctx.append_basic_block(take, "invalid");
            b.build_switch(origin, invalid, &[
                (origin_type.const_int(Self::EXCEPTION_RAW, false), forward),
                (origin_type.const_int(Self::EXCEPTION_RUNTIME_PANIC, false), decode),
                (origin_type.const_int(Self::EXCEPTION_LOCATED_PANIC, false), decode),
            ]).or_llvm_err()?;
            b.position_at_end(invalid);
            b.build_call(trap, &[], "").or_llvm_err()?;
            b.build_unreachable().or_llvm_err()?;
            b.position_at_end(forward);
            let saved_type = b.build_call(take_type, &[], "saved_type").or_llvm_err()?.basic_value_or("panic type")?;
            let value = b.build_call(read, &[], "value").or_llvm_err()?.basic_value_or("panic value")?;
            b.build_call(set_type, &[saved_type.into()], "").or_llvm_err()?;
            b.build_call(raise, &[value.into(), origin.into()], "").or_llvm_err()?;
            b.build_unreachable().or_llvm_err()?;
            b.position_at_end(decode);
            b.build_call(take_type, &[], "").or_llvm_err()?;
            let value = b.build_call(read, &[], "value").or_llvm_err()?.basic_value_or("panic value")?;
            let fields = b.build_call(unpack, &[value.into(), origin.into()], "fields").or_llvm_err()?
                .basic_value_or("panic fields")?;
            b.build_return(Some(&fields)).or_llvm_err()?;
        }
        let get =
            self.get_or_declare_fn(module, "verum_exception_get", i64_type.fn_type(&[], false));
        if get.count_basic_blocks() == 0 {
            let builder = ctx.create_builder();
            builder.position_at_end(ctx.append_basic_block(get, "entry"));
            let origin = builder
                .build_call(take_origin, &[], "origin")
                .or_llvm_err()?
                .basic_value_or("missing exception origin")?
                .into_int_value();
            let present = builder
                .build_int_compare(
                    IntPredicate::NE,
                    origin,
                    origin_type.const_zero(),
                    "present",
                )
                .or_llvm_err()?;
            let transfer = ctx.append_basic_block(get, "transfer");
            let empty = ctx.append_basic_block(get, "empty");
            builder
                .build_conditional_branch(present, transfer, empty)
                .or_llvm_err()?;
            builder.position_at_end(empty);
            let empty_ec = builder
                .build_call(get_ctx_fn, &[], "empty_ctx")
                .or_llvm_err()?
                .basic_value_or("missing execution context")?
                .into_pointer_value();
            // SAFETY: EC_EXCEPTION_LAST_TYPE is a fixed 8-byte slot in ExecutionContext.
            let empty_last = unsafe {
                builder.build_gep(
                    i8_type,
                    empty_ec,
                    &[i64_type.const_int(Self::EC_EXCEPTION_LAST_TYPE, false)],
                    "empty_last_type",
                )
            }
            .or_llvm_err()?;
            builder.build_store(empty_last, i64_type.const_zero()).or_llvm_err()?;
            builder
                .build_return(Some(&i64_type.const_zero()))
                .or_llvm_err()?;
            builder.position_at_end(transfer);
            let saved_type = builder
                .build_call(take_type, &[], "saved_type")
                .or_llvm_err()?
                .basic_value_or("missing exception type")?;
            let transfer_ec = builder
                .build_call(get_ctx_fn, &[], "transfer_ctx")
                .or_llvm_err()?
                .basic_value_or("missing execution context")?
                .into_pointer_value();
            // SAFETY: EC_EXCEPTION_LAST_TYPE is a fixed 8-byte slot in ExecutionContext.
            let transfer_last = unsafe {
                builder.build_gep(
                    i8_type,
                    transfer_ec,
                    &[i64_type.const_int(Self::EC_EXCEPTION_LAST_TYPE, false)],
                    "transfer_last_type",
                )
            }
            .or_llvm_err()?;
            builder.build_store(transfer_last, saved_type).or_llvm_err()?;
            let value = builder
                .build_call(read, &[], "value")
                .or_llvm_err()?
                .basic_value_or("missing exception value")?;
            let legacy = ctx.append_basic_block(get, "legacy");
            let located = ctx.append_basic_block(get, "located");
            let owns_site = builder.build_int_compare(IntPredicate::EQ, origin,
                origin_type.const_int(Self::EXCEPTION_LOCATED_PANIC, false), "owns_site").or_llvm_err()?;
            builder.build_conditional_branch(owns_site, located, legacy).or_llvm_err()?;
            builder.position_at_end(legacy);
            builder.build_return(Some(&value)).or_llvm_err()?;
            builder.position_at_end(located);
            // GetException retains its one-field packet ABI for older handlers.
            let fields = builder.build_call(unpack, &[value.into(), origin.into()], "fields").or_llvm_err()?
                .basic_value_or("located panic fields")?.into_struct_value();
            let message = builder.build_extract_value(fields, 0, "message").or_llvm_err()?.into_int_value();
            let file = builder.build_extract_value(fields, 1, "file").or_llvm_err()?;
            let free = self.get_or_declare_fn(module, "verum_text_free", void_type.fn_type(&[i64_type.into()], false));
            builder.build_call(free, &[file.into()], "").or_llvm_err()?;
            let packet = self.panic_packet(&builder, module, &[message])?;
            builder.build_return(Some(&packet)).or_llvm_err()?;
        }

        for (name, forward) in [
            ("verum_exception_discard", false),
            ("verum_exception_rethrow", true),
        ] {
            let function = self.get_or_declare_fn(module, name, void_type.fn_type(&[], false));
            if function.count_basic_blocks() > 0 {
                continue;
            }
            let builder = ctx.create_builder();
            builder.position_at_end(ctx.append_basic_block(function, "entry"));
            let origin = builder
                .build_call(take_origin, &[], "origin")
                .or_llvm_err()?
                .basic_value_or("missing exception origin")?
                .into_int_value();
            let issued = ctx.append_basic_block(function, "issued");
            let invalid = ctx.append_basic_block(function, "invalid");
            builder
                .build_switch(
                    origin,
                    invalid,
                    &[
                        (origin_type.const_int(Self::EXCEPTION_RAW, false), issued),
                        (origin_type.const_int(Self::EXCEPTION_LOCATED_PANIC, false), issued),
                        (
                            origin_type.const_int(Self::EXCEPTION_RUNTIME_PANIC, false),
                            issued,
                        ),
                    ],
                )
                .or_llvm_err()?;
            builder.position_at_end(invalid);
            builder.build_call(trap, &[], "").or_llvm_err()?;
            builder.build_unreachable().or_llvm_err()?;
            builder.position_at_end(issued);
            let saved_type = builder
                .build_call(take_type, &[], "saved_type")
                .or_llvm_err()?
                .basic_value_or("missing exception type")?;
            let value = builder
                .build_call(read, &[], "value")
                .or_llvm_err()?
                .basic_value_or("missing exception value")?
                .into_int_value();
            if forward {
                builder
                    .build_call(set_type, &[saved_type.into()], "")
                    .or_llvm_err()?;
                builder
                    .build_call(raise, &[value.into(), origin.into()], "")
                    .or_llvm_err()?;
                builder.build_unreachable().or_llvm_err()?;
                continue;
            }
            let located = ctx.append_basic_block(function, "located");
            let other = ctx.append_basic_block(function, "legacy_or_raw");
            let owns_site = builder.build_int_compare(IntPredicate::EQ, origin,
                origin_type.const_int(Self::EXCEPTION_LOCATED_PANIC, false), "owns_site").or_llvm_err()?;
            builder.build_conditional_branch(owns_site, located, other).or_llvm_err()?;
            builder.position_at_end(located);
            let fields = builder.build_call(unpack, &[value.into(), origin.into()], "fields").or_llvm_err()?
                .basic_value_or("located panic fields")?.into_struct_value();
            let free = self.get_or_declare_fn(module, "verum_text_free", void_type.fn_type(&[i64_type.into()], false));
            for index in 0..2 {
                let text = builder.build_extract_value(fields, index, "owned_text").or_llvm_err()?;
                builder.build_call(free, &[text.into()], "").or_llvm_err()?;
            }
            builder.build_return(None).or_llvm_err()?;
            builder.position_at_end(other);
            let raw = ctx.append_basic_block(function, "raw");
            let panic = ctx.append_basic_block(function, "runtime_panic");
            let owns_packet = builder
                .build_int_compare(
                    IntPredicate::EQ,
                    origin,
                    origin_type.const_int(Self::EXCEPTION_RUNTIME_PANIC, false),
                    "owns_packet",
                )
                .or_llvm_err()?;
            builder
                .build_conditional_branch(owns_packet, panic, raw)
                .or_llvm_err()?;
            builder.position_at_end(raw);
            builder.build_return(None).or_llvm_err()?;
            builder.position_at_end(panic);
            let packet = builder
                .build_int_to_ptr(value, ptr_type, "packet")
                .or_llvm_err()?;
            let header = super::runtime::RuntimeLowering::OBJECT_HEADER_SIZE;
            let bytes = header + verum_common::layout::VALUE_SLOT_SIZE;
            let extent = super::object_storage::matches_os(ctx, &builder, packet, bytes)?;
            let release = ctx.append_basic_block(function, "release_packet");
            builder
                .build_conditional_branch(extent, release, invalid)
                .or_llvm_err()?;
            builder.position_at_end(release);
            super::object_storage::consume(ctx, &builder, packet)?;
            // SAFETY: the issuing panic and exact extent establish the single Text slot.
            let slot = unsafe {
                builder.build_gep(
                    i8_type,
                    packet,
                    &[i64_type.const_int(header, false)],
                    "message_slot",
                )
            }
            .or_llvm_err()?;
            let message = builder
                .build_load(i64_type, slot, "message")
                .or_llvm_err()?;
            let free_text = self.get_or_declare_fn(
                module,
                "verum_text_free",
                void_type.fn_type(&[i64_type.into()], false),
            );
            builder
                .build_call(free_text, &[message.into()], "")
                .or_llvm_err()?;
            super::object_storage::release_os(ctx, &builder, module, packet, bytes)?;
            builder.build_return(None).or_llvm_err()?;
        }
        Ok(())
    }

    /// Consume a second exception after a user destructor has unwound. The first
    /// packet is held by its cleanup frame. Only runtime-issued panic packets
    /// carry the provenance needed to extract Text and a source location.
    fn emit_secondary_exception_report(
        &self,
        module: &Module<'ctx>,
        take_origin: FunctionValue<'ctx>,
        read: FunctionValue<'ctx>,
        unpack: FunctionValue<'ctx>,
    ) -> super::error::Result<()> {
        let ctx = self.context;
        let ptr = ctx.ptr_type(AddressSpace::default());
        let word = ctx.i64_type();
        let void = ctx.void_type();
        let function = self.get_or_declare_fn(
            module,
            "verum_exception_report_secondary",
            void.fn_type(&[ptr.into(), word.into()], false),
        );
        function.set_linkage(verum_llvm::module::Linkage::Internal);
        if function.count_basic_blocks() != 0 {
            return Ok(());
        }
        let b = ctx.create_builder();
        let block = |name| ctx.append_basic_block(function, name);
        b.position_at_end(block("entry"));
        let write = self.get_or_declare_fn(
            module,
            "write_stderr",
            void.fn_type(&[ptr.into(), word.into()], false),
        );
        let number = self.get_or_declare_fn(
            module,
            "write_stderr_int",
            void.fn_type(&[word.into()], false),
        );
        let bytes = self.get_or_declare_fn(
            module,
            "verum_text_get_ptr",
            ptr.fn_type(&[word.into()], false),
        );
        let length = self.get_or_declare_fn(
            module,
            "verum_text_byte_len",
            word.fn_type(&[word.into()], false),
        );
        let free = self.get_or_declare_fn(
            module,
            "verum_text_free",
            void.fn_type(&[word.into()], false),
        );
        let literal = |text: &str| -> super::error::Result<()> {
            let value = b
                .build_global_string_ptr(text, "secondary_text")
                .or_llvm_err()?;
            b.build_call(
                write,
                &[
                    value.as_pointer_value().into(),
                    word.const_int(text.len() as u64, false).into(),
                ],
                "",
            )
            .or_llvm_err()?;
            Ok(())
        };
        let print_text =
            |value: BasicValueEnum<'ctx>, len: BasicValueEnum<'ctx>| -> super::error::Result<()> {
                let data = b
                    .build_call(bytes, &[value.into()], "text_data")
                    .or_llvm_err()?
                    .basic_value_or("Text data")?;
                b.build_call(write, &[data.into(), len.into()], "")
                    .or_llvm_err()?;
                Ok(())
            };
        let origin = b
            .build_call(take_origin, &[], "origin")
            .or_llvm_err()?
            .basic_value_or("exception origin")?
            .into_int_value();
        let value = b
            .build_call(read, &[], "value")
            .or_llvm_err()?
            .basic_value_or("exception value")?;
        let prefix = function.get_nth_param(0).or_internal("Drop name")?;
        let len = function.get_nth_param(1).or_internal("Drop name length")?;
        b.build_call(write, &[prefix.into(), len.into()], "")
            .or_llvm_err()?;
        let raw = block("raw_throw");
        let panic = block("issued_panic");
        let bad = block("invalid_origin");
        let end = block("done");
        b.build_switch(
            origin,
            bad,
            &[
                (ctx.i8_type().const_int(Self::EXCEPTION_RAW, false), raw),
                (
                    ctx.i8_type()
                        .const_int(Self::EXCEPTION_RUNTIME_PANIC, false),
                    panic,
                ),
                (
                    ctx.i8_type()
                        .const_int(Self::EXCEPTION_LOCATED_PANIC, false),
                    panic,
                ),
            ],
        )
        .or_llvm_err()?;
        b.position_at_end(bad);
        let trap = self.get_or_declare_fn(module, "llvm.trap", void.fn_type(&[], false));
        b.build_call(trap, &[], "").or_llvm_err()?;
        b.build_unreachable().or_llvm_err()?;
        b.position_at_end(raw);
        literal("raw throw, payload word ")?;
        b.build_call(number, &[value.into()], "").or_llvm_err()?;
        b.build_unconditional_branch(end).or_llvm_err()?;
        b.position_at_end(panic);
        let fields = b
            .build_call(unpack, &[value.into(), origin.into()], "panic")
            .or_llvm_err()?
            .basic_value_or("panic fields")?
            .into_struct_value();
        let message = b.build_extract_value(fields, 0, "message").or_llvm_err()?;
        let file = b.build_extract_value(fields, 1, "file").or_llvm_err()?;
        let message_len = b
            .build_call(length, &[message.into()], "message_len")
            .or_llvm_err()?
            .basic_value_or("message length")?;
        print_text(message, message_len)?;
        let file_len = b
            .build_call(length, &[file.into()], "file_len")
            .or_llvm_err()?
            .basic_value_or("file length")?;
        let has_file = b
            .build_int_compare(
                IntPredicate::NE,
                file_len.into_int_value(),
                word.const_zero(),
                "has_file",
            )
            .or_llvm_err()?;
        let location = block("location");
        let release = block("release");
        b.build_conditional_branch(has_file, location, release)
            .or_llvm_err()?;
        b.position_at_end(location);
        literal(" at ")?;
        print_text(file, file_len)?;
        for index in 2..4 {
            literal(":")?;
            let position = b
                .build_extract_value(fields, index, "position")
                .or_llvm_err()?;
            b.build_call(number, &[position.into()], "").or_llvm_err()?;
        }
        b.build_unconditional_branch(release).or_llvm_err()?;
        b.position_at_end(release);
        for text in [message, file] {
            b.build_call(free, &[text.into()], "").or_llvm_err()?;
        }
        b.build_unconditional_branch(end).or_llvm_err()?;
        b.position_at_end(end);
        literal("\n")?;
        b.build_return(None).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // GROUP 3b: Defer — full LLVM IR
    // ========================================================================

    fn emit_defer_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let get_ctx_fn = self.get_or_declare_fn(
            module,
            "get_or_create_context",
            ptr_type.fn_type(&[], false),
        );

        // 12. verum_defer_push(fn: ptr, arg: i64)
        {
            let fn_type = void_type.fn_type(&[ptr_type.into(), i64_type.into()], false);
            let func = self.get_or_declare_fn(module, "verum_defer_push", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let cleanup = func.get_nth_param(0).or_internal("missing param 0")?;
                let arg = func.get_nth_param(1).or_internal("missing param 1")?;
                let ec = builder
                    .build_call(get_ctx_fn, &[], "ctx")
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?
                    .into_pointer_value();
                // SAFETY: GEP into the execution context at EC_DEFER_COUNT to read the current defer stack depth
                let cnt_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            ec,
                            &[i64_type.const_int(Self::EC_DEFER_COUNT, false)],
                            "cnt_p",
                        )
                        .or_llvm_err()?
                };
                let cnt = builder
                    .build_load(i64_type, cnt_ptr, "cnt")
                    .or_llvm_err()?
                    .into_int_value();
                // T2710: guard the fixed-size defer stack against overflow or corrupt depth
                // before writing `defers[cnt]`; unsigned ULT rejects both `cnt >= capacity`
                // and negative counts.
                let in_bounds = builder
                    .build_int_compare(
                        IntPredicate::ULT,
                        cnt,
                        i64_type.const_int(Self::EC_DEFER_CAPACITY, false),
                        "defer_in_bounds",
                    )
                    .or_llvm_err()?;
                let push_bb = ctx.append_basic_block(func, "defer_push_ok");
                let overflow_bb = ctx.append_basic_block(func, "defer_overflow");
                builder
                    .build_conditional_branch(in_bounds, push_bb, overflow_bb)
                    .or_llvm_err()?;

                builder.position_at_end(overflow_bb);
                self.emit_runtime_failure(
                    module,
                    &builder,
                    "defer stack overflow: maximum depth (1024) exceeded",
                )?;

                builder.position_at_end(push_bb);
                // Store fn at defers[cnt].cleanup (offset 222776 + cnt*16)
                let entry_off = builder
                    .build_int_mul(
                        cnt,
                        i64_type.const_int(Self::EC_DEFER_ENTRY_SIZE, false),
                        "eo",
                    )
                    .or_llvm_err()?;
                let fn_off = builder
                    .build_int_add(entry_off, i64_type.const_int(Self::EC_DEFERS, false), "fo")
                    .or_llvm_err()?;
                // SAFETY: GEP into the defer stack at defers[cnt].cleanup; cnt is bounded by the defer stack capacity
                let fn_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[fn_off], "fnp")
                        .or_llvm_err()?
                };
                builder.build_store(fn_ptr, cleanup).or_llvm_err()?;
                // Store arg at defers[cnt].arg (offset +8)
                let arg_off = builder
                    .build_int_add(fn_off, i64_type.const_int(8, false), "ao")
                    .or_llvm_err()?;
                // SAFETY: GEP into the defer entry at offset +8 (arg field) relative to the cleanup function pointer
                let arg_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[arg_off], "ap")
                        .or_llvm_err()?
                };
                builder.build_store(arg_ptr, arg).or_llvm_err()?;
                // Increment
                let new_cnt = builder
                    .build_int_add(cnt, i64_type.const_int(1, false), "nc")
                    .or_llvm_err()?;
                builder.build_store(cnt_ptr, new_cnt).or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 13. verum_defer_pop()
        {
            let fn_type = void_type.fn_type(&[], false);
            let func = self.get_or_declare_fn(module, "verum_defer_pop", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let ec = builder
                    .build_call(get_ctx_fn, &[], "ctx")
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?
                    .into_pointer_value();
                // SAFETY: GEP into the execution context at EC_DEFER_COUNT to read/decrement the defer stack depth
                let cnt_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            ec,
                            &[i64_type.const_int(Self::EC_DEFER_COUNT, false)],
                            "cnt_p",
                        )
                        .or_llvm_err()?
                };
                let cnt = builder
                    .build_load(i64_type, cnt_ptr, "cnt")
                    .or_llvm_err()?
                    .into_int_value();
                let is_pos = builder
                    .build_int_compare(IntPredicate::SGT, cnt, i64_type.const_zero(), "ip")
                    .or_llvm_err()?;
                let new_cnt = builder
                    .build_int_sub(cnt, i64_type.const_int(1, false), "nc")
                    .or_llvm_err()?;
                let final_cnt = builder
                    .build_select(is_pos, new_cnt, i64_type.const_zero(), "fc")
                    .or_llvm_err()?;
                builder.build_store(cnt_ptr, final_cnt).or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 14. verum_defer_run_to(target: i64)
        {
            let fn_type = void_type.fn_type(&[i64_type.into()], false);
            let func = self.get_or_declare_fn(module, "verum_defer_run_to", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                let loop_check = ctx.append_basic_block(func, "loop_check");
                let loop_body = ctx.append_basic_block(func, "loop_body");
                let done = ctx.append_basic_block(func, "done");
                builder.position_at_end(entry);
                let target = func
                    .get_first_param()
                    .or_internal("missing first param")?
                    .into_int_value();
                let ec = builder
                    .build_call(get_ctx_fn, &[], "ctx")
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?
                    .into_pointer_value();
                // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
                let cnt_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            ec,
                            &[i64_type.const_int(Self::EC_DEFER_COUNT, false)],
                            "cnt_p",
                        )
                        .or_llvm_err()?
                };
                builder
                    .build_unconditional_branch(loop_check)
                    .or_llvm_err()?;

                builder.position_at_end(loop_check);
                let cnt = builder
                    .build_load(i64_type, cnt_ptr, "cnt")
                    .or_llvm_err()?
                    .into_int_value();
                let above = builder
                    .build_int_compare(IntPredicate::UGT, cnt, target, "above")
                    .or_llvm_err()?;
                builder
                    .build_conditional_branch(above, loop_body, done)
                    .or_llvm_err()?;

                builder.position_at_end(loop_body);
                let new_cnt = builder
                    .build_int_sub(cnt, i64_type.const_int(1, false), "nc")
                    .or_llvm_err()?;
                builder.build_store(cnt_ptr, new_cnt).or_llvm_err()?;
                // Load cleanup fn + arg from defers[new_cnt]
                let entry_off = builder
                    .build_int_mul(
                        new_cnt,
                        i64_type.const_int(Self::EC_DEFER_ENTRY_SIZE, false),
                        "eo",
                    )
                    .or_llvm_err()?;
                let fn_off = builder
                    .build_int_add(entry_off, i64_type.const_int(Self::EC_DEFERS, false), "fo")
                    .or_llvm_err()?;
                // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
                let fn_p = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[fn_off], "fnp")
                        .or_llvm_err()?
                };
                let cleanup_fn_ptr = builder
                    .build_load(ptr_type, fn_p, "cfn")
                    .or_llvm_err()?
                    .into_pointer_value();
                let arg_off = builder
                    .build_int_add(fn_off, i64_type.const_int(8, false), "ao")
                    .or_llvm_err()?;
                // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
                let arg_p = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[arg_off], "ap")
                        .or_llvm_err()?
                };
                let arg_val = builder.build_load(i64_type, arg_p, "arg").or_llvm_err()?;
                // Call cleanup(arg) — fn(i64)->void
                let cleanup_ty = void_type.fn_type(&[i64_type.into()], false);
                builder
                    .build_indirect_call(cleanup_ty, cleanup_fn_ptr, &[arg_val.into()], "")
                    .or_llvm_err()?;
                builder
                    .build_unconditional_branch(loop_check)
                    .or_llvm_err()?;

                builder.position_at_end(done);
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 15. verum_defer_depth() -> i64
        {
            let fn_type = i64_type.fn_type(&[], false);
            let func = self.get_or_declare_fn(module, "verum_defer_depth", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let ec = builder
                    .build_call(get_ctx_fn, &[], "ctx")
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?
                    .into_pointer_value();
                // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
                let cnt_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            ec,
                            &[i64_type.const_int(Self::EC_DEFER_COUNT, false)],
                            "cnt_p",
                        )
                        .or_llvm_err()?
                };
                let cnt = builder.build_load(i64_type, cnt_ptr, "cnt").or_llvm_err()?;
                builder.build_return(Some(&cnt)).or_llvm_err()?;
            }
        }
        Ok(())
    }

    // ========================================================================
    // GROUP 4: Context provide/pop — full LLVM IR
    // ========================================================================

    fn emit_context_provide_pop_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();
        let get_ctx_fn = self.get_or_declare_fn(
            module,
            "get_or_create_context",
            ptr_type.fn_type(&[], false),
        );

        // 16. verum_context_provide(type_id: i64, value: ptr, destructor: ptr)
        {
            let fn_type =
                void_type.fn_type(&[i64_type.into(), ptr_type.into(), ptr_type.into()], false);
            let func = self.get_or_declare_fn(module, "verum_context_provide", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let type_id = func.get_nth_param(0).or_internal("missing param 0")?;
                let value = func.get_nth_param(1).or_internal("missing param 1")?;
                let destructor = func.get_nth_param(2).or_internal("missing param 2")?;
                let ec = builder
                    .build_call(get_ctx_fn, &[], "ctx")
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?
                    .into_pointer_value();
                // SAFETY: GEP into the execution context at EC_CONTEXT_COUNT to read the context binding stack depth
                let cnt_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            ec,
                            &[i64_type.const_int(Self::EC_CONTEXT_COUNT, false)],
                            "cnt_p",
                        )
                        .or_llvm_err()?
                };
                let cnt = builder
                    .build_load(i64_type, cnt_ptr, "cnt")
                    .or_llvm_err()?
                    .into_int_value();
                // Entry offset: EC_CONTEXTS + cnt * 24
                let entry_off = builder
                    .build_int_mul(
                        cnt,
                        i64_type.const_int(Self::EC_CONTEXT_ENTRY_SIZE, false),
                        "eo",
                    )
                    .or_llvm_err()?;
                let base_off = builder
                    .build_int_add(
                        entry_off,
                        i64_type.const_int(Self::EC_CONTEXTS, false),
                        "bo",
                    )
                    .or_llvm_err()?;
                // Store type_id at offset 0
                // SAFETY: GEP into the context bindings array at entry[cnt] offset 0 to store type_id
                let tid_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[base_off], "tp")
                        .or_llvm_err()?
                };
                builder.build_store(tid_ptr, type_id).or_llvm_err()?;
                // Store value at offset 8
                let val_off = builder
                    .build_int_add(base_off, i64_type.const_int(8, false), "vo")
                    .or_llvm_err()?;
                // SAFETY: GEP into the context binding entry at offset 8 to store the value
                let val_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[val_off], "vp")
                        .or_llvm_err()?
                };
                builder.build_store(val_ptr, value).or_llvm_err()?;
                // Store destructor at offset 16
                let dtor_off = builder
                    .build_int_add(base_off, i64_type.const_int(16, false), "do")
                    .or_llvm_err()?;
                // SAFETY: GEP into the context binding entry at offset 16 to store the destructor pointer
                let dtor_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[dtor_off], "dp")
                        .or_llvm_err()?
                };
                builder.build_store(dtor_ptr, destructor).or_llvm_err()?;
                // Increment
                let new_cnt = builder
                    .build_int_add(cnt, i64_type.const_int(1, false), "nc")
                    .or_llvm_err()?;
                builder.build_store(cnt_ptr, new_cnt).or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 17. verum_context_pop(type_id: i64)
        {
            let fn_type = void_type.fn_type(&[i64_type.into()], false);
            let func = self.get_or_declare_fn(module, "verum_context_pop", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                let search_loop = ctx.append_basic_block(func, "search");
                let found = ctx.append_basic_block(func, "found");
                let check_dtor = ctx.append_basic_block(func, "check_dtor");
                let call_dtor = ctx.append_basic_block(func, "call_dtor");
                let shift_loop = ctx.append_basic_block(func, "shift");
                let shift_body = ctx.append_basic_block(func, "shift_body");
                let done = ctx.append_basic_block(func, "done");
                let not_found = ctx.append_basic_block(func, "not_found");
                builder.position_at_end(entry);
                let type_id = func
                    .get_first_param()
                    .or_internal("missing first param")?
                    .into_int_value();
                let ec = builder
                    .build_call(get_ctx_fn, &[], "ctx")
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?
                    .into_pointer_value();
                // SAFETY: GEP into the execution context at EC_CONTEXT_COUNT to read the context binding count
                let cnt_ptr = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            ec,
                            &[i64_type.const_int(Self::EC_CONTEXT_COUNT, false)],
                            "cnt_p",
                        )
                        .or_llvm_err()?
                };
                let cnt = builder
                    .build_load(i64_type, cnt_ptr, "cnt")
                    .or_llvm_err()?
                    .into_int_value();
                let has = builder
                    .build_int_compare(IntPredicate::SGT, cnt, i64_type.const_zero(), "has")
                    .or_llvm_err()?;
                let start_idx = builder
                    .build_int_sub(cnt, i64_type.const_int(1, false), "si")
                    .or_llvm_err()?;
                builder
                    .build_conditional_branch(has, search_loop, not_found)
                    .or_llvm_err()?;

                // Search backward for matching type_id
                builder.position_at_end(search_loop);
                let idx_phi = builder.build_phi(i64_type, "idx").or_llvm_err()?;
                idx_phi.add_incoming(&[(&start_idx, entry)]);
                let idx = idx_phi.as_basic_value().into_int_value();
                let entry_off = builder
                    .build_int_mul(
                        idx,
                        i64_type.const_int(Self::EC_CONTEXT_ENTRY_SIZE, false),
                        "eo",
                    )
                    .or_llvm_err()?;
                let tid_off = builder
                    .build_int_add(
                        entry_off,
                        i64_type.const_int(Self::EC_CONTEXTS, false),
                        "to",
                    )
                    .or_llvm_err()?;
                // SAFETY: GEP into the context bindings array at entry[idx] to read the stored type_id for backward search
                let tid_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[tid_off], "tp")
                        .or_llvm_err()?
                };
                let stored_tid = builder
                    .build_load(i64_type, tid_ptr, "st")
                    .or_llvm_err()?
                    .into_int_value();
                let matches = builder
                    .build_int_compare(IntPredicate::EQ, stored_tid, type_id, "m")
                    .or_llvm_err()?;
                builder
                    .build_conditional_branch(matches, found, check_dtor)
                    .or_llvm_err()?;

                builder.position_at_end(check_dtor);
                let prev_idx = builder
                    .build_int_sub(idx, i64_type.const_int(1, false), "pi")
                    .or_llvm_err()?;
                let still_valid = builder
                    .build_int_compare(IntPredicate::SGE, prev_idx, i64_type.const_zero(), "sv")
                    .or_llvm_err()?;
                idx_phi.add_incoming(&[(&prev_idx, check_dtor)]);
                builder
                    .build_conditional_branch(still_valid, search_loop, not_found)
                    .or_llvm_err()?;

                builder.position_at_end(found);
                // Load destructor at offset 16
                let dtor_off = builder
                    .build_int_add(tid_off, i64_type.const_int(16, false), "do_off")
                    .or_llvm_err()?;
                // SAFETY: GEP into the context binding entry at offset 16 to load the destructor pointer
                let dtor_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[dtor_off], "dp")
                        .or_llvm_err()?
                };
                let dtor = builder
                    .build_load(ptr_type, dtor_ptr, "dtor")
                    .or_llvm_err()?
                    .into_pointer_value();
                let dtor_null = builder.build_is_null(dtor, "dn").or_llvm_err()?;
                // Load value at offset 8
                let val_off = builder
                    .build_int_add(tid_off, i64_type.const_int(8, false), "val_off")
                    .or_llvm_err()?;
                // SAFETY: GEP into the context binding entry at offset 8 to load the value for destructor call
                let val_ptr = unsafe {
                    builder
                        .build_gep(i8_type, ec, &[val_off], "vp")
                        .or_llvm_err()?
                };
                let val = builder.build_load(ptr_type, val_ptr, "val").or_llvm_err()?;
                builder
                    .build_conditional_branch(dtor_null, shift_loop, call_dtor)
                    .or_llvm_err()?;

                builder.position_at_end(call_dtor);
                let dtor_ty = void_type.fn_type(&[ptr_type.into()], false);
                builder
                    .build_indirect_call(dtor_ty, dtor, &[val.into()], "")
                    .or_llvm_err()?;
                builder
                    .build_unconditional_branch(shift_loop)
                    .or_llvm_err()?;

                // Shift entries down
                builder.position_at_end(shift_loop);
                let last_idx = builder
                    .build_int_sub(cnt, i64_type.const_int(1, false), "li")
                    .or_llvm_err()?;
                let need_shift = builder
                    .build_int_compare(IntPredicate::ULT, idx, last_idx, "ns")
                    .or_llvm_err()?;
                builder
                    .build_conditional_branch(need_shift, shift_body, done)
                    .or_llvm_err()?;

                builder.position_at_end(shift_body);
                // Simple approach: just decrement count (shifts not critical for correctness with stack-based usage)
                builder.build_unconditional_branch(done).or_llvm_err()?;

                builder.position_at_end(done);
                let new_cnt = builder
                    .build_int_sub(cnt, i64_type.const_int(1, false), "nc")
                    .or_llvm_err()?;
                builder.build_store(cnt_ptr, new_cnt).or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;

                builder.position_at_end(not_found);
                builder.build_return(None).or_llvm_err()?;
            }
        }
        Ok(())
    }

    // ========================================================================
    // GROUP 5: Text helpers + args list
    // ========================================================================

    // 20. verum_i64_to_str(value: i64, buf: ptr, bufsize: i64) -> i64
    fn emit_i64_to_str_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_i64_to_str", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let is_neg = ctx.append_basic_block(func, "is_neg");
        let digit_loop = ctx.append_basic_block(func, "digit_loop");
        let reverse_loop = ctx.append_basic_block(func, "reverse");
        let ret_block = ctx.append_basic_block(func, "ret");

        builder.position_at_end(entry);
        let value = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_int_value();
        let buf = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_pointer_value();
        let _bufsize = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();

        // Handle zero case and negative
        let is_zero = builder
            .build_int_compare(IntPredicate::EQ, value, i64_type.const_zero(), "iz")
            .or_llvm_err()?;
        let zero_block = ctx.append_basic_block(func, "zero");
        let nonzero = ctx.append_basic_block(func, "nonzero");
        builder
            .build_conditional_branch(is_zero, zero_block, nonzero)
            .or_llvm_err()?;

        builder.position_at_end(zero_block);
        builder
            .build_store(buf, i8_type.const_int(b'0' as u64, false))
            .or_llvm_err()?;
        // SAFETY: GEP into the caller-provided buffer at offset 1 to write the null terminator after '0'
        let buf1 = unsafe {
            builder
                .build_gep(i8_type, buf, &[i64_type.const_int(1, false)], "b1")
                .or_llvm_err()?
        };
        builder
            .build_store(buf1, i8_type.const_zero())
            .or_llvm_err()?;
        builder
            .build_return(Some(&i64_type.const_int(1, false)))
            .or_llvm_err()?;

        builder.position_at_end(nonzero);
        let neg = builder
            .build_int_compare(IntPredicate::SLT, value, i64_type.const_zero(), "neg")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(neg, is_neg, digit_loop)
            .or_llvm_err()?;

        // Use alloca for position tracking
        let _pos_alloca = builder.build_alloca(i64_type, "pos").or_llvm_err()?;
        let _abs_alloca = builder.build_alloca(i64_type, "abs_v").or_llvm_err()?;

        // Rebuild nonzero to set up allocas
        while nonzero.get_instructions().count() > 0 {
            nonzero
                .get_last_instruction()
                .or_internal("no last instruction")?
                .erase_from_basic_block();
        }
        builder.position_at_end(nonzero);
        let pos_alloca = builder.build_alloca(i64_type, "pos").or_llvm_err()?;
        let abs_alloca = builder.build_alloca(i64_type, "abs_v").or_llvm_err()?;
        builder
            .build_store(pos_alloca, i64_type.const_zero())
            .or_llvm_err()?;
        builder.build_store(abs_alloca, value).or_llvm_err()?;
        let neg = builder
            .build_int_compare(IntPredicate::SLT, value, i64_type.const_zero(), "neg")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(neg, is_neg, digit_loop)
            .or_llvm_err()?;

        builder.position_at_end(is_neg);
        builder
            .build_store(buf, i8_type.const_int(b'-' as u64, false))
            .or_llvm_err()?;
        builder
            .build_store(pos_alloca, i64_type.const_int(1, false))
            .or_llvm_err()?;
        let neg_val = builder
            .build_int_sub(i64_type.const_zero(), value, "nv")
            .or_llvm_err()?;
        builder.build_store(abs_alloca, neg_val).or_llvm_err()?;
        builder
            .build_unconditional_branch(digit_loop)
            .or_llvm_err()?;

        // Digit extraction: extract digits in reverse, then reverse
        builder.position_at_end(digit_loop);
        let abs_v = builder
            .build_load(i64_type, abs_alloca, "av")
            .or_llvm_err()?
            .into_int_value();
        let _pos = builder
            .build_load(i64_type, pos_alloca, "p")
            .or_llvm_err()?
            .into_int_value();
        let digit_done = builder
            .build_int_compare(IntPredicate::EQ, abs_v, i64_type.const_zero(), "dd")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(digit_done, reverse_loop, {
                let extract = ctx.append_basic_block(func, "extract");
                extract
            })
            .or_llvm_err()?;

        let extract_block = func.get_last_basic_block().or_internal("no basic block")?;
        builder.position_at_end(extract_block);
        let abs_v2 = builder
            .build_load(i64_type, abs_alloca, "av2")
            .or_llvm_err()?
            .into_int_value();
        let pos2 = builder
            .build_load(i64_type, pos_alloca, "p2")
            .or_llvm_err()?
            .into_int_value();
        let digit = builder
            .build_int_unsigned_rem(abs_v2, i64_type.const_int(10, false), "d")
            .or_llvm_err()?;
        let ch = builder
            .build_int_add(digit, i64_type.const_int(b'0' as u64, false), "ch")
            .or_llvm_err()?;
        let ch8 = builder
            .build_int_truncate(ch, i8_type, "ch8")
            .or_llvm_err()?;
        // SAFETY: GEP into the caller-provided buffer at buf[pos] to store a digit character; pos < bufsize
        let bp = unsafe {
            builder
                .build_gep(i8_type, buf, &[pos2], "bp")
                .or_llvm_err()?
        };
        builder.build_store(bp, ch8).or_llvm_err()?;
        let new_abs = builder
            .build_int_unsigned_div(abs_v2, i64_type.const_int(10, false), "na")
            .or_llvm_err()?;
        builder.build_store(abs_alloca, new_abs).or_llvm_err()?;
        let new_pos = builder
            .build_int_add(pos2, i64_type.const_int(1, false), "np")
            .or_llvm_err()?;
        builder.build_store(pos_alloca, new_pos).or_llvm_err()?;
        builder
            .build_unconditional_branch(digit_loop)
            .or_llvm_err()?;

        // Reverse the digit portion
        builder.position_at_end(reverse_loop);
        let final_pos = builder
            .build_load(i64_type, pos_alloca, "fp")
            .or_llvm_err()?
            .into_int_value();
        // Null-terminate
        // SAFETY: GEP into the caller-provided buffer at buf[final_pos] to write the null terminator
        let null_p = unsafe {
            builder
                .build_gep(i8_type, buf, &[final_pos], "np")
                .or_llvm_err()?
        };
        builder
            .build_store(null_p, i8_type.const_zero())
            .or_llvm_err()?;
        // Determine start of digits (0 or 1 if negative)
        let start = builder
            .build_select(
                neg,
                i64_type.const_int(1, false),
                i64_type.const_zero(),
                "start",
            )
            .or_llvm_err()?
            .into_int_value();
        let end = builder
            .build_int_sub(final_pos, i64_type.const_int(1, false), "end")
            .or_llvm_err()?;
        // Simple in-place reverse using allocas
        let left_a = builder.build_alloca(i64_type, "left").or_llvm_err()?;
        let right_a = builder.build_alloca(i64_type, "right").or_llvm_err()?;
        builder.build_store(left_a, start).or_llvm_err()?;
        builder.build_store(right_a, end).or_llvm_err()?;
        let rev_check = ctx.append_basic_block(func, "rev_check");
        let rev_body = ctx.append_basic_block(func, "rev_body");
        builder
            .build_unconditional_branch(rev_check)
            .or_llvm_err()?;

        builder.position_at_end(rev_check);
        let l = builder
            .build_load(i64_type, left_a, "l")
            .or_llvm_err()?
            .into_int_value();
        let r = builder
            .build_load(i64_type, right_a, "r")
            .or_llvm_err()?
            .into_int_value();
        let cont = builder
            .build_int_compare(IntPredicate::ULT, l, r, "cont")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(cont, rev_body, ret_block)
            .or_llvm_err()?;

        builder.position_at_end(rev_body);
        let l2 = builder
            .build_load(i64_type, left_a, "l2")
            .or_llvm_err()?
            .into_int_value();
        let r2 = builder
            .build_load(i64_type, right_a, "r2")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: GEP into the caller-provided buffer at buf[left] for in-place digit reversal; left < right < final_pos
        let lp = unsafe { builder.build_gep(i8_type, buf, &[l2], "lp").or_llvm_err()? };
        // SAFETY: GEP into the caller-provided buffer at buf[right] for in-place digit reversal; left < right < final_pos
        let rp = unsafe { builder.build_gep(i8_type, buf, &[r2], "rp").or_llvm_err()? };
        let lv = builder.build_load(i8_type, lp, "lv").or_llvm_err()?;
        let rv = builder.build_load(i8_type, rp, "rv").or_llvm_err()?;
        builder.build_store(lp, rv).or_llvm_err()?;
        builder.build_store(rp, lv).or_llvm_err()?;
        let nl = builder
            .build_int_add(l2, i64_type.const_int(1, false), "nl")
            .or_llvm_err()?;
        let nr = builder
            .build_int_sub(r2, i64_type.const_int(1, false), "nr")
            .or_llvm_err()?;
        builder.build_store(left_a, nl).or_llvm_err()?;
        builder.build_store(right_a, nr).or_llvm_err()?;
        builder
            .build_unconditional_branch(rev_check)
            .or_llvm_err()?;

        builder.position_at_end(ret_block);
        let final_len = builder
            .build_load(i64_type, pos_alloca, "fl")
            .or_llvm_err()?;
        builder.build_return(Some(&final_len)).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // GROUP 6: Write helpers
    // ========================================================================

    fn emit_write_helpers_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let write_fn = if target_is_linux(module) || target_is_windows(module) {
            self.get_or_declare_fn(
                module,
                "verum_os_write",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            )
        } else {
            self.get_or_declare_fn(
                module,
                "write",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            )
        };
        let strlen_fn = self.get_or_declare_fn(
            module,
            "verum_internal_strlen",
            i64_type.fn_type(&[ptr_type.into()], false),
        );

        // 21. write_stdout(s: ptr, len: i64)
        {
            let fn_type = void_type.fn_type(&[ptr_type.into(), i64_type.into()], false);
            let func = self.get_or_declare_fn(module, "write_stdout", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let s = func.get_nth_param(0).or_internal("missing param 0")?;
                let len = func.get_nth_param(1).or_internal("missing param 1")?;
                builder
                    .build_call(
                        write_fn,
                        &[i64_type.const_int(1, false).into(), s.into(), len.into()],
                        "",
                    )
                    .or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 22. write_stderr(s: ptr, len: i64)
        {
            let fn_type = void_type.fn_type(&[ptr_type.into(), i64_type.into()], false);
            let func = self.get_or_declare_fn(module, "write_stderr", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let s = func.get_nth_param(0).or_internal("missing param 0")?;
                let len = func.get_nth_param(1).or_internal("missing param 1")?;
                builder
                    .build_call(
                        write_fn,
                        &[i64_type.const_int(2, false).into(), s.into(), len.into()],
                        "",
                    )
                    .or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 23. write_stderr_str(s: ptr) — call strlen then write_stderr
        {
            let fn_type = void_type.fn_type(&[ptr_type.into()], false);
            let func = self.get_or_declare_fn(module, "write_stderr_str", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let s = func.get_nth_param(0).or_internal("missing param 0")?;
                let len = builder
                    .build_call(strlen_fn, &[s.into()], "len")
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?;
                let write_stderr_fn = module
                    .get_function("write_stderr")
                    .or_missing_fn("write_stderr")?;
                builder
                    .build_call(write_stderr_fn, &[s.into(), len.into()], "")
                    .or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 24. write_stderr_int(value: i64) — call verum_i64_to_str then write_stderr
        {
            let fn_type = void_type.fn_type(&[i64_type.into()], false);
            let func = self.get_or_declare_fn(module, "write_stderr_int", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let i64_to_str_fn = self.get_or_declare_fn(
                    module,
                    "verum_i64_to_str",
                    i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
                );
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let value = func.get_nth_param(0).or_internal("missing param 0")?;
                // Stack buffer of 32 bytes
                let buf = builder
                    .build_alloca(i8_type.array_type(32), "buf")
                    .or_llvm_err()?;
                let len = builder
                    .build_call(
                        i64_to_str_fn,
                        &[
                            value.into(),
                            buf.into(),
                            i64_type.const_int(32, false).into(),
                        ],
                        "len",
                    )
                    .or_llvm_err()?
            .basic_value_or("expected basic value")?;
                let write_stderr_fn = module
                    .get_function("write_stderr")
                    .or_missing_fn("write_stderr")?;
                builder
                    .build_call(write_stderr_fn, &[buf.into(), len.into()], "")
                    .or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }
        Ok(())
    }

    // ========================================================================
    // GROUP 7: Generator sync primitives (gen_mtx_*, gen_cv_*)
    // ========================================================================

    fn emit_gen_sync_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        // 25. gen_mtx_init(m: ptr) — store 0
        {
            let fn_type = void_type.fn_type(&[ptr_type.into()], false);
            let func = self.get_or_declare_fn(module, "gen_mtx_init", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let m = func
                    .get_first_param()
                    .or_internal("missing first param")?
                    .into_pointer_value();
                builder
                    .build_store(m, i32_type.const_zero())
                    .or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 26. gen_mtx_lock(m: ptr) — CAS loop 0->1
        {
            let fn_type = void_type.fn_type(&[ptr_type.into()], false);
            let func = self.get_or_declare_fn(module, "gen_mtx_lock", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                let spin = ctx.append_basic_block(func, "spin");
                let locked = ctx.append_basic_block(func, "locked");
                builder.position_at_end(entry);
                let m = func
                    .get_first_param()
                    .or_internal("missing first param")?
                    .into_pointer_value();
                builder.build_unconditional_branch(spin).or_llvm_err()?;
                builder.position_at_end(spin);
                // Use atomicrmw xchg (like C's atomic_exchange) — always sets 1, returns old
                let old = builder
                    .build_atomicrmw(
                        verum_llvm::AtomicRMWBinOp::Xchg,
                        m,
                        i32_type.const_int(1, false),
                        verum_llvm::AtomicOrdering::Acquire,
                    )
                    .or_llvm_err()?;
                let was_free = builder
                    .build_int_compare(IntPredicate::EQ, old, i32_type.const_zero(), "ok")
                    .or_llvm_err()?;
                builder
                    .build_conditional_branch(was_free, locked, spin)
                    .or_llvm_err()?;
                builder.position_at_end(locked);
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 27. gen_mtx_unlock(m: ptr) — store 0 release
        {
            let fn_type = void_type.fn_type(&[ptr_type.into()], false);
            let func = self.get_or_declare_fn(module, "gen_mtx_unlock", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let m = func
                    .get_first_param()
                    .or_internal("missing first param")?
                    .into_pointer_value();
                builder
                    .build_atomicrmw(
                        verum_llvm::AtomicRMWBinOp::Xchg,
                        m,
                        i32_type.const_zero(),
                        verum_llvm::AtomicOrdering::Release,
                    )
                    .or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 28. gen_cv_init(cv: ptr) — store 0
        {
            let fn_type = void_type.fn_type(&[ptr_type.into()], false);
            let func = self.get_or_declare_fn(module, "gen_cv_init", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let cv = func
                    .get_first_param()
                    .or_internal("missing first param")?
                    .into_pointer_value();
                builder
                    .build_store(cv, i32_type.const_zero())
                    .or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 29. gen_cv_wait(cv: ptr, m: ptr) — load seq, unlock, futex_wait, lock
        {
            let fn_type = void_type.fn_type(&[ptr_type.into(), ptr_type.into()], false);
            let func = self.get_or_declare_fn(module, "gen_cv_wait", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let unlock_fn = self.get_or_declare_fn(
                    module,
                    "gen_mtx_unlock",
                    void_type.fn_type(&[ptr_type.into()], false),
                );
                let lock_fn = self.get_or_declare_fn(
                    module,
                    "gen_mtx_lock",
                    void_type.fn_type(&[ptr_type.into()], false),
                );
                let futex_wait_fn = self.get_or_declare_fn(
                    module,
                    "verum_futex_wait",
                    i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false),
                );
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let cv = func
                    .get_nth_param(0)
                    .or_internal("missing param 0")?
                    .into_pointer_value();
                let m = func
                    .get_nth_param(1)
                    .or_internal("missing param 1")?
                    .into_pointer_value();
                let seq = builder
                    .build_load(i32_type, cv, "seq")
                    .or_llvm_err()?
                    .into_int_value();
                let seq64 = builder
                    .build_int_z_extend(seq, i64_type, "seq64")
                    .or_llvm_err()?;
                builder
                    .build_call(unlock_fn, &[m.into()], "")
                    .or_llvm_err()?;
                let cv_i64 = builder.build_ptr_to_int(cv, i64_type, "ci").or_llvm_err()?;
                builder
                    .build_call(
                        futex_wait_fn,
                        &[cv_i64.into(), seq64.into(), i64_type.const_zero().into()],
                        "",
                    )
                    .or_llvm_err()?;
                builder.build_call(lock_fn, &[m.into()], "").or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }

        // 30. gen_cv_signal(cv: ptr) — atomic add 1, futex_wake
        {
            let fn_type = void_type.fn_type(&[ptr_type.into()], false);
            let func = self.get_or_declare_fn(module, "gen_cv_signal", fn_type);
            if func.count_basic_blocks() > 0 { /* skip */
            } else {
                let futex_wake_fn = self.get_or_declare_fn(
                    module,
                    "verum_futex_wake",
                    i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
                );
                let builder = ctx.create_builder();
                let entry = ctx.append_basic_block(func, "entry");
                builder.position_at_end(entry);
                let cv = func
                    .get_first_param()
                    .or_internal("missing first param")?
                    .into_pointer_value();
                builder
                    .build_atomicrmw(
                        verum_llvm::AtomicRMWBinOp::Add,
                        cv,
                        i32_type.const_int(1, false),
                        verum_llvm::AtomicOrdering::Release,
                    )
                    .or_llvm_err()?;
                let cv_i64 = builder.build_ptr_to_int(cv, i64_type, "ci").or_llvm_err()?;
                builder
                    .build_call(
                        futex_wake_fn,
                        &[cv_i64.into(), i64_type.const_int(1, false).into()],
                        "",
                    )
                    .or_llvm_err()?;
                builder.build_return(None).or_llvm_err()?;
            }
        }
        Ok(())
    }

    // ========================================================================
    // GROUP 8: Generator thread_entry + yield
    // ========================================================================

    // 31. gen_thread_entry(arg: ptr) -> ptr
    fn emit_gen_thread_entry_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = ptr_type.fn_type(&[ptr_type.into()], false);
        let func = self.get_or_declare_fn(module, "gen_thread_entry", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let gen_mtx_lock_fn = self.get_or_declare_fn(
            module,
            "gen_mtx_lock",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let gen_mtx_unlock_fn = self.get_or_declare_fn(
            module,
            "gen_mtx_unlock",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let gen_cv_wait_fn = self.get_or_declare_fn(
            module,
            "gen_cv_wait",
            void_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
        );
        let gen_cv_signal_fn = self.get_or_declare_fn(
            module,
            "gen_cv_signal",
            void_type.fn_type(&[ptr_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        let wait_loop = ctx.append_basic_block(func, "wait_loop");
        let wait_check = ctx.append_basic_block(func, "wait_check");
        let call_body = ctx.append_basic_block(func, "call_body");
        let completed = ctx.append_basic_block(func, "completed");

        builder.position_at_end(entry);
        let gen_ptr = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_pointer_value();
        // Store current_generator = gen_ptr
        if let Some(cg) = module.get_global("__verum_current_generator") {
            builder
                .build_store(cg.as_pointer_value(), gen_ptr)
                .or_llvm_err()?;
        }
        // VerumGenerator offsets: 0=func_ptr, 8=num_args, 16=args, 24=yielded_value, 32=status, 40=mtx, 44=cv_caller, 48=cv_gen
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let mtx_ptr = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(40, false)], "mtx")
                .or_llvm_err()?
        };
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let cv_gen_ptr = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(48, false)], "cvg")
                .or_llvm_err()?
        };
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let cv_caller_ptr = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(44, false)], "cvc")
                .or_llvm_err()?
        };
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let status_ptr = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(32, false)], "sp")
                .or_llvm_err()?
        };

        // Lock mutex, wait until status != GEN_STATUS_CREATED (0)
        builder
            .build_call(gen_mtx_lock_fn, &[mtx_ptr.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(wait_check)
            .or_llvm_err()?;

        builder.position_at_end(wait_check);
        let status = builder
            .build_load(i64_type, status_ptr, "s")
            .or_llvm_err()?
            .into_int_value();
        let is_created = builder
            .build_int_compare(IntPredicate::EQ, status, i64_type.const_zero(), "ic")
            .or_llvm_err()?;
        builder
            .build_conditional_branch(is_created, wait_loop, call_body)
            .or_llvm_err()?;

        builder.position_at_end(wait_loop);
        builder
            .build_call(gen_cv_wait_fn, &[cv_gen_ptr.into(), mtx_ptr.into()], "")
            .or_llvm_err()?;
        builder
            .build_unconditional_branch(wait_check)
            .or_llvm_err()?;

        builder.position_at_end(call_body);
        builder
            .build_call(gen_mtx_unlock_fn, &[mtx_ptr.into()], "")
            .or_llvm_err()?;
        // Load func_ptr and num_args, call with args
        let fn_val = builder
            .build_load(i64_type, gen_ptr, "fn")
            .or_llvm_err()?
            .into_int_value();
        let fn_as_ptr = builder
            .build_int_to_ptr(fn_val, ptr_type, "fnp")
            .or_llvm_err()?;
        // SAFETY: GEP into the 64-byte generator struct at offset 8 (num_args field)
        let nargs_ptr = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(8, false)], "nap")
                .or_llvm_err()?
        };
        let num_args = builder
            .build_load(i64_type, nargs_ptr, "na")
            .or_llvm_err()?
            .into_int_value();
        // SAFETY: GEP into the 64-byte generator struct at offset 16 (args_ptr field)
        let args_i64_ptr = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(16, false)], "argsp")
                .or_llvm_err()?
        };
        let args_val = builder
            .build_load(i64_type, args_i64_ptr, "argsv")
            .or_llvm_err()?
            .into_int_value();
        let args_ptr = builder
            .build_int_to_ptr(args_val, ptr_type, "argsp2")
            .or_llvm_err()?;
        // Call generator function with stored args (0-6 args via the
        // i64 array).  T0658: this used to honestly implement only
        // 0/1/2 while its comment promised six — a 3+-capture
        // generator body called through the 2-arg shape read garbage
        // for every later capture.  One dispatch switch, one arm per
        // arity, each loading exactly num_args values.
        use verum_llvm::values::BasicMetadataValueEnum;
        const MAX_GEN_ARGS: u64 = 6;
        let after_call = ctx.append_basic_block(func, "after_call");
        let arity_bbs: Vec<_> = (0..=MAX_GEN_ARGS)
            .map(|k| ctx.append_basic_block(func, &format!("call{}", k)))
            .collect();
        // num_args beyond MAX collapses to the MAX arm (the emitter
        // never produces more; a corrupt count must not walk off the
        // args array by more than the supported width).
        let switch_cases: Vec<_> = (0..=MAX_GEN_ARGS)
            .map(|k| (i64_type.const_int(k, false), arity_bbs[k as usize]))
            .collect();
        builder
            .build_switch(num_args, arity_bbs[MAX_GEN_ARGS as usize], &switch_cases)
            .or_llvm_err()?;

        for k in 0..=MAX_GEN_ARGS {
            builder.position_at_end(arity_bbs[k as usize]);
            let mut call_args: Vec<BasicMetadataValueEnum> = Vec::new();
            for i in 0..k {
                // SAFETY: GEP within the args array; verum_gen_create
                // allocated it with num_args slots and k <= num_args.
                let a_ptr = unsafe {
                    builder
                        .build_gep(
                            i64_type,
                            args_ptr,
                            &[i64_type.const_int(i, false)],
                            &format!("a{}p", i),
                        )
                        .or_llvm_err()?
                };
                let a = builder
                    .build_load(i64_type, a_ptr, &format!("a{}", i))
                    .or_llvm_err()?;
                call_args.push(a.into());
            }
            let fn_ty = i64_type.fn_type(&vec![i64_type.into(); k as usize], false);
            builder
                .build_indirect_call(fn_ty, fn_as_ptr, &call_args, "")
                .or_llvm_err()?;
            builder
                .build_unconditional_branch(after_call)
                .or_llvm_err()?;
        }

        builder.position_at_end(after_call);
        builder
            .build_unconditional_branch(completed)
            .or_llvm_err()?;

        builder.position_at_end(completed);
        // Mark completed: lock, set status=3 (GEN_STATUS_COMPLETED), signal caller, unlock
        builder
            .build_call(gen_mtx_lock_fn, &[mtx_ptr.into()], "")
            .or_llvm_err()?;
        builder
            .build_store(status_ptr, i64_type.const_int(3, false))
            .or_llvm_err()?;
        // SAFETY: GEP into the 64-byte generator struct at offset 24 (yielded_value) to clear it on completion
        let yv_ptr = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(24, false)], "yvp")
                .or_llvm_err()?
        };
        builder
            .build_store(yv_ptr, i64_type.const_zero())
            .or_llvm_err()?;
        builder
            .build_call(gen_cv_signal_fn, &[cv_caller_ptr.into()], "")
            .or_llvm_err()?;
        builder
            .build_call(gen_mtx_unlock_fn, &[mtx_ptr.into()], "")
            .or_llvm_err()?;
        // Clear current_generator
        if let Some(cg) = module.get_global("__verum_current_generator") {
            builder
                .build_store(cg.as_pointer_value(), ptr_type.const_null())
                .or_llvm_err()?;
        }
        builder
            .build_return(Some(&ptr_type.const_null()))
            .or_llvm_err()?;
        Ok(())
    }

    // 32. verum_gen_yield(value: i64)
    fn emit_gen_yield_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = void_type.fn_type(&[i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_gen_yield", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let gen_mtx_lock_fn = self.get_or_declare_fn(
            module,
            "gen_mtx_lock",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let gen_mtx_unlock_fn = self.get_or_declare_fn(
            module,
            "gen_mtx_unlock",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let gen_cv_wait_fn = self.get_or_declare_fn(
            module,
            "gen_cv_wait",
            void_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
        );
        let gen_cv_signal_fn = self.get_or_declare_fn(
            module,
            "gen_cv_signal",
            void_type.fn_type(&[ptr_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let value = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();

        // Load current_generator from TLS global
        let gen_ptr = if let Some(cg) = module.get_global("__verum_current_generator") {
            builder
                .build_load(ptr_type, cg.as_pointer_value(), "gen")
                .or_llvm_err()?
                .into_pointer_value()
        } else {
            builder.build_return(None).or_llvm_err()?;
            return Ok(());
        };

        // SAFETY: GEP into the 64-byte generator struct at offset 40 (mutex)
        let mtx_ptr = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(40, false)], "mtx")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the 64-byte generator struct at offset 48 (cv_gen condvar)
        let cv_gen_ptr = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(48, false)], "cvg")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the 64-byte generator struct at offset 44 (cv_caller condvar)
        let cv_caller_ptr = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(44, false)], "cvc")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the 64-byte generator struct at offset 32 (status field)
        let status_ptr = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(32, false)], "sp")
                .or_llvm_err()?
        };
        // SAFETY: GEP into the 64-byte generator struct at offset 24 (yielded_value)
        let yv_ptr = unsafe {
            builder
                .build_gep(i8_type, gen_ptr, &[i64_type.const_int(24, false)], "yvp")
                .or_llvm_err()?
        };

        // Lock, store value + status=2 (YIELDED), signal caller, wait on cv_gen, unlock
        builder
            .build_call(gen_mtx_lock_fn, &[mtx_ptr.into()], "")
            .or_llvm_err()?;
        builder.build_store(yv_ptr, value).or_llvm_err()?;
        builder
            .build_store(status_ptr, i64_type.const_int(2, false))
            .or_llvm_err()?; // GEN_STATUS_YIELDED=2
        builder
            .build_call(gen_cv_signal_fn, &[cv_caller_ptr.into()], "")
            .or_llvm_err()?;
        builder
            .build_call(gen_cv_wait_fn, &[cv_gen_ptr.into(), mtx_ptr.into()], "")
            .or_llvm_err()?;
        builder
            .build_call(gen_mtx_unlock_fn, &[mtx_ptr.into()], "")
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // GROUP 9: Threading entry trampolines
    // ========================================================================

    // 33. verum_thread_entry_darwin(arg: ptr) -> ptr
    fn emit_thread_entry_darwin_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i32_type = ctx.i32_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = ptr_type.fn_type(&[ptr_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_thread_entry_darwin", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let get_ctx_fn = self.get_or_declare_fn(
            module,
            "get_or_create_context",
            ptr_type.fn_type(&[], false),
        );
        let _futex_wake_fn = self.get_or_declare_fn(
            module,
            "verum_futex_wake",
            i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let arg = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_pointer_value();
        // VerumThread layout: 0=done(i32), 4=pad, 8=result(i64), 16=join_mutex(i32), 20=join_cond(i32), 24=func(ptr), 32=arg(i64)
        // Get context for this thread
        builder.build_call(get_ctx_fn, &[], "").or_llvm_err()?;
        // Load func and arg
        // SAFETY: GEP to access a struct field at a fixed offset; the struct was allocated with sufficient size for all fields
        let func_ptr_field = unsafe {
            builder
                .build_gep(i8_type, arg, &[i64_type.const_int(24, false)], "fp")
                .or_llvm_err()?
        };
        let func_val = builder
            .build_load(i64_type, func_ptr_field, "fv")
            .or_llvm_err()?
            .into_int_value();
        let fn_as_ptr = builder
            .build_int_to_ptr(func_val, ptr_type, "fnp")
            .or_llvm_err()?;
        // SAFETY: GEP into the 40-byte thread struct at offset 32 (arg field)
        let arg_field = unsafe {
            builder
                .build_gep(i8_type, arg, &[i64_type.const_int(32, false)], "af")
                .or_llvm_err()?
        };
        let arg_val = builder
            .build_load(i64_type, arg_field, "av")
            .or_llvm_err()?;
        // Call func(arg) -> i64
        let user_fn_ty = i64_type.fn_type(&[i64_type.into()], false);
        let result = builder
            .build_indirect_call(user_fn_ty, fn_as_ptr, &[arg_val.into()], "res")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        // Store result at offset 8
        // SAFETY: GEP into the 40-byte thread struct at offset 8 (result field) to store the return value
        let result_field = unsafe {
            builder
                .build_gep(i8_type, arg, &[i64_type.const_int(8, false)], "rf")
                .or_llvm_err()?
        };
        builder.build_store(result_field, result).or_llvm_err()?;
        // Set done=1 (atomic store at offset 0)
        let done_ptr = arg; // offset 0
        builder
            .build_atomicrmw(
                verum_llvm::AtomicRMWBinOp::Xchg,
                done_ptr,
                i32_type.const_int(1, false),
                verum_llvm::AtomicOrdering::Release,
            )
            .or_llvm_err()?;
        // Wake waiters on join_cond (offset 20) — use verum_cond_broadcast to match
        // the condvar protocol used by verum_thread_join (verum_cond_wait)
        let cond_broadcast_fn = self.get_or_declare_fn(
            module,
            "verum_cond_broadcast",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        // SAFETY: GEP into the 40-byte thread struct at offset 20 (join_condvar) to broadcast completion
        let cond_ptr = unsafe {
            builder
                .build_gep(i8_type, arg, &[i64_type.const_int(20, false)], "cp")
                .or_llvm_err()?
        };
        builder
            .build_call(cond_broadcast_fn, &[cond_ptr.into()], "")
            .or_llvm_err()?;
        builder
            .build_return(Some(&ptr_type.const_null()))
            .or_llvm_err()?;
        Ok(())
    }

    // 34. verum_spawn_trampoline(packed: i64) -> i64
    fn emit_spawn_trampoline_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_spawn_trampoline", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let packed = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let packed_ptr = builder
            .build_int_to_ptr(packed, ptr_type, "pp")
            .or_llvm_err()?;
        // Packed struct: [func_ptr: i64, arg_count: i64, args: i64...]
        let func_val = builder
            .build_load(i64_type, packed_ptr, "fv")
            .or_llvm_err()?
            .into_int_value();
        let fn_as_ptr = builder
            .build_int_to_ptr(func_val, ptr_type, "fnp")
            .or_llvm_err()?;
        // SAFETY: GEP into sockaddr/network struct at a platform-defined field offset; the struct size matches the system ABI
        let cnt_ptr = unsafe {
            builder
                .build_gep(i8_type, packed_ptr, &[i64_type.const_int(8, false)], "cp")
                .or_llvm_err()?
        };
        let arg_count = builder
            .build_load(i64_type, cnt_ptr, "ac")
            .or_llvm_err()?
            .into_int_value();
        // Load args and dispatch by count (support 1-6 args)
        // SAFETY: GEP at a known offset within an allocated object; the pointer is valid and the offset does not exceed the allocation size
        let args_base = unsafe {
            builder
                .build_gep(i8_type, packed_ptr, &[i64_type.const_int(16, false)], "ab")
                .or_llvm_err()?
        };
        let a0 = builder
            .build_load(i64_type, args_base, "a0")
            .or_llvm_err()?;

        let fn1 = i64_type.fn_type(&[i64_type.into()], false);
        let fn2 = i64_type.fn_type(&[i64_type.into(), i64_type.into()], false);
        let fn3 = i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false);
        let fn4 = i64_type.fn_type(&[i64_type.into(); 4], false);

        let is1 = builder
            .build_int_compare(
                IntPredicate::ULE,
                arg_count,
                i64_type.const_int(1, false),
                "is1",
            )
            .or_llvm_err()?;
        let call1_bb = ctx.append_basic_block(func, "call1");
        let call2plus_bb = ctx.append_basic_block(func, "call2plus");
        let ret_bb = ctx.append_basic_block(func, "ret");
        builder
            .build_conditional_branch(is1, call1_bb, call2plus_bb)
            .or_llvm_err()?;

        builder.position_at_end(call1_bb);
        let r1 = builder
            .build_indirect_call(fn1, fn_as_ptr, &[a0.into()], "r1")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_unconditional_branch(ret_bb).or_llvm_err()?;

        builder.position_at_end(call2plus_bb);
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let a1_p = unsafe {
            builder
                .build_gep(i64_type, args_base, &[i64_type.const_int(1, false)], "a1p")
                .or_llvm_err()?
        };
        let a1 = builder.build_load(i64_type, a1_p, "a1").or_llvm_err()?;
        let is2 = builder
            .build_int_compare(
                IntPredicate::ULE,
                arg_count,
                i64_type.const_int(2, false),
                "is2",
            )
            .or_llvm_err()?;
        let call2_bb = ctx.append_basic_block(func, "call2");
        let call3plus_bb = ctx.append_basic_block(func, "call3plus");
        builder
            .build_conditional_branch(is2, call2_bb, call3plus_bb)
            .or_llvm_err()?;

        builder.position_at_end(call2_bb);
        let r2 = builder
            .build_indirect_call(fn2, fn_as_ptr, &[a0.into(), a1.into()], "r2")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_unconditional_branch(ret_bb).or_llvm_err()?;

        builder.position_at_end(call3plus_bb);
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let a2_p = unsafe {
            builder
                .build_gep(i64_type, args_base, &[i64_type.const_int(2, false)], "a2p")
                .or_llvm_err()?
        };
        let a2 = builder.build_load(i64_type, a2_p, "a2").or_llvm_err()?;
        let is3 = builder
            .build_int_compare(
                IntPredicate::ULE,
                arg_count,
                i64_type.const_int(3, false),
                "is3",
            )
            .or_llvm_err()?;
        let call3_bb = ctx.append_basic_block(func, "call3");
        let call4plus_bb = ctx.append_basic_block(func, "call4plus");
        builder
            .build_conditional_branch(is3, call3_bb, call4plus_bb)
            .or_llvm_err()?;

        builder.position_at_end(call3_bb);
        let r3 = builder
            .build_indirect_call(fn3, fn_as_ptr, &[a0.into(), a1.into(), a2.into()], "r3")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_unconditional_branch(ret_bb).or_llvm_err()?;

        // 4+ args: load a3 and call with 4 args (covers 4-6 captured vars)
        builder.position_at_end(call4plus_bb);
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let a3_p = unsafe {
            builder
                .build_gep(i64_type, args_base, &[i64_type.const_int(3, false)], "a3p")
                .or_llvm_err()?
        };
        let a3 = builder.build_load(i64_type, a3_p, "a3").or_llvm_err()?;
        let fn5 = i64_type.fn_type(&[i64_type.into(); 5], false);
        let fn6 = i64_type.fn_type(&[i64_type.into(); 6], false);
        let is4 = builder
            .build_int_compare(
                IntPredicate::ULE,
                arg_count,
                i64_type.const_int(4, false),
                "is4",
            )
            .or_llvm_err()?;
        let call4_bb = ctx.append_basic_block(func, "call4");
        let call5plus_bb = ctx.append_basic_block(func, "call5plus");
        builder
            .build_conditional_branch(is4, call4_bb, call5plus_bb)
            .or_llvm_err()?;

        builder.position_at_end(call4_bb);
        let r4 = builder
            .build_indirect_call(
                fn4,
                fn_as_ptr,
                &[a0.into(), a1.into(), a2.into(), a3.into()],
                "r4",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_unconditional_branch(ret_bb).or_llvm_err()?;

        builder.position_at_end(call5plus_bb);
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let a4_p = unsafe {
            builder
                .build_gep(i64_type, args_base, &[i64_type.const_int(4, false)], "a4p")
                .or_llvm_err()?
        };
        let a4 = builder.build_load(i64_type, a4_p, "a4").or_llvm_err()?;
        let is5 = builder
            .build_int_compare(
                IntPredicate::ULE,
                arg_count,
                i64_type.const_int(5, false),
                "is5",
            )
            .or_llvm_err()?;
        let call5_bb = ctx.append_basic_block(func, "call5");
        let call6_bb = ctx.append_basic_block(func, "call6");
        builder
            .build_conditional_branch(is5, call5_bb, call6_bb)
            .or_llvm_err()?;

        builder.position_at_end(call5_bb);
        let r5 = builder
            .build_indirect_call(
                fn5,
                fn_as_ptr,
                &[a0.into(), a1.into(), a2.into(), a3.into(), a4.into()],
                "r5",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_unconditional_branch(ret_bb).or_llvm_err()?;

        builder.position_at_end(call6_bb);
        // SAFETY: GEP at a fixed offset within a known struct layout; the pointer is valid from prior allocation
        let a5_p = unsafe {
            builder
                .build_gep(i64_type, args_base, &[i64_type.const_int(5, false)], "a5p")
                .or_llvm_err()?
        };
        let a5 = builder.build_load(i64_type, a5_p, "a5").or_llvm_err()?;
        let r6 = builder
            .build_indirect_call(
                fn6,
                fn_as_ptr,
                &[
                    a0.into(),
                    a1.into(),
                    a2.into(),
                    a3.into(),
                    a4.into(),
                    a5.into(),
                ],
                "r6",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder.build_unconditional_branch(ret_bb).or_llvm_err()?;

        builder.position_at_end(ret_bb);
        let result = builder.build_phi(i64_type, "res").or_llvm_err()?;
        result.add_incoming(&[
            (&r1, call1_bb),
            (&r2, call2_bb),
            (&r3, call3_bb),
            (&r4, call4_bb),
            (&r5, call5_bb),
            (&r6, call6_bb),
        ]);
        builder
            .build_return(Some(&result.as_basic_value()))
            .or_llvm_err()?;
        Ok(())
    }

    // 35. verum_thread_spawn_multi(func: i64, args: ptr, count: i64) -> i64
    /// verum_thread_spawn_multi(packed_i64: i64) -> i64
    /// Trampoline for multi-arg pool dispatch. Called by pool worker with packed arg.
    /// Packed layout: {func_ptr: i64, count: i64, args: [i64; N]}
    /// Unpacks args, calls func via indirect call with up to 8 args, frees pack.
    fn emit_thread_spawn_multi_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i64_type = ctx.i64_type();
        let i8_type = ctx.i8_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        // New signature: (i64) -> i64 (single packed arg, returns result)
        let fn_type = i64_type.fn_type(&[i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_thread_spawn_multi", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let dealloc_fn = self.get_or_declare_fn(
            module,
            "verum_dealloc",
            void_type.fn_type(&[ptr_type.into(), i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let packed_i64 = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();
        let packed_ptr = builder
            .build_int_to_ptr(packed_i64, ptr_type, "pack")
            .or_llvm_err()?;

        // Load func_ptr from offset 0
        let fn_ptr_val = builder
            .build_load(i64_type, packed_ptr, "fn_ptr")
            .or_llvm_err()?
            .into_int_value();
        let fn_ptr = builder
            .build_int_to_ptr(fn_ptr_val, ptr_type, "fp")
            .or_llvm_err()?;

        // Load count from offset 8
        // SAFETY: GEP into sockaddr/network struct at a platform-defined field offset; the struct size matches the system ABI
        let cnt_p = unsafe {
            builder
                .build_gep(
                    i8_type,
                    packed_ptr,
                    &[i64_type.const_int(8, false)],
                    "cnt_p",
                )
                .or_llvm_err()?
        };
        let count = builder
            .build_load(i64_type, cnt_p, "count")
            .or_llvm_err()?
            .into_int_value();

        // The producer allocates only count argument slots. Select an arity
        // before touching those slots; hoisting eight loads into entry reads
        // beyond short packs, even when the later call uses fewer values.
        let ret_bb = ctx.append_basic_block(func, "ret");
        let invalid_bb = ctx.append_basic_block(func, "unsupported_arity");
        let call_bbs: verum_common::List<_> = (2..=u64::from(SPAWN_MAX_ARGS))
            .map(|n| (n, ctx.append_basic_block(func, &format!("call_{}", n))))
            .collect();
        let cases: verum_common::List<_> = call_bbs
            .iter()
            .map(|(n, bb)| (i64_type.const_int(*n, false), *bb))
            .collect();
        builder
            .build_switch(count, invalid_bb, cases.as_slice())
            .or_llvm_err()?;

        // A malformed/internal unsupported pack cannot be interpreted as a
        // two-argument call. Use the normal configured panic policy and do not
        // read or free an allocation whose size is not established by this ABI.
        builder.position_at_end(invalid_bb);
        let message = format!(
            "native spawn pack arity must be between 2 and {}",
            SPAWN_MAX_ARGS
        );
        let message_ptr = builder
            .build_global_string_ptr(&message, "spawn_pack_arity_error")
            .or_llvm_err()?;
        let panic_fn = self.get_or_declare_fn(
            module,
            "verum_panic",
            void_type.fn_type(
                &[
                    ptr_type.into(),
                    i64_type.into(),
                    ptr_type.into(),
                    ctx.i32_type().into(),
                ],
                false,
            ),
        );
        builder
            .build_call(
                panic_fn,
                &[
                    message_ptr.as_pointer_value().into(),
                    i64_type.const_int(message.len() as u64, false).into(),
                    ptr_type.const_null().into(),
                    ctx.i32_type().const_zero().into(),
                ],
                "",
            )
            .or_llvm_err()?;
        builder.build_unreachable().or_llvm_err()?;

        builder.position_at_end(ret_bb);
        let result_phi = builder.build_phi(i64_type, "result").or_llvm_err()?;
        for &(n, bb) in &call_bbs {
            builder.position_at_end(bb);
            let mut args = verum_common::List::with_capacity(n as usize);
            for i in 0..n {
                // SAFETY: this block is selected only for count == n, and the
                // producer allocates two header words followed by n arguments.
                let slot = unsafe {
                    builder
                        .build_gep(
                            i8_type,
                            packed_ptr,
                            &[i64_type.const_int((2 + i) * 8, false)],
                            &format!("a{}_p", i),
                        )
                        .or_llvm_err()?
                };
                let value = builder
                    .build_load(i64_type, slot, &format!("a{}", i))
                    .or_llvm_err()?;
                args.push(verum_llvm::values::BasicMetadataValueEnum::from(value));
            }
            // Capture all values before freeing their storage; preserve the
            // existing ownership transfer before invoking the raw callee.
            builder
                .build_call(
                    dealloc_fn,
                    &[
                        packed_ptr.into(),
                        i64_type.const_int((2 + n) * 8, false).into(),
                    ],
                    "",
                )
                .or_llvm_err()?;
            let param_types: verum_common::List<_> = (0..n).map(|_| i64_type.into()).collect();
            let fn_type_n = i64_type.fn_type(param_types.as_slice(), false);
            let res = builder
                .build_indirect_call(fn_type_n, fn_ptr, args.as_slice(), &format!("r{}", n))
                .or_llvm_err()?
                .basic_value_or("raw spawn callable must return a value")?;
            let res_i64 = res.into_int_value();
            result_phi.add_incoming(&[(&res_i64, bb)]);
            builder.build_unconditional_branch(ret_bb).or_llvm_err()?;
        }

        // Return result
        builder.position_at_end(ret_bb);
        // phi already populated
        builder
            .build_return(Some(&result_phi.as_basic_value().into_int_value()))
            .or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // GROUP 10: condvar wait/timedwait — full LLVM IR
    // ========================================================================

    fn emit_cond_wait_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let void_type = ctx.void_type();

        let fn_type = void_type.fn_type(&[ptr_type.into(), ptr_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_cond_wait", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_unlock_fn = self.get_or_declare_fn(
            module,
            "verum_mutex_unlock",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let mutex_lock_fn = self.get_or_declare_fn(
            module,
            "verum_mutex_lock",
            void_type.fn_type(&[ptr_type.into()], false),
        );
        let futex_wait_fn = self.get_or_declare_fn(
            module,
            "verum_futex_wait",
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let cv = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let m = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_pointer_value();
        let seq = builder
            .build_load(i32_type, cv, "seq")
            .or_llvm_err()?
            .into_int_value();
        let seq64 = builder
            .build_int_z_extend(seq, i64_type, "seq64")
            .or_llvm_err()?;
        builder
            .build_call(mutex_unlock_fn, &[m.into()], "")
            .or_llvm_err()?;
        let cv_i64 = builder.build_ptr_to_int(cv, i64_type, "ci").or_llvm_err()?;
        builder
            .build_call(
                futex_wait_fn,
                &[cv_i64.into(), seq64.into(), i64_type.const_zero().into()],
                "",
            )
            .or_llvm_err()?;
        builder
            .build_call(mutex_lock_fn, &[m.into()], "")
            .or_llvm_err()?;
        builder.build_return(None).or_llvm_err()?;
        Ok(())
    }

    fn emit_cond_timedwait_ir(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        let fn_type = i64_type.fn_type(&[ptr_type.into(), ptr_type.into(), i64_type.into()], false);
        let func = self.get_or_declare_fn(module, "verum_cond_timedwait", fn_type);
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let mutex_unlock_fn = self.get_or_declare_fn(
            module,
            "verum_mutex_unlock",
            ctx.void_type().fn_type(&[ptr_type.into()], false),
        );
        let mutex_lock_fn = self.get_or_declare_fn(
            module,
            "verum_mutex_lock",
            ctx.void_type().fn_type(&[ptr_type.into()], false),
        );
        let futex_wait_fn = self.get_or_declare_fn(
            module,
            "verum_futex_wait",
            i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false),
        );

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);
        let cv = func
            .get_nth_param(0)
            .or_internal("missing param 0")?
            .into_pointer_value();
        let m = func
            .get_nth_param(1)
            .or_internal("missing param 1")?
            .into_pointer_value();
        let timeout_ns = func
            .get_nth_param(2)
            .or_internal("missing param 2")?
            .into_int_value();
        let seq = builder
            .build_load(i32_type, cv, "seq")
            .or_llvm_err()?
            .into_int_value();
        let seq64 = builder
            .build_int_z_extend(seq, i64_type, "seq64")
            .or_llvm_err()?;
        builder
            .build_call(mutex_unlock_fn, &[m.into()], "")
            .or_llvm_err()?;
        let cv_i64 = builder.build_ptr_to_int(cv, i64_type, "ci").or_llvm_err()?;
        let ret = builder
            .build_call(
                futex_wait_fn,
                &[cv_i64.into(), seq64.into(), timeout_ns.into()],
                "ret",
            )
            .or_llvm_err()?
            .basic_value_or("expected basic value")?;
        builder
            .build_call(mutex_lock_fn, &[m.into()], "")
            .or_llvm_err()?;
        builder.build_return(Some(&ret)).or_llvm_err()?;
        Ok(())
    }

    // ========================================================================
    // macOS — libSystem FFI declarations
    // ========================================================================
    //
    // **No host gate** (#70): emit-side function must be available on
    // every host so cross-compile from Linux/Windows to macOS produces
    // the right declarations.  Caller dispatches via `target_is_darwin(module)`.

    fn emit_macos_declarations(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        self.ensure_kqueue_declared(module)?;
        let i64_type = self.context.i64_type();
        let i32_type = self.context.i32_type();
        let ptr_type = self.context.ptr_type(AddressSpace::default());

        // All syscalls use i64 types to match VBC's uniform ABI convention.
        // On arm64, calling convention handles i64→i32 truncation transparently.
        let decls: &[(&str, FunctionType<'ctx>)] = &[
            // mmap/munmap use all-i64 to match VBC's Verum ABI (core/sys/darwin/libsystem.vr)
            (
                "mmap",
                i64_type.fn_type(
                    &[
                        i64_type.into(),
                        i64_type.into(),
                        i64_type.into(),
                        i64_type.into(),
                        i64_type.into(),
                        i64_type.into(),
                    ],
                    false,
                ),
            ),
            (
                "munmap",
                i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
            ),
            (
                "read",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            ),
            (
                "write",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            ),
            ("close", i64_type.fn_type(&[i64_type.into()], false)),
            (
                "pthread_create",
                // POSIX int return — matches the FFI Int32 (#46).
                i32_type.fn_type(
                    &[
                        ptr_type.into(),
                        ptr_type.into(),
                        ptr_type.into(),
                        ptr_type.into(),
                    ],
                    false,
                ),
            ),
            (
                "pthread_join",
                // POSIX int return — matches the FFI Int32 (#46).
                i32_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
            ),
            (
                "clock_gettime",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into()], false),
            ),
            (
                "nanosleep",
                i64_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
            ),
            (
                "socket",
                i64_type.fn_type(&[i64_type.into(), i64_type.into(), i64_type.into()], false),
            ),
            (
                "bind",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            ),
            (
                "listen",
                i64_type.fn_type(&[i64_type.into(), i64_type.into()], false),
            ),
            (
                "accept",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), ptr_type.into()], false),
            ),
            (
                "connect",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            ),
            ("fork", i64_type.fn_type(&[], false)),
            (
                "waitpid",
                i64_type.fn_type(&[i64_type.into(), ptr_type.into(), i64_type.into()], false),
            ),
        ];

        for (name, fn_type) in decls {
            if module.get_function(name).is_none() {
                module.add_function(name, *fn_type, None);
            }
        }
        Ok(())
    }

    // ========================================================================
    // WASM / WASI Platform Support
    // ========================================================================

    /// Emit WASI (WebAssembly System Interface) function declarations.
    ///
    /// These are imported from the host environment when running as a WASI module.
    /// Provides I/O, filesystem, clocks, and random number generation.
    pub fn emit_wasi_declarations(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();
        let ptr_type = ctx.ptr_type(AddressSpace::default());

        // WASI Preview 1 function signatures
        // All return errno (i32), 0 = success
        let wasi_fns: Vec<(&str, verum_llvm::types::FunctionType<'ctx>)> = vec![
            // I/O: fd_write(fd, iovs, iovs_len, nwritten) -> errno
            (
                "fd_write",
                i32_type.fn_type(
                    &[
                        i32_type.into(),
                        ptr_type.into(),
                        i32_type.into(),
                        ptr_type.into(),
                    ],
                    false,
                ),
            ),
            // I/O: fd_read(fd, iovs, iovs_len, nread) -> errno
            (
                "fd_read",
                i32_type.fn_type(
                    &[
                        i32_type.into(),
                        ptr_type.into(),
                        i32_type.into(),
                        ptr_type.into(),
                    ],
                    false,
                ),
            ),
            // I/O: fd_close(fd) -> errno
            ("fd_close", i32_type.fn_type(&[i32_type.into()], false)),
            // I/O: fd_seek(fd, offset, whence, newoffset) -> errno
            (
                "fd_seek",
                i32_type.fn_type(
                    &[
                        i32_type.into(),
                        i64_type.into(),
                        i32_type.into(),
                        ptr_type.into(),
                    ],
                    false,
                ),
            ),
            // Filesystem: path_open(fd, dirflags, path, path_len, oflags, fs_rights_base, fs_rights_inheriting, fdflags, opened_fd) -> errno
            (
                "path_open",
                i32_type.fn_type(
                    &[
                        i32_type.into(),
                        i32_type.into(),
                        ptr_type.into(),
                        i32_type.into(),
                        i32_type.into(),
                        i64_type.into(),
                        i64_type.into(),
                        i32_type.into(),
                        ptr_type.into(),
                    ],
                    false,
                ),
            ),
            // Clock: clock_time_get(id, precision, time) -> errno
            (
                "clock_time_get",
                i32_type.fn_type(&[i32_type.into(), i64_type.into(), ptr_type.into()], false),
            ),
            // Random: random_get(buf, buf_len) -> errno
            (
                "random_get",
                i32_type.fn_type(&[ptr_type.into(), i32_type.into()], false),
            ),
            // Process: proc_exit(code) -> !
            (
                "proc_exit",
                ctx.void_type().fn_type(&[i32_type.into()], false),
            ),
            // Args: args_sizes_get(argc, argv_buf_size) -> errno
            (
                "args_sizes_get",
                i32_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
            ),
            // Args: args_get(argv, argv_buf) -> errno
            (
                "args_get",
                i32_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
            ),
            // Environment: environ_sizes_get(count, buf_size) -> errno
            (
                "environ_sizes_get",
                i32_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
            ),
            // Environment: environ_get(environ, environ_buf) -> errno
            (
                "environ_get",
                i32_type.fn_type(&[ptr_type.into(), ptr_type.into()], false),
            ),
        ];

        for (name, fn_type) in wasi_fns {
            if module.get_function(name).is_none() {
                let func =
                    module.add_function(name, fn_type, Some(verum_llvm::module::Linkage::External));
                // WASI functions are imported from "wasi_snapshot_preview1" module
                func.set_call_conventions(0); // C calling convention
            }
        }
        Ok(())
    }

    /// Emit WASM memory.grow wrapper for the allocator.
    ///
    /// In WASM, memory can only grow via the `memory.grow` instruction.
    /// This function wraps it as a callable function for the bump allocator.
    /// Returns the old memory size in pages (64KB each), or -1 on failure.
    pub fn emit_wasm_memory_grow(&self, module: &Module<'ctx>) -> super::error::Result<()> {
        let ctx = self.context;
        let i32_type = ctx.i32_type();
        let i64_type = ctx.i64_type();

        // verum_os_alloc(size: i64) -> ptr
        // For WASM: calls memory.grow and returns the new memory base
        let ptr_type = ctx.ptr_type(AddressSpace::default());
        let func = self.get_or_declare_fn(
            module,
            "verum_wasm_memory_grow",
            ptr_type.fn_type(&[i64_type.into()], false),
        );
        if func.count_basic_blocks() > 0 {
            return Ok(());
        }

        let builder = ctx.create_builder();
        let entry = ctx.append_basic_block(func, "entry");
        builder.position_at_end(entry);

        let size = func
            .get_first_param()
            .or_internal("missing first param")?
            .into_int_value();

        // Convert bytes to pages (64KB = 65536 bytes, round up)
        let page_size = i64_type.const_int(65536, false);
        let pages_needed = builder
            .build_int_add(size, i64_type.const_int(65535, false), "round")
            .or_llvm_err()?;
        let pages = builder
            .build_int_unsigned_div(pages_needed, page_size, "pages")
            .or_llvm_err()?;
        let pages_i32 = builder
            .build_int_truncate(pages, i32_type, "p32")
            .or_llvm_err()?;

        // Call LLVM's memory.grow intrinsic
        // wasm.memory.grow(i32 pages) -> i32 old_size_in_pages (-1 on failure)
        let grow_fn = self.get_or_declare_fn(
            module,
            "llvm.wasm.memory.grow.i32",
            i32_type.fn_type(&[i32_type.into()], false),
        );
        let old_pages = builder
            .build_call(grow_fn, &[pages_i32.into()], "old")
            .or_llvm_err()?
            .basic_value_or("expected basic value")?
            .into_int_value();

        // Convert old pages to byte address: old_pages * 65536
        let old_pages_i64 = builder
            .build_int_z_extend(old_pages, i64_type, "op64")
            .or_llvm_err()?;
        let base_addr = builder
            .build_int_mul(old_pages_i64, page_size, "base")
            .or_llvm_err()?;
        let base_ptr = builder
            .build_int_to_ptr(base_addr, ptr_type, "ptr")
            .or_llvm_err()?;

        builder.build_return(Some(&base_ptr)).or_llvm_err()?;
        Ok(())
    }
}

// =============================================================================
// Manifest→runtime bridge zero-overhead pin tests (task #275).
//

// The architectural claim of #261 is that the runtime-bridge globals +
// getter functions emit IR that LLVM can constant-fold under LTO,
// producing zero-overhead access from stdlib code. These tests pin
// the IR-level invariants that *enable* that constant-folding:
//

//  1. Globals carry `Internal` linkage (not externally visible →
//  LLVM's GlobalOpt pass can prove no foreign module mutates).
//  2. Globals are const-initialized (initializer is a ConstantInt
//  → LLVM's ConstantPropagation pass can fold loads to constants).
//  3. Getters have a body consisting of a single `load` from the
//  const global followed by `ret` → InstSimplify folds the load
//  to the initializer at every call site under LTO.
//  4. The numeric value reaches the global initializer verbatim
//  (no truncation, no re-encoding).
//

// These properties together are *sufficient* to guarantee LLVM can
// constant-fold getter calls under LTO + GlobalOpt + ConstProp +
// InstSimplify. The pin tests therefore verify the IR-level inputs
// to those passes; testing the actual constant-folding outcome
// requires running the LLVM pass manager which adds heavy dependencies
// without strengthening the architectural guarantee.
// =============================================================================

#[cfg(test)]
mod runtime_bridge_zero_overhead_tests {
    use super::*;
    use verum_llvm::context::Context;

    #[test]
    fn bridge_global_async_worker_threads_default_zero() {
        // Pin: under default RuntimeBridgeValues (all-zero), the
        // global is emitted with const-zero initializer. This is
        // the input that LLVM constant-folds to a zero return at
        // every getter call site.
        let ctx = Context::create();
        let module = ctx.create_module("test_bridge_default");
        let pir = PlatformIR::new(&ctx);
        pir.emit_runtime_globals(&module).unwrap();
        pir.emit_runtime_bridge_getters(&module).unwrap();

        let global = module
            .get_global("__verum_runtime_async_worker_threads")
            .expect("global must be emitted");

        let init = global
            .get_initializer()
            .expect("global must have const initializer");
        let int_init = init.into_int_value();
        let value = int_init
            .get_zero_extended_constant()
            .expect("initializer must be a concrete int constant");
        assert_eq!(
            value, 0,
            "default RuntimeBridgeValues must produce zero initializer"
        );
    }

    #[test]
    fn bridge_global_async_worker_threads_carries_manifest_value() {
        // Pin: a non-zero manifest value lands in the global
        // initializer verbatim. This is the single architectural
        // invariant that lets the user's `[runtime].
        // async_worker_threads = 4` setting reach the stdlib.
        let ctx = Context::create();
        let module = ctx.create_module("test_bridge_value");
        let pir = PlatformIR::new(&ctx).with_runtime_bridge(RuntimeBridgeValues {
            async_worker_threads: 4,
            task_stack_size: 0,
        });
        pir.emit_runtime_globals(&module).unwrap();
        pir.emit_runtime_bridge_getters(&module).unwrap();

        let global = module
            .get_global("__verum_runtime_async_worker_threads")
            .expect("global must be emitted");
        let init = global.get_initializer().unwrap().into_int_value();
        let value = init.get_zero_extended_constant().unwrap();
        assert_eq!(
            value, 4,
            "manifest async_worker_threads=4 must reach the global"
        );
    }

    #[test]
    fn bridge_global_task_stack_size_carries_large_value() {
        // Pin: the task_stack_size field is u64 — verify a value
        // that wouldn't fit in u32 round-trips correctly through
        // the i64 wire format.
        let ctx = Context::create();
        let module = ctx.create_module("test_bridge_large");
        let large_stack: u64 = 16 * 1024 * 1024 * 1024; // 16 GiB
        let pir = PlatformIR::new(&ctx).with_runtime_bridge(RuntimeBridgeValues {
            async_worker_threads: 0,
            task_stack_size: large_stack,
        });
        pir.emit_runtime_globals(&module).unwrap();
        pir.emit_runtime_bridge_getters(&module).unwrap();

        let global = module
            .get_global("__verum_runtime_task_stack_size")
            .expect("global must be emitted");
        let init = global.get_initializer().unwrap().into_int_value();
        let value = init.get_zero_extended_constant().unwrap();
        assert_eq!(
            value, large_stack,
            "u64 task_stack_size must round-trip through i64 wire"
        );
    }

    #[test]
    fn bridge_globals_have_internal_linkage() {
        // Pin: the architectural claim "LTO can constant-fold"
        // requires Internal linkage so LLVM's GlobalOpt can prove
        // no foreign module mutates the value. External linkage
        // would defeat constant-folding.
        let ctx = Context::create();
        let module = ctx.create_module("test_bridge_linkage");
        let pir = PlatformIR::new(&ctx);
        pir.emit_runtime_globals(&module).unwrap();

        for name in &[
            "__verum_runtime_async_worker_threads",
            "__verum_runtime_task_stack_size",
        ] {
            let global = module
                .get_global(name)
                .unwrap_or_else(|| panic!("{} must be emitted", name));
            let linkage = global.get_linkage();
            assert_eq!(
                linkage,
                verum_llvm::module::Linkage::Internal,
                "{} must carry Internal linkage for LTO constant-folding; got {:?}",
                name,
                linkage
            );
        }
    }

    #[test]
    fn bridge_getters_are_emitted_with_body() {
        // Pin: the getter functions must have at least one basic
        // block with a body — without it, callers from stdlib
        // would link-fail. The body is a single load + ret which
        // InstSimplify folds under LTO.
        let ctx = Context::create();
        let module = ctx.create_module("test_bridge_getters");
        let pir = PlatformIR::new(&ctx);
        pir.emit_runtime_globals(&module).unwrap();
        pir.emit_runtime_bridge_getters(&module).unwrap();

        for name in &[
            "verum_get_runtime_async_worker_threads",
            "verum_get_runtime_task_stack_size",
        ] {
            let func = module
                .get_function(name)
                .unwrap_or_else(|| panic!("{} getter must be emitted", name));
            let bb_count = func.count_basic_blocks();
            assert!(
                bb_count >= 1,
                "{} must have at least one basic block; got {}",
                name,
                bb_count
            );
        }
    }

    #[test]
    fn bridge_getters_re_emission_is_idempotent() {
        // Pin: emit_runtime_bridge_getters can be called more than
        // once (multi-module link path) without producing duplicate
        // bodies or panicking. The implementation skips bodies
        // that already exist.
        let ctx = Context::create();
        let module = ctx.create_module("test_bridge_idempotent");
        let pir = PlatformIR::new(&ctx);
        pir.emit_runtime_globals(&module).unwrap();
        pir.emit_runtime_bridge_getters(&module).unwrap();
        // Call again — must be idempotent.
        pir.emit_runtime_bridge_getters(&module).unwrap();
        pir.emit_runtime_bridge_getters(&module).unwrap();

        let func = module
            .get_function("verum_get_runtime_async_worker_threads")
            .unwrap();
        // Still exactly one entry block.
        assert_eq!(
            func.count_basic_blocks(),
            1,
            "idempotent re-emission must not duplicate basic blocks"
        );
    }
}

#[cfg(test)]
#[path = "../../tests/llvm/spawn_pack_bounds.rs"]
mod spawn_pack_bounds_tests;

#[cfg(test)]
mod program_entry_tests {
    use super::*;
    use crate::llvm::{LoweringConfig, VbcToLlvmLowering};
    use verum_fast_parser::Parser;
    use verum_llvm::{targets::TargetTriple, values::CallSiteValue};
    use verum_vbc::codegen::VbcCodegen;

    #[test]
    fn library_lowering_owns_no_process_entry_but_program_lowering_does() {
        for (source, executable) in [
            ("public fn ordinary(value: Int) -> Int { value }", false),
            ("fn main() -> Int { 7 }", true),
        ] {
            let vbc = VbcCodegen::new().compile_module(&Parser::new(source).parse_module().unwrap()).unwrap();
            let context = Context::create();
            let mut lower = VbcToLlvmLowering::new(&context,
                LoweringConfig::debug("entry-ownership").with_debug_info(false));
            lower.lower_module(&vbc).unwrap();
            lower.module().verify().unwrap();
            assert_eq!(lower.module().get_function("main").is_some(), executable);
            assert_eq!(lower.module().get_function("verum_main").is_some(), executable);
            if !executable {
                assert!(lower.module().get_function("mainCRTStartup").is_none());
            }
        }
    }

    #[test]
    fn platform_program_entry_calls_the_selected_identity_on_every_target() {
        for triple in [
            "aarch64-apple-darwin",
            "x86_64-unknown-linux-gnu",
            "aarch64-unknown-linux-gnu",
            "x86_64-pc-windows-msvc",
        ] {
            let context = Context::create();
            let module = context.create_module("selected-entry");
            module.set_triple(&TargetTriple::create(triple));
            let ty = context.i64_type();
            let selected = module.add_function("selected_entry", ty.fn_type(&[], false), None);
            let decoy = module.add_function("verum_main", ty.fn_type(&[], false), None);
            let builder = context.create_builder();
            for (function, result) in [(selected, 7), (decoy, 99)] {
                builder.position_at_end(context.append_basic_block(function, "entry"));
                builder.build_return(Some(&ty.const_int(result, false))).unwrap();
            }
            let platform = PlatformIR::new(&context);
            platform.emit_program_entry(&module, selected, false).unwrap();
            module.verify().unwrap();
            let main = module.get_function("main").unwrap();
            let calls: Vec<_> = main.get_basic_blocks().into_iter()
                .flat_map(|block| block.get_instructions())
                .filter_map(|instruction| CallSiteValue::try_from(instruction).ok())
                .filter_map(|call| call.get_called_fn_value())
                .collect();
            assert_eq!(calls, vec![selected]);
            assert_eq!(module.get_function("_start").is_some(), triple.contains("linux"));
            assert_eq!(module.get_function("mainCRTStartup").is_some(), triple.contains("windows"));
        }
    }

    #[test]
    fn parameterized_program_entry_is_refused_without_emitting_main() {
        let context = Context::create();
        let module = context.create_module("invalid-entry");
        let ty = context.i64_type();
        let selected = module.add_function("requires_input", ty.fn_type(&[ty.into()], false), None);
        assert!(PlatformIR::new(&context).emit_program_entry(&module, selected, false).is_err());
        assert!(module.get_function("main").is_none());
        module.verify().unwrap();
    }
}
