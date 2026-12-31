//! Shared VM admission for newly compiled and cached programs.
//! A standalone hit runs from the validated image and invocation session.
//! Project hits additionally verify the declaration in the requested source.

use super::CompilationPipeline;
use crate::session::{JitReport, Session};
use anyhow::Result;
use verum_common::{List, Text};
use verum_vbc::interpreter::{Interpreter as VbcInterpreter, InterpreterConfig, InterpreterImage};
use verum_vbc::module::{FunctionId as VbcFunctionId, VbcModule};

impl Session {
    /// Relative native-library references follow the invocation's input.
    /// Its location is deliberately absent from the portable VBC wire format.
    pub(super) fn execution_source_dir(&self) -> &std::path::Path {
        let input = self.options().input.as_path();
        if input.is_file() {
            input.parent().unwrap_or(input)
        } else {
            input
        }
    }

    /// Execute a pre-compiled VBC module. The caller must validate untrusted
    /// wire data and install any script permission policy for this invocation.
    ///
    /// A project cache hit parses only the requested source snapshot for
    /// its declaration identity. Neither cache metadata nor sibling bytecode
    /// selects that identity. Standalone bytecode keeps ordinary discovery.
    pub fn run_compiled_vbc(
        &mut self,
        image: impl Into<InterpreterImage>,
        args: List<Text>,
        project_file: Option<verum_ast::FileId>,
    ) -> Result<()> {
        self.begin_execution();
        let mut image = image.into();
        // Fingerprint the module as it arrives from the cache, so it can
        // be compared against the one printed at compile time (T0737).
        super::vbc_codegen::trace_module_fingerprint(image.module(), "from-cache");

        let entry_name = if let Some(file) = project_file {
            // Only project entry resolution requires the source front end.
            let mut pipeline = CompilationPipeline::new(self);
            anyhow::ensure!(
                pipeline.phase_load_source()? == file,
                "cached program does not belong to the requested source"
            );
            let entry = pipeline.phase_parse(file)?;
            // Entry parsing can itself emit filesystem-dependent diagnostics.
            // Keep these visible even if the filesystem changed during admission.
            pipeline.diagnostic_gate()?;
            let name = pipeline.project_main_name(&entry)?;
            anyhow::ensure!(
                name.is_some() || entry.is_script(),
                "no application entry selected for the requested project source"
            );
            name
        } else {
            None
        };
        // Restore this before constructors can resolve any relative libraries.
        // An in-memory image may still carry another caller's source path.
        let origin = self.execution_source_dir().to_string_lossy();
        image.set_source_dir(&origin);
        self.interpret_vbc(image, args, entry_name.as_deref())
    }

    pub(super) fn program_arguments(&self, arguments: List<Text>) -> std::sync::Arc<[Text]> {
        let program = Text::from(self.options().input.to_string_lossy().as_ref());
        std::iter::once(program).chain(arguments).collect()
    }

    /// Apply session permission before VM creation can allocate a code cache.
    /// The caller owns all other settings, including budgets and cancellation.
    pub(crate) fn instantiate_interpreter(
        &self,
        image: InterpreterImage,
        mut config: InterpreterConfig,
    ) -> verum_vbc::interpreter::InterpreterResult<VbcInterpreter> {
        if let Some(policy) = self.options().baseline_jit_policy {
            config.jit_policy = policy;
        }
        image.instantiate(config)
    }

    pub(crate) fn configure_interpreter_diagnostics(
        &self,
        interpreter: &mut VbcInterpreter,
    ) -> Result<()> {
        if self.options().runtime_diagnostics {
            interpreter
                .state
                .enable_cbgr_diagnostics(verum_vbc::interpreter::diagnostics::MAX_CBGR_EVENTS)?;
            interpreter.state.enable_method_dispatch_profile(
                verum_common::runtime_diagnostics::MAX_METHOD_DISPATCH_SITES,
            )?;
            interpreter
                .state
                .tasks
                .enable_diagnostics(verum_common::runtime_diagnostics::MAX_ASYNC_TASK_ROWS)?;
        }
        Ok(())
    }

    /// A short constructor or the whole entry can fit between dispatch polls.
    pub(crate) fn check_execution_cancelled(&self) -> Result<()> {
        anyhow::ensure!(
            !self
                .options()
                .cancel_flag
                .as_ref()
                .is_some_and(|flag| flag.load(std::sync::atomic::Ordering::Relaxed)),
            "VBC execution cancelled"
        );
        Ok(())
    }

    /// One execution path for freshly compiled, cached and argument-bearing
    /// programs. Constructors, permissions and diagnostic capture share the
    /// same lifecycle, including failures before the entry body returns.
    pub(super) fn interpret_vbc(
        &self,
        image: InterpreterImage,
        args: List<Text>,
        entry_name: Option<&str>,
    ) -> Result<()> {
        use crate::compilation_metrics::invocation::mark;
        mark("vm_begin");
        crate::api::ensure_scripting_compiler_installed();
        let rt = &self.language_features().runtime;
        // Always admit an explicit target before constructors. A cached
        // standalone program without machine queries needs no backend.
        let needs_machine = self.explicit_machine() || verum_vbc::target::may_query_machine(image.module());
        let target_capabilities = if needs_machine { self.execution_target()? } else { None };
        let trace_phases = std::env::var_os("VERUM_TRACE_PHASES").is_some();
        if trace_phases {
            eprintln!("[vm] execution target requested={needs_machine}");
        }
        let config = InterpreterConfig {
            program_arguments: self.program_arguments(args),
            target_capabilities,
            async_scheduler: rt.async_scheduler.as_str().to_string(),
            async_worker_threads: rt.async_worker_threads,
            futures_enabled: rt.futures,
            nurseries_enabled: rt.nurseries,
            task_stack_size: rt.task_stack_size,
            heap_policy: rt.heap_policy.as_str().to_string(),
            cancel_flag: self.options().cancel_flag.clone(),
            // Production services have no implicit test-runner deadline or cap.
            timeout_ms: 0,
            max_instructions: 0,
            ..InterpreterConfig::default()
        };
        let admitted = image.module().clone();
        let mut interpreter = self.instantiate_interpreter(image, config)?;
        if let Some(policy) = self.take_script_permission_policy() {
            interpreter.state.permission_router.set_policy(policy.0);
            if let Some(target_policy) = policy.1 {
                interpreter
                    .state
                    .permission_router
                    .set_target_policy(target_policy);
            }
        }
        self.configure_interpreter_diagnostics(&mut interpreter)?;
        let mut capture_jit = false;
        let result = (|| {
            let main = Self::find_main_function_id(&interpreter.state.module, entry_name)?;
            self.check_execution_cancelled()?;
            capture_jit = self.jit_reporting();
            mark("constructors_begin");
            interpreter
                .run_global_ctors()
                .map_err(|error| anyhow::anyhow!("VBC global_ctors error: {error:?}"))?;
            self.check_execution_cancelled()?;
            mark("entry_call");
            let result = Self::invoke_application(&mut interpreter, main);
            mark("entry_return");
            self.finalize_run_result(result)
        })();
        if trace_phases || capture_jit {
            let report = baseline_jit_report(
                &interpreter,
                self.options().runtime_diagnostics,
                result.is_ok(),
            );
            if capture_jit {
                self.record_jit_report(report);
            }
            if trace_phases {
                trace_baseline_jit(&report);
            }
        }
        if let Some(cbgr) = interpreter.state.cbgr_report()
            && let Some(method_dispatch) = interpreter.state.method_dispatch_report()
            && let Some(async_tasks) = interpreter.state.tasks.diagnostics_report()
        {
            self.record_runtime_report(crate::session::RuntimeMeasurements {
                cbgr,
                method_dispatch,
                async_tasks,
            });
        }
        if result.is_ok() {
            self.record_compiled_vbc(admitted);
        }
        result
    }

    /// Entry discovery has established the ABI. A list is still required
    /// when no arguments were supplied, including under the test harness.
    pub(super) fn invoke_application(
        interpreter: &mut VbcInterpreter,
        main: VbcFunctionId,
    ) -> verum_vbc::interpreter::InterpreterResult<verum_vbc::Value> {
        if interpreter
            .state
            .module
            .get_function(main)
            .is_some_and(|f| f.arity() == 1)
        {
            let arguments = interpreter.state.config.program_arguments.clone();
            let list = interpreter.alloc_string_list(&arguments[1..])?;
            interpreter.call(main, &[list])
        } else {
            interpreter.execute_function(main)
        }
    }

    /// Tier-parity exit-code propagation.
    ///
    /// When the entry point returns an `Int`, surface it to the OS as the
    /// process exit status — matching what AOT compilation produces (where
    /// `main`'s return value lands directly in `_exit`). Without this, the
    /// interpreter would run `fn main() -> Int { 1 }` to completion but
    /// the process would exit 0, silently masking failures.
    ///
    /// Behaviour:
    /// - `Int` value → record exit code = `value as i32`.
    /// - `Bool` → record 0 for true, 1 for false (Unix convention).
    /// - `Unit` / `Nil` / anything else → leave exit code as `None`,
    ///  which the CLI maps to `0`.
    ///
    /// **Why record instead of `std::process::exit`?** The pipeline runs
    /// inside a CLI driver that needs to perform post-execution work —
    /// persisting the script-mode VBC cache, flushing telemetry, printing
    /// `--timings` — *before* the OS terminates the process. Calling
    /// `process::exit` from inside the interpreter would short-circuit
    /// the cache-store step and force every script to re-pay the full
    /// compile cost on its next invocation. The CLI takes the recorded
    /// code from `Session::take_exit_code()` after housekeeping and
    /// translates to `process::exit` there.
    ///
    /// The shared interpreter entry forwards the result with or without
    /// arguments to the program.
    /// Script wrappers (`__verum_script_main`) pass through transparently:
    /// the parser lifts an unsemicoloned tail expression into the
    /// wrapper's return slot, so a script ending in `42` records 42 here.
    fn propagate_main_exit_code(&self, value: &verum_vbc::Value) {
        if value.is_int() {
            let code = value.as_i64() as i32;
            self.record_exit_code(code);
            return;
        }
        if value.is_bool() {
            self.record_exit_code(if value.as_bool() { 0 } else { 1 });
        }
        // Unit / Nil / Float / Object / Pointer / String — no exit-code
        // semantics. CLI defaults to 0.
    }

    /// Map an interpreter execution result into a pipeline result
    /// while honouring the cooperative `ProcessExit` control-flow
    /// signal raised by `exit(n)` calls. The interpreter returns
    /// `Err(InterpreterError::ProcessExit(n))` so the driver can run
    /// post-execution housekeeping (script-cache store, timing
    /// flush, future telemetry) *before* the OS terminates. Any
    /// other `Err` is a real runtime failure; `Ok` carries the
    /// script's terminal value which feeds `propagate_main_exit_code`.
    fn finalize_run_result(
        &self,
        result: verum_vbc::interpreter::InterpreterResult<verum_vbc::Value>,
    ) -> Result<()> {
        // T0747: one line per run, both numbers — coercions AND inventions.
        //
        // Reported HERE, not in `Interpreter::run_main`, because that is not
        // the function a run goes through: every entry point reaches the
        // program via `interpreter.call(main_func_id, …)` and finishes here.
        // The first placement printed nothing and looked like "nothing was
        // invented"; it was an instrument on a path never taken.
        verum_vbc::interpreter::lenient::report_at_exit();

        use verum_vbc::interpreter::InterpreterError;
        match result {
            Ok(value) => {
                self.propagate_main_exit_code(&value);
                Ok(())
            }
            Err(InterpreterError::ProcessExit(code)) => {
                self.record_exit_code(code);
                Ok(())
            }
            Err(e) => Err(anyhow::anyhow!("VBC execution error: {}", e)),
        }
    }

    /// A checked project supplies its source declaration.
    /// Scripts and standalone modules share `VbcModule::entry_main_for`
    /// so Tier 0 (interpreter) and Tier 1 (AOT) always agree on the
    /// exact entry point (including `__verum_script_main`).
    pub(super) fn find_main_function_id(
        vbc_module: &VbcModule,
        entry_name: Option<&str>,
    ) -> Result<VbcFunctionId> {
        match vbc_module.entry_main_for(entry_name) {
            verum_vbc::module::EntryMain::Unique { index } => Ok(VbcFunctionId(index as u32)),
            verum_vbc::module::EntryMain::Ambiguous { candidates } => Err(anyhow::anyhow!(
                "ambiguous entry point: {} candidates: {}. Select a single application entry.",
                candidates.len(),
                candidates.join(", ")
            )),
            verum_vbc::module::EntryMain::None => Err(anyhow::anyhow!(
                "No main function found in VBC module. Expected main() or main(args: List<Text>)"
            )),
        }
    }
}

#[cold]
fn baseline_jit_report(vm: &VbcInterpreter, runtime_diagnostics: bool, run_ok: bool) -> JitReport {
    use verum_vbc::jit::JitPolicy;

    let config = &vm.state.config;
    let cache = vm.state.baseline_jit();
    let exits = cache.map(|c| c.live_frame_exits()).unwrap_or_default();
    let code_bytes = cache.map_or(0, |c| c.arena_code_bytes());
    let status = match config.jit_policy {
        JitPolicy::Disabled => "disabled",
        JitPolicy::AllowNative if cache.is_none() => "no_cache",
        JitPolicy::AllowNative if exits.returned > 0 => "returned",
        JitPolicy::AllowNative if exits.deoptimized > 0 => "deoptimized_only",
        JitPolicy::AllowNative if code_bytes > 0 => "code_no_exit",
        JitPolicy::AllowNative => "cache_no_exit",
    };
    JitReport {
        policy: match config.jit_policy {
            JitPolicy::Disabled => "Disabled",
            JitPolicy::AllowNative => "AllowNative",
        },
        status,
        cache: cache.is_some(),
        cache_verified_functions: cache.map_or(0, |c| c.verified_functions()),
        typed_facts: vm.state.module.typed_facts.len(),
        code_bytes,
        returned: exits.returned,
        deoptimized: exits.deoptimized,
        runtime_diagnostics,
        count_instructions: config.count_instructions,
        cancel_flag: config.cancel_flag.is_some(),
        timeout_ms: config.timeout_ms,
        max_instructions: config.max_instructions,
        run_ok,
    }
}

#[cold]
fn trace_baseline_jit(report: &JitReport) {
    use std::io::Write;

    let _ = writeln!(
        std::io::stderr().lock(),
        "[vm] baseline_jit policy={} status={} cache={} cache_verified_functions={} \
         typed_facts={} code_bytes={} returned={} deoptimized={} \
         runtime_diagnostics={} count_instructions={} cancel_flag={} \
         timeout_ms={} max_instructions={} run_ok={}",
        report.policy,
        report.status,
        report.cache,
        report.cache_verified_functions,
        report.typed_facts,
        report.code_bytes,
        report.returned,
        report.deoptimized,
        report.runtime_diagnostics,
        report.count_instructions,
        report.cancel_flag,
        report.timeout_ms,
        report.max_instructions,
        report.run_ok,
    );
}
