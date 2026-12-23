//! VBC → LLVM IR lowering + native-binary generation.
//!
//! Extracted from `pipeline.rs` (#106 Phase 20). Houses the
//! AOT-only LLVM lowering surface that translates VBC bytecode
//! to LLVM IR (CPU code path) and drives the native-binary
//! generation steps that follow:
//!
//!  * `lower_vbc_to_llvm` — core CPU compilation step;
//!  translates VBC bytecode instructions to LLVM IR via
//!  `VbcToLlvmLowering`, applying tier-aware CBGR
//!  optimisations.
//!  * `execute_llvm_jit` — JIT-execute the LLVM module via
//!  ExecutionEngine; called from the VBC JIT path.
//!  * `generate_native_from_llvm` — emit native object file
//!  from LLVM IR (post-optimisation), invoke the linker.
//!  * `analyze_compilation_paths` — pre-codegen analysis that
//!  classifies each function as CPU / GPU / Both for routing
//!  to the appropriate code-generator.

use std::path::PathBuf;

use anyhow::Result;
use tracing::{debug, info};

use verum_codegen::llvm::{
    LoweringConfig as LlvmLoweringConfig, LoweringStats as LlvmLoweringStats, VbcToLlvmLowering,
};

use crate::compilation_path::{
    CompilationPath, TargetConfig as PathTargetConfig, analyze_function, determine_compilation_path,
};

use super::CompilationPipeline;

impl<'s> CompilationPipeline<'s> {
    /// Lower a VBC module to LLVM IR.
    ///
    /// This is the core of the CPU compilation path. It translates VBC bytecode
    /// instructions to LLVM IR, applying tier-aware CBGR optimizations.
    pub(super) fn lower_vbc_to_llvm<'ctx>(
        &self,
        llvm_context: &'ctx verum_codegen::llvm::verum_llvm::context::Context,
        vbc_module: &std::sync::Arc<verum_vbc::module::VbcModule>,
    ) -> Result<(
        verum_codegen::llvm::verum_llvm::module::Module<'ctx>,
        LlvmLoweringStats,
    )> {
        let input_path = &self.session.options().input;
        let module_name = input_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("main");

        // Configure lowering based on session options
        let opt_level = self.session.options().optimization_level;
        let config = if opt_level >= 2 {
            LlvmLoweringConfig::release(module_name)
        } else if opt_level == 0 {
            LlvmLoweringConfig::debug(module_name)
        } else {
            LlvmLoweringConfig::new(module_name).with_opt_level(opt_level)
        };

        // Wire debug info and coverage flags
        let config = config
            .with_debug_info(self.session.options().debug_info)
            .with_coverage(self.session.options().coverage);

        // Set the target triple from `--target`, falling back to the
        // host. This field is what `target_triple::target_is_*(module)`
        // reads for every per-platform decision in verum_codegen, so
        // hardcoding the host here silently made a cross build emit
        // host-shaped bodies. The absent case is handled once, by
        // LoweringConfig's own `get_default_triple()` fallback — do
        // not re-derive it here, or the two consumers diverge again.
        let config = match self.session.options().target_triple {
            Some(ref triple) => config.with_target(triple.clone()),
            None => config,
        };

        // Wire the AOT permission policy into lowering. `None` is the
        // trusted-application default — `PermissionAssert` is elided.
        // `Some` makes the lowerer bake the policy into every
        // permission gate at compile time, sealing the resolved
        // grants in the binary so `--aot` runs of script-shaped
        // sources enforce identically to the interpreter.
        let mut config = config.with_permission_policy(self.session.aot_permission_policy());
        let target = self.session.target_settings()?;
        config.target_cpu = target.cpu;
        config.target_features = target.features;

        info!("  Lowering VBC to LLVM IR (opt level: {})", opt_level);

        // CBGR escape analysis runs inside `lower_module` scoped to reachable
        // functions without cloning the full module when `config.cbgr_elimination`
        // is enabled (T5582).
        let mut lowering = VbcToLlvmLowering::new(llvm_context, config);
        lowering
            .lower_module(vbc_module)
            .map_err(|e| anyhow::anyhow!("VBC → LLVM lowering failed: {}", e))?;
        // These direct JIT and AOT entry points bypass the optimization pipeline.
        // Admit the same call ABIs and structural IR before handing off the module.
        lowering
            .verify()
            .map_err(|e| anyhow::anyhow!("VBC → LLVM verification failed: {}", e))?;

        let stats = lowering.stats().clone();
        let llvm_module = lowering.into_module();

        // Optionally dump IR for debugging
        if self.session.options().verbose > 1 {
            debug!(
                "Generated LLVM IR:\n{}",
                llvm_module.print_to_string().to_string_lossy()
            );
        }

        Ok((llvm_module, stats))
    }

    /// Run the generated C main wrapper, including runtime initialization
    /// and typed cleanup. A process start stub is never a function fallback.
    pub(super) fn execute_llvm_jit(
        &self,
        llvm_module: verum_codegen::llvm::verum_llvm::module::Module<'_>,
    ) -> Result<i64> {
        let program = self.session.options().input.to_string_lossy();
        // SAFETY: run_vbc_jit supplies a lowered program from this session.
        // The JIT checks the exact C wrapper ABI before materialization and
        // owns the module and argument storage for this synchronous invocation.
        let status = unsafe { verum_codegen::llvm::jit::run_main(llvm_module, &program) }?;
        Ok(i64::from(status))
    }

    /// Generate a native executable from an LLVM module.
    pub(super) fn generate_native_from_llvm(
        &self,
        llvm_module: &verum_codegen::llvm::verum_llvm::module::Module<'_>,
    ) -> Result<PathBuf> {
        use verum_codegen::llvm::verum_llvm::targets::{
            CodeModel, FileType, InitializationConfig, RelocMode, Target,
        };

        // Initialize LLVM targets ONCE per process.
        {
            static INIT: std::sync::Once = std::sync::Once::new();
            INIT.call_once(|| {
                let _ = Target::initialize_native(&InitializationConfig::default());
            });
        }

        // Get input path and determine output paths
        let input_path = &self.session.options().input;
        let project_root = self.get_project_root(input_path);

        let profile = if self.session.options().optimization_level >= 2 {
            "release"
        } else {
            "debug"
        };

        let target_dir = project_root.join("target");
        let profile_dir = target_dir.join(profile);
        let build_dir = target_dir.join("build");

        std::fs::create_dir_all(&profile_dir)?;
        std::fs::create_dir_all(&build_dir)?;

        let module_name = input_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("main");

        let output_path = if self
            .session
            .options()
            .output
            .to_str()
            .unwrap_or("")
            .is_empty()
        {
            profile_dir.join(if cfg!(windows) {
                format!("{}.exe", module_name)
            } else {
                module_name.to_string()
            })
        } else {
            self.session.options().output.clone()
        };

        // Create target machine
        let settings = self.session.target_settings()?;
        let triple = verum_codegen::llvm::verum_llvm::targets::TargetTriple::create(&settings.triple);
        let target = Target::from_triple(&triple)
            .map_err(|e| anyhow::anyhow!("Failed to get target: {}", e))?;

        let opt_level = match self.session.options().optimization_level {
            // GLOBALISEL-NULLMMO-1 (task #21 codegen-crash root): at
            // OptimizationLevel::None AArch64 selects via GlobalISel,
            // whose RegBankSelect dereferences a load's memory operand
            // unconditionally (AArch64RegisterBankInfo::isLoadFromFPType,
            // KERN_INVALID_ADDRESS at 0x0 — symbolized via the
            // unstripped-twin trick, .ips frames 0-10). Loads that
            // legitimately drop their MMO crash the WHOLE compile,
            // intermittently per emitted-IR shape. Clamp machine-code
            // selection to Less: SelectionDAG replaces the buggy path;
            // the IR-level pass pipeline is governed separately, so
            // -O0 semantics are unchanged.
            // NB: the later "RegAllocGreedy crashes at >= O1" theory was a
            // misattribution — the real fault was the malformed
            // `verum_string_join` loop PHI (fixed in runtime.rs); the greedy
            // allocator is crash-free on valid IR at every level. So keep the
            // normal mapping (only the GlobalISel-avoiding 0/1 clamp remains).
            0 => verum_codegen::llvm::verum_llvm::OptimizationLevel::Less,
            1 => verum_codegen::llvm::verum_llvm::OptimizationLevel::Less,
            2 => verum_codegen::llvm::verum_llvm::OptimizationLevel::Default,
            _ => verum_codegen::llvm::verum_llvm::OptimizationLevel::Aggressive,
        };

        let target_machine = target
            .create_target_machine(
                &triple,
                &settings.cpu,
                &settings.features,
                opt_level,
                RelocMode::Default,
                CodeModel::Default,
            )
            .ok_or_else(|| anyhow::anyhow!("Failed to create target machine"))?;

        // Write object file
        let obj_path = build_dir.join(format!("{}.o", module_name));
        info!("  Writing object file to {}", obj_path.display());

        target_machine
            .write_to_file(llvm_module, FileType::Object, &obj_path)
            .map_err(|e| anyhow::anyhow!("Failed to write object file: {}", e))?;

        // Link into executable.  GPU-usage probe (#100): if the
        // post-pass module has no `verum_metal_ensure_init` body,
        // skip Metal/Foundation/objc framework links.
        let needs_metal = llvm_module
            .get_function("verum_metal_ensure_init")
            .map(|f| f.count_basic_blocks() > 0)
            .unwrap_or(false);
        info!("  Linking executable to {}", output_path.display());
        self.link_executable(&[obj_path], &output_path, needs_metal)?;

        Ok(output_path)
    }

    /// Analyze VBC module to determine compilation paths for each function.
    ///
    /// This phase analyzes the VBC bytecode to determine whether functions
    /// should be compiled via the CPU path (LLVM IR) or GPU path (MLIR).
    ///
    /// # Arguments
    ///
    /// * `vbc_module` - The VBC module to analyze
    /// * `target_config` - Target configuration (GPU availability, thresholds, etc.)
    ///
    /// # Returns
    ///
    /// Returns Ok(()) if all functions can be compiled, or an error if GPU
    /// compilation is required but unavailable.
    pub(super) fn analyze_compilation_paths(
        &self,
        vbc_module: &std::sync::Arc<verum_vbc::module::VbcModule>,
        target_config: &PathTargetConfig,
    ) -> Result<()> {
        use tracing::{debug, warn};

        let mut cpu_count = 0usize;
        let mut gpu_count = 0usize;
        let mut hybrid_count = 0usize;
        let mut total_tensor_ops = 0usize;
        let mut total_gpu_ops = 0usize;

        for func_desc in &vbc_module.functions {
            let func_name = vbc_module
                .strings
                .get(func_desc.name)
                .unwrap_or("<unknown>");

            // Analyze the function
            let analysis = match analyze_function(func_desc, vbc_module) {
                Ok(a) => a,
                Err(e) => {
                    debug!("  Function '{}': analysis skipped ({})", func_name, e);
                    // Skip functions that can't be analyzed (e.g., no bytecode)
                    cpu_count += 1;
                    continue;
                }
            };

            // Determine compilation path
            let path = determine_compilation_path(&analysis, target_config);

            // Track statistics
            total_tensor_ops += analysis.tensor_op_count;
            total_gpu_ops += analysis.gpu_op_count;

            match &path {
                CompilationPath::Cpu => {
                    cpu_count += 1;
                    debug!(
                        "  Function '{}': CPU path ({} instructions, {} tensor ops)",
                        func_name, analysis.instruction_count, analysis.tensor_op_count
                    );
                }
                CompilationPath::Gpu => {
                    gpu_count += 1;
                    debug!(
                        "  Function '{}': GPU path ({} GPU ops, {} tensor ops)",
                        func_name, analysis.gpu_op_count, analysis.tensor_op_count
                    );

                    // Currently, GPU path requires MLIR which isn't wired for VBC yet
                    if !target_config.has_gpu {
                        warn!(
                            "Function '{}' requires GPU but no GPU target available, falling back to CPU",
                            func_name
                        );
                    }
                }
                CompilationPath::Hybrid { gpu_regions } => {
                    hybrid_count += 1;
                    debug!(
                        "  Function '{}': Hybrid path ({} CPU + {} GPU regions)",
                        func_name,
                        analysis.instruction_count - analysis.gpu_op_count,
                        gpu_regions.len()
                    );
                }
            }
        }

        info!(
            "Compilation path analysis: {} CPU, {} GPU, {} hybrid functions ({} tensor ops, {} GPU ops total)",
            cpu_count, gpu_count, hybrid_count, total_tensor_ops, total_gpu_ops
        );

        // For now, we only support CPU path - error on GPU-only functions
        if gpu_count > 0 && !target_config.has_gpu {
            warn!(
                "{} functions require GPU compilation but will use CPU fallback",
                gpu_count
            );
        }

        Ok(())
    }
}
