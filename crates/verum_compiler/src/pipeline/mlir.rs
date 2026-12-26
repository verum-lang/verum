//! MLIR JIT/AOT compilation (GPU code path).
//!
//! Extracted from `pipeline.rs` (#106 Phase 15). Houses the
//! AST → Verum MLIR dialect → LLVM dialect → JIT/AOT path used
//! exclusively for GPU targets (`@device(GPU)` annotation or
//! tensor-op threshold detection). CPU code never touches MLIR;
//! it uses LLVM IR directly via `pipeline/native_codegen.rs`.
//!
//! Methods:
//!
//!  * `run_mlir_jit` — JIT-compile + execute the module via
//!  MLIR ExecutionEngine for a scalar host entry point.
//!  * `execute_mlir_jit` — internal helper that drives the
//!  ExecutionEngine after lowering.
//!  * `run_mlir_aot` — validate the GPU partition before native linking.

use std::time::Instant;

use anyhow::{Context as AnyhowContext, Result};
use tracing::info;

use verum_common::{List, Text};
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

use super::CompilationPipeline;
use verum_codegen::mlir::{GpuTarget, MlirCodegen, MlirConfig, MlirContext};

impl<'s> CompilationPipeline<'s> {
    // ==================== MLIR COMPILATION ====================

    fn gpu_target(&self, target_triple: &str) -> Result<GpuTarget> {
        let backend = self
            .session
            .language_features()
            .codegen
            .gpu_backend
            .as_str();
        Ok(match backend {
            "auto" if verum_codegen::llvm::target_triple::triple_str_is_darwin(target_triple) => {
                GpuTarget::Metal
            }
            "auto" => GpuTarget::Cuda,
            value => GpuTarget::from_str(value).with_context(|| {
                format!("Unknown GPU backend {value:?}. Expected auto, cuda, rocm, vulkan or metal")
            })?,
        })
    }

    /// Experimental host JIT for the scalar subset of an MLIR partition.
    /// The packed entry ABI has no command-line arguments.
    pub fn run_mlir_jit(&mut self, args: List<Text>) -> Result<()> {
        use verum_codegen::llvm::target_settings::TargetSettings;
        self.session.begin_execution();
        anyhow::ensure!(
            args.is_empty(),
            "MLIR JIT entry points do not accept arguments"
        );
        let host = TargetSettings::resolve(None, None, None)?;
        let requested = self.session.target_settings()?;
        anyhow::ensure!(
            requested.triple == host.triple,
            "MLIR JIT requires the host target {}, received {}",
            host.triple,
            requested.triple
        );
        let gpu_target = self.gpu_target(host.triple.as_str())?;

        let start = Instant::now();
        info!("Starting MLIR JIT compilation");

        // Phase 1: Load source
        let file_id = self.phase_load_source()?;

        // Phase 2: Parse
        let module = self.phase_parse(file_id)?;

        // Phase 3: Type check
        self.check_single_entry(&module, None)?;
        self.validate_execution_inputs(&module)?;

        // Phase 4: Convert AST to VBC bytecode
        info!("  Converting AST to VBC bytecode");
        let codegen_config = CodegenConfig {
            module_name: "mlir_jit".to_string(),
            debug_info: self.session.options().verbose > 0,
            optimization_level: self.session.options().optimization_level,
            ..Default::default()
        };
        let mut vbc_codegen = VbcCodegen::with_config(codegen_config);
        let vbc_module = vbc_codegen
            .compile_module(&module)
            .with_context(|| "Failed to compile AST to VBC")?;

        info!(
            "  VBC bytecode generated: {} functions",
            vbc_module.functions.len()
        );

        let verbose = self.session.options().verbose > 0;
        let config = MlirConfig::new("mlir_jit")
            .with_optimization_level(self.session.options().optimization_level)
            .with_debug_info(verbose)
            .with_verbose(verbose);
        let context = MlirContext::new()?;
        let mut codegen = MlirCodegen::new(&context, config)?;
        codegen.lower_vbc_module(&vbc_module, gpu_target)?;
        codegen.validate_gpu_partition(gpu_target)?;
        codegen.optimize()?;
        if verbose {
            info!("Generated MLIR:\n{}", codegen.get_mlir_string()?);
        }

        // JIT invocation can have side effects. Never retry the program on
        // the interpreter after a failure or report a missing entry as success.
        let exit = self.execute_mlir_jit(codegen.module()?)?;
        anyhow::ensure!(exit == 0, "MLIR JIT program exited with status {exit}");
        info!(
            "MLIR JIT execution completed in {:.2}s",
            start.elapsed().as_secs_f64()
        );
        Ok(())
    }

    /// Execute an MLIR module using the JIT engine.
    fn execute_mlir_jit(&self, module: &verum_codegen::verum_mlir::ir::Module<'_>) -> Result<i64> {
        use verum_codegen::mlir::jit::{JitConfig, JitEngine};

        // Create JIT configuration
        let jit_config = JitConfig::new()
            .with_optimization_level(self.session.options().optimization_level as usize)
            .with_verbose(self.session.options().verbose > 0);

        // Create JIT engine
        let engine =
            JitEngine::new(module, jit_config).with_context(|| "Failed to create JIT engine")?;

        // Register stdlib symbols
        engine
            .register_stdlib()
            .with_context(|| "Failed to register stdlib symbols")?;

        // Look up and call main function
        if engine.lookup("main").is_some() {
            info!("  Executing main function via JIT");
            Ok(engine.call_i64("main", &[])?)
        } else if engine.lookup("_start").is_some() {
            info!("  Executing _start function via JIT");
            engine.call_void_safe("_start", ())?;
            Ok(0)
        } else {
            anyhow::bail!("MLIR JIT requires a main or _start entry point in the lowered partition")
        }
    }

    /// Lower the selected entry's GPU partition from the same specialized
    /// bytecode as the host. Never recursively start a second native build.
    pub(super) fn run_mlir_aot(
        &self,
        vbc_module: &verum_vbc::VbcModule,
        target_triple: &str,
    ) -> Result<()> {
        let gpu_target = self.gpu_target(target_triple)?;
        let verbose = self.session.options().verbose > 0;
        let config = MlirConfig::new("gpu_module")
            .with_optimization_level(self.session.options().optimization_level)
            .with_debug_info(verbose)
            .with_verbose(verbose);
        let context = MlirContext::new()?;
        let mut codegen = MlirCodegen::new(&context, config)?;
        codegen.lower_vbc_module(vbc_module, gpu_target)?;
        let stats = codegen
            .gpu_stats()
            .context("Missing GPU lowering statistics")?;
        info!(
            "GPU lowering for {}: {} functions, {} tensor operations, {} kernel launches",
            gpu_target.as_str(),
            stats.functions_lowered,
            stats.tensor_ops,
            stats.kernel_launches
        );

        let passes = codegen.optimize_gpu(gpu_target)?;
        if verbose {
            info!(
                "MLIR after {} GPU phases:\n{}",
                passes.completed_phases.len(),
                codegen.get_mlir_string()?
            );
        }

        let count = passes.binary_ops;
        // Even a verified object table is not a selected device image.
        // Native linking currently consumes only the host object.
        anyhow::bail!(
            "MLIR produced {count} gpu.binary operation(s) for {}, but device object selection and linking into {target_triple} executables are unsupported",
            gpu_target.as_str()
        )
    }
}
