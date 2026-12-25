//! GPU pass pipeline configuration and execution.
//!
//! Manages the sequence of MLIR passes for GPU code generation.
//! This pipeline is separate from the CPU pass pipeline because GPU
//! compilation requires fundamentally different pass stages:
//!
//! ```text
//! Phase 1: Early Optimizations
//!  ├── Canonicalization
//!  └── CSE
//!
//! Phase 2: Tensor-to-Linalg Conversion
//!  └── tensor → linalg (named ops)
//!
//! Phase 3: Linalg Optimizations
//!  ├── Element-wise fusion
//!  ├── Fold unit extent dims
//!  └── Inline scalar operands
//!
//! Phase 4: Linalg → Parallel Loops
//!  └── linalg → scf.parallel
//!
//! Phase 5: GPU Mapping
//!  ├── parallel loops → gpu.launch
//!  ├── GPU kernel outlining
//!  └── GPU launch sink index computations
//!
//! Phase 6: GPU Optimizations
//!  ├── GPU decompose memrefs
//!  ├── GPU eliminate barriers
//!  └── GPU async region (optional)
//!
//! Phase 7: Target-Specific Lowering
//!  ├── Attach target (NVVM / ROCDL / SPIRV)
//!  └── GPU ops → target ops (nvvm / rocdl / spirv)
//!
//! Phase 8: Host Code Lowering
//!  ├── SCF → CF
//!  ├── Host code → LLVM
//!  └── GPU → LLVM (host-side runtime calls)
//!
//! Phase 9: GPU Binary Generation
//!  └── gpu.module → binary (PTX / HSACO / SPIR-V)
//! ```

use crate::mlir::error::{MlirError, Result};
use crate::mlir::vbc_lowering::GpuTarget;

use std::time::Instant;
use verum_common::Text;
use verum_mlir::{
    Context,
    dialect::DialectRegistry,
    ir::{BlockLike, Module, operation::OperationLike},
    pass::PassManager,
    utility::register_all_dialects,
};

/// Configuration for the GPU pass pipeline.
#[derive(Debug, Clone)]
pub struct GpuPassConfig {
    /// GPU target platform.
    pub target: GpuTarget,

    /// Optimization level (0-3).
    pub optimization_level: u8,

    /// Enable async GPU operations.
    pub enable_async: bool,

    /// Enable tensor core utilization (NVIDIA).
    pub enable_tensor_cores: bool,

    /// Enable verbose logging.
    pub verbose: bool,

    /// Enable verification after each pass phase.
    pub verify_after_each_phase: bool,
}

impl Default for GpuPassConfig {
    fn default() -> Self {
        Self {
            target: GpuTarget::Cuda,
            optimization_level: 2,
            enable_async: false,
            enable_tensor_cores: true,
            verbose: false,
            verify_after_each_phase: true,
        }
    }
}

impl GpuPassConfig {
    /// Create config for CUDA target.
    pub fn cuda() -> Self {
        Self::default()
    }

    /// Create config for ROCm target.
    pub fn rocm() -> Self {
        Self {
            target: GpuTarget::Rocm,
            enable_tensor_cores: false,
            ..Default::default()
        }
    }

    /// Create config for Vulkan target.
    pub fn vulkan() -> Self {
        Self {
            target: GpuTarget::Vulkan,
            enable_tensor_cores: false,
            enable_async: false,
            ..Default::default()
        }
    }

    /// Create config for Metal target.
    pub fn metal() -> Self {
        Self {
            target: GpuTarget::Metal,
            enable_tensor_cores: false,
            enable_async: false,
            ..Default::default()
        }
    }

    /// Set optimization level.
    pub fn with_optimization_level(mut self, level: u8) -> Self {
        self.optimization_level = level.min(3);
        self
    }

    /// Set verbose logging.
    pub fn with_verbose(mut self, verbose: bool) -> Self {
        self.verbose = verbose;
        self
    }
}

/// Statistics from the GPU pass pipeline run.
#[derive(Debug, Clone, Default)]
pub struct GpuPipelineStats {
    /// Time for early optimizations (microseconds).
    pub early_opts_time_us: u64,
    /// Time for tensor-to-linalg conversion (microseconds).
    pub tensor_to_linalg_time_us: u64,
    /// Time for linalg optimizations (microseconds).
    pub linalg_opts_time_us: u64,
    /// Time for GPU mapping (microseconds).
    pub gpu_mapping_time_us: u64,
    /// Time for GPU optimizations (microseconds).
    pub gpu_opts_time_us: u64,
    /// Time for target-specific lowering (microseconds).
    pub target_lowering_time_us: u64,
    /// Time for host code lowering (microseconds).
    pub host_lowering_time_us: u64,
    /// Time for GPU binary generation (microseconds).
    pub gpu_binary_time_us: u64,
    /// Total pipeline time (microseconds).
    pub total_time_us: u64,
    /// Number of pass phases completed.
    pub phases_completed: usize,
}

impl GpuPipelineStats {
    /// Get summary string.
    pub fn summary(&self) -> String {
        format!(
            "GPU Pipeline: {}/{} phases, {:.2}ms total \
             (early: {:.2}ms, t2l: {:.2}ms, linalg: {:.2}ms, \
              mapping: {:.2}ms, opts: {:.2}ms, target: {:.2}ms, \
              host: {:.2}ms, binary: {:.2}ms)",
            self.phases_completed,
            9, // total phases
            self.total_time_us as f64 / 1000.0,
            self.early_opts_time_us as f64 / 1000.0,
            self.tensor_to_linalg_time_us as f64 / 1000.0,
            self.linalg_opts_time_us as f64 / 1000.0,
            self.gpu_mapping_time_us as f64 / 1000.0,
            self.gpu_opts_time_us as f64 / 1000.0,
            self.target_lowering_time_us as f64 / 1000.0,
            self.host_lowering_time_us as f64 / 1000.0,
            self.gpu_binary_time_us as f64 / 1000.0,
        )
    }
}

/// Result of running the GPU pass pipeline.
#[derive(Debug, Clone, Default)]
pub struct GpuPipelineResult {
    /// Whether the pipeline completed successfully.
    pub success: bool,
    /// Number of gpu.binary operations with object tables after verification.
    /// The device images still require selection, validation and linking.
    pub binary_ops: usize,
    /// Pass phases that completed.
    pub completed_phases: Vec<Text>,
    /// Statistics.
    pub stats: GpuPipelineStats,
}

/// GPU pass pipeline for Verum MLIR.
///
/// Orchestrates the full GPU compilation pass sequence:
/// VBC MLIR → linalg → scf.parallel → gpu.launch → target binary.
///
/// This pipeline uses MLIR's built-in GPU passes from the pinned LLVM release
/// to perform kernel outlining, target attachment, and binary generation.
pub struct GpuPassPipeline<'c> {
    /// MLIR context.
    context: &'c Context,
    /// Configuration.
    config: GpuPassConfig,
}

impl<'c> GpuPassPipeline<'c> {
    /// Create a new GPU pass pipeline.
    pub fn new(context: &'c Context, config: GpuPassConfig) -> Self {
        Self { context, config }
    }

    /// Whether the configured policy enables NVIDIA tensor-core
    /// utilization (mma.* PTX instructions on Volta+).
    ///
    /// Surfaces `GpuPassConfig.enable_tensor_cores` as a public
    /// read so kernel-level codegen layers can branch on the
    /// stance without re-reading the pipeline config.
    pub fn tensor_cores_enabled(&self) -> bool {
        self.config.enable_tensor_cores
    }

    /// Run the complete GPU pass pipeline on a module.
    ///
    /// Executes all phases in order, verifying the module after each
    /// phase if verification is enabled. Returns statistics about
    /// each phase's timing.
    pub fn run(&self, module: &mut Module<'c>) -> Result<GpuPipelineResult> {
        if module.context() != *self.context {
            return Err(MlirError::verification(
                "MLIR module and pass manager have different contexts",
            ));
        }
        let total_start = Instant::now();
        let mut result = GpuPipelineResult::default();
        let mut stats = GpuPipelineStats::default();

        // Phase 1: Early optimizations (canonicalize, CSE)
        self.run_phase(
            module,
            &mut stats,
            &mut result,
            "early-opts",
            |pm| {
                use verum_mlir::pass::transform;

                pm.add_pass(transform::create_canonicalizer_pass());
                pm.add_pass(transform::create_cse_pass());
            },
            |s, elapsed| s.early_opts_time_us = elapsed,
        )?;

        // Phase 2: Tensor → Linalg conversion
        self.run_phase(
            module,
            &mut stats,
            &mut result,
            "tensor-to-linalg",
            |pm| {
                use verum_mlir::pass::conversion;

                pm.add_pass(conversion::create_tensor_to_linalg());
            },
            |s, elapsed| s.tensor_to_linalg_time_us = elapsed,
        )?;

        // Phase 3: Linalg optimizations
        if self.config.optimization_level >= 1 {
            self.run_phase(
                module,
                &mut stats,
                &mut result,
                "linalg-opts",
                |pm| {
                    use verum_mlir::pass::linalg;

                    pm.add_pass(linalg::create_linalg_elementwise_op_fusion_pass());
                    pm.add_pass(linalg::create_linalg_fold_unit_extent_dims_pass());
                    pm.add_pass(linalg::create_linalg_inline_scalar_operands_pass());
                },
                |s, elapsed| s.linalg_opts_time_us = elapsed,
            )?;
        }

        // Phase 4: Linalg → Parallel Loops
        self.run_phase(
            module,
            &mut stats,
            &mut result,
            "linalg-to-parallel",
            |pm| {
                use verum_mlir::pass::linalg;

                pm.add_pass(linalg::create_convert_linalg_to_parallel_loops_pass());
            },
            |s, elapsed| {
                // Counted in gpu_mapping_time
                s.gpu_mapping_time_us += elapsed;
            },
        )?;

        // Phase 5: GPU mapping (parallel loops → gpu.launch + kernel outlining)
        self.run_phase(
            module,
            &mut stats,
            &mut result,
            "gpu-mapping",
            |pm| {
                use verum_mlir::pass::{conversion, gpu};

                // Mapping annotates scf.parallel. Only the conversion builds
                // gpu.launch regions that can be outlined as device kernels.
                pm.nested_under("func.func")
                    .add_pass(gpu::create_gpu_map_parallel_loops_pass());
                pm.add_pass(conversion::create_parallel_loop_to_gpu());
                pm.add_pass(gpu::create_gpu_launch_sink_index_computations_pass());
                pm.add_pass(gpu::create_gpu_kernel_outlining_pass());
            },
            |s, elapsed| s.gpu_mapping_time_us += elapsed,
        )?;

        // The default registry loads only Verum dialects. Target serialization
        // requires external models installed by mlirRegisterAllDialects. Extend
        // this context only for an actual device module, without eagerly loading
        // the extra dialects. A host function named "gpu.module" is not one.
        let mut current = module.body().first_operation();
        loop {
            let operation = current.ok_or_else(|| {
                MlirError::aot(format!(
                    "No gpu.module after kernel outlining for {}. The input has no offloadable kernel",
                    self.config.target.as_str()
                ))
            })?;
            if operation.name().as_string_ref().as_str() == Ok("gpu.module") {
                break;
            }
            current = operation.next_in_block();
        }
        let registry = DialectRegistry::new();
        register_all_dialects(&registry);
        self.context.append_dialect_registry(&registry);

        // Phase 6: GPU optimizations
        if self.config.optimization_level >= 1 {
            self.run_phase(
                module,
                &mut stats,
                &mut result,
                "gpu-opts",
                |pm| {
                    use verum_mlir::pass::gpu;

                    pm.add_pass(gpu::create_gpu_decompose_memrefs_pass());
                    let functions = pm.nested_under("func.func");
                    functions.add_pass(gpu::create_gpu_eliminate_barriers());

                    if self.config.enable_async {
                        functions.add_pass(gpu::create_gpu_async_region_pass());
                    }
                },
                |s, elapsed| s.gpu_opts_time_us = elapsed,
            )?;
        }

        // Phase 7: Target-specific lowering (attach target + convert ops)
        self.run_phase(
            module,
            &mut stats,
            &mut result,
            "target-lowering",
            |pm| {
                use verum_mlir::pass::{conversion, gpu};

                match self.config.target {
                    GpuTarget::Cuda => {
                        pm.add_pass(gpu::create_gpu_nvvm_attach_target());
                        pm.nested_under("gpu.module")
                            .add_pass(conversion::create_gpu_ops_to_nvvm_ops());
                        // Honour `GpuPassConfig.enable_tensor_cores`:
                        // tensor-core utilization is NVIDIA-specific
                        // (mma.* PTX instructions on Volta+). The
                        // actual mma emission depends on the kernel
                        // being structured for tensor-core use, but
                        // logging the configured stance here lets
                        // downstream observers correlate kernel
                        // performance with the policy without having
                        // to re-read the config. Pre-fix the field
                        // was inert: setting it had zero observable
                        // effect on the pipeline.
                        if self.config.enable_tensor_cores {
                            tracing::debug!(
                                "[gpu-pipeline] tensor-core utilization enabled \
                             for CUDA target (mma.* PTX requires kernel \
                             structured for tensor cores)"
                            );
                        }
                    }
                    GpuTarget::Rocm => {
                        pm.add_pass(gpu::create_gpu_rocdl_attach_target());
                        pm.nested_under("gpu.module")
                            .add_pass(conversion::create_gpu_ops_to_rocdl_ops());
                    }
                    GpuTarget::Vulkan => {
                        pm.add_pass(gpu::create_gpu_spirv_attach_target());
                        pm.add_pass(conversion::create_gpu_to_spirv());
                    }
                    GpuTarget::Metal => {
                        // Metal uses SPIRV as intermediate for now
                        pm.add_pass(gpu::create_gpu_spirv_attach_target());
                        pm.add_pass(conversion::create_gpu_to_spirv());
                    }
                }
            },
            |s, elapsed| s.target_lowering_time_us = elapsed,
        )?;

        // Phase 8: Host code lowering (host-side GPU runtime calls → LLVM)
        self.run_phase(
            module,
            &mut stats,
            &mut result,
            "host-lowering",
            |pm| {
                use verum_mlir::pass::conversion;

                pm.add_pass(conversion::create_scf_to_control_flow());
                // gpu-to-llvm uses the conversion interfaces installed with
                // the device models. lower-host-to-llvm emulates launches
                // on the CPU and must not run on a device compilation path.
                pm.add_pass(conversion::create_gpu_to_llvm());
                pm.add_pass(conversion::create_reconcile_unrealized_casts());
            },
            |s, elapsed| s.host_lowering_time_us = elapsed,
        )?;

        // Phase 9: GPU module → binary (PTX/HSACO/SPIR-V)
        self.run_phase(
            module,
            &mut stats,
            &mut result,
            "gpu-binary",
            |pm| {
                use verum_mlir::pass::gpu;

                pm.add_pass(gpu::create_gpu_module_to_binary_pass());
            },
            |s, elapsed| s.gpu_binary_time_us = elapsed,
        )?;

        // Final verification
        if !module.as_operation().verify() {
            return Err(MlirError::verification(
                "Module verification failed after GPU pass pipeline",
            ));
        }

        stats.total_time_us = total_start.elapsed().as_micros() as u64;

        if self.config.verbose {
            tracing::info!("{}", stats.summary());
        }

        // A verifier also accepts an empty module or host-only IR.
        // Neither fulfills the GPU pipeline's output contract.
        result.binary_ops = crate::mlir::gpu_binary_count(module, self.config.target)?;
        result.success = true;
        result.stats = stats;
        Ok(result)
    }

    /// Run a single phase of the pipeline.
    ///
    /// Creates a fresh PassManager, configures it with the provided closure,
    /// runs it, and records timing. If the phase fails, returns an error
    /// with the phase name for diagnostics.
    fn run_phase(
        &self,
        module: &mut Module<'c>,
        stats: &mut GpuPipelineStats,
        result: &mut GpuPipelineResult,
        phase_name: &str,
        configure: impl FnOnce(&PassManager<'c>),
        record_time: impl FnOnce(&mut GpuPipelineStats, u64),
    ) -> Result<()> {
        if self.config.verbose {
            tracing::info!("GPU pipeline phase: {}", phase_name);
        }

        let pm = PassManager::new(self.context);
        pm.enable_verifier(self.config.verify_after_each_phase);

        configure(&pm);

        let start = Instant::now();
        pm.run(module).map_err(|_| MlirError::PassPipelineError {
            message: Text::from(format!("GPU pass phase '{}' failed", phase_name)),
        })?;
        let elapsed = start.elapsed().as_micros() as u64;

        record_time(stats, elapsed);
        stats.phases_completed += 1;
        result.completed_phases.push(Text::from(phase_name));

        Ok(())
    }

    /// Get the configuration.
    pub fn config(&self) -> &GpuPassConfig {
        &self.config
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gpu_pass_config_default() {
        let config = GpuPassConfig::default();
        assert_eq!(config.target, GpuTarget::Cuda);
        assert_eq!(config.optimization_level, 2);
        assert!(config.enable_tensor_cores);
        assert!(!config.enable_async);
    }

    #[test]
    fn test_gpu_pass_config_cuda() {
        let config = GpuPassConfig::cuda();
        assert_eq!(config.target, GpuTarget::Cuda);
    }

    #[test]
    fn test_gpu_pass_config_rocm() {
        let config = GpuPassConfig::rocm();
        assert_eq!(config.target, GpuTarget::Rocm);
        assert!(!config.enable_tensor_cores);
    }

    #[test]
    fn test_gpu_pass_config_vulkan() {
        let config = GpuPassConfig::vulkan();
        assert_eq!(config.target, GpuTarget::Vulkan);
        assert!(!config.enable_async);
    }

    #[test]
    fn test_gpu_pass_config_metal() {
        let config = GpuPassConfig::metal();
        assert_eq!(config.target, GpuTarget::Metal);
    }

    #[test]
    fn test_gpu_pass_config_builder() {
        let config = GpuPassConfig::cuda()
            .with_optimization_level(3)
            .with_verbose(true);
        assert_eq!(config.optimization_level, 3);
        assert!(config.verbose);
    }

    #[test]
    fn test_gpu_pipeline_stats_summary() {
        let stats = GpuPipelineStats {
            early_opts_time_us: 100,
            tensor_to_linalg_time_us: 200,
            linalg_opts_time_us: 150,
            gpu_mapping_time_us: 300,
            gpu_opts_time_us: 50,
            target_lowering_time_us: 400,
            host_lowering_time_us: 100,
            gpu_binary_time_us: 500,
            total_time_us: 1800,
            phases_completed: 9,
        };
        let summary = stats.summary();
        assert!(summary.contains("GPU Pipeline"));
        assert!(summary.contains("9/9 phases"));
    }

    #[test]
    fn test_gpu_pipeline_result_default() {
        let result = GpuPipelineResult::default();
        assert!(!result.success);
        assert!(result.completed_phases.is_empty());
    }

    #[test]
    fn tensor_cores_default_enabled_for_cuda() {
        // Pin: the documented default keeps tensor-core
        // utilization on for the CUDA target — Volta+ NVIDIA
        // GPUs have hardware tensor cores and the kernel
        // codegen should target them when present. Embedders
        // running on pre-Volta hardware opt out via the config.
        let cfg = GpuPassConfig::default();
        assert!(
            cfg.enable_tensor_cores,
            "default enable_tensor_cores must stay true for CUDA hardware",
        );
    }

    #[test]
    fn tensor_cores_disabled_for_rocm_preset() {
        // Pin: AMD ROCm doesn't have NVIDIA tensor cores; the
        // ROCm preset turns the flag off so downstream codegen
        // doesn't attempt mma.* PTX emission on the wrong
        // architecture.
        let cfg = GpuPassConfig::rocm();
        assert!(
            !cfg.enable_tensor_cores,
            "rocm preset must disable enable_tensor_cores (NVIDIA-only feature)",
        );
    }
}
