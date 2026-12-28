//! MLIR context and codegen infrastructure.
//!
//! Provides the main entry points for MLIR-based code generation:
//! - `MlirContext`: Wrapper around melior Context with dialect registration
//! - `MlirCodegen`: High-level codegen interface (VBC → MLIR for GPU path)
//! - `MlirConfig`: Configuration options

use crate::mlir::error::{MlirError, OptionExt, Result};
use crate::mlir::passes::{
    GpuPassConfig, GpuPassPipeline, GpuPipelineResult, PassConfig, PassPipeline,
};
use crate::mlir::vbc_lowering::{
    ExportAbi, GpuLoweringConfig, GpuLoweringStats, GpuTarget, VbcToMlirGpuLowering,
};

use verum_common::{List, Text};
use verum_mlir::{
    Context,
    dialect::DialectRegistry,
    ir::operation::OperationLike,
    ir::{BlockLike, Location, Module, Type},
    utility::{register_all_llvm_translations, register_used_dialects},
};
use verum_types::TypeRegistry;
use verum_vbc::module::VbcModule;

use indexmap::IndexMap;

/// Configuration for MLIR codegen.
#[derive(Debug, Clone)]
pub struct MlirConfig {
    /// Module name for the generated MLIR module.
    pub module_name: Text,

    /// Enable CBGR optimization pass.
    pub enable_cbgr_optimization: bool,

    /// Enable context monomorphization.
    pub enable_context_mono: bool,

    /// Enable standard MLIR optimizations (CSE, canonicalize, etc.).
    pub enable_standard_opts: bool,

    /// Optimization level (0-3).
    pub optimization_level: u8,

    /// Enable debug information generation.
    pub debug_info: bool,

    /// Enable verbose output for debugging.
    pub verbose: bool,

    /// Target triple for cross-compilation (None = native).
    pub target_triple: Option<Text>,

    /// Shared library paths for JIT symbol resolution.
    pub shared_library_paths: List<Text>,
}

impl Default for MlirConfig {
    fn default() -> Self {
        Self {
            module_name: Text::from("verum_module"),
            enable_cbgr_optimization: true,
            enable_context_mono: true,
            enable_standard_opts: true,
            optimization_level: 2,
            debug_info: false,
            verbose: false,
            target_triple: None,
            shared_library_paths: List::new(),
        }
    }
}

impl MlirConfig {
    /// Create a new configuration with the given module name.
    pub fn new(module_name: impl Into<Text>) -> Self {
        Self {
            module_name: module_name.into(),
            ..Default::default()
        }
    }

    /// Set optimization level.
    pub fn with_optimization_level(mut self, level: u8) -> Self {
        self.optimization_level = level.min(3);
        self
    }

    /// Enable or disable CBGR optimization.
    pub fn with_cbgr_optimization(mut self, enable: bool) -> Self {
        self.enable_cbgr_optimization = enable;
        self
    }

    /// Enable or disable context monomorphization.
    pub fn with_context_mono(mut self, enable: bool) -> Self {
        self.enable_context_mono = enable;
        self
    }

    /// Enable or disable debug info.
    pub fn with_debug_info(mut self, enable: bool) -> Self {
        self.debug_info = enable;
        self
    }

    /// Enable verbose output.
    pub fn with_verbose(mut self, verbose: bool) -> Self {
        self.verbose = verbose;
        self
    }

    /// Set target triple for cross-compilation.
    pub fn with_target_triple(mut self, triple: impl Into<Text>) -> Self {
        self.target_triple = Some(triple.into());
        self
    }

    /// Add shared library path for JIT.
    pub fn with_shared_library(mut self, path: impl Into<Text>) -> Self {
        self.shared_library_paths.push(path.into());
        self
    }

    /// Project this MLIR codegen config into a `jit::JitConfig` for callers
    /// that bridge an MLIR module into the JIT engine. Forwards the fields
    /// the JIT engine actually consumes:
    /// `optimization_level` (clamped to 0..=3), `verbose`,
    /// `enable_debug_info` (from `debug_info`), and the
    /// `shared_library_paths` registered via `with_shared_library` /
    /// the field directly.
    ///
    /// Closes the inert-defense gap around `MlirConfig.shared_library_paths`:
    /// the field had a builder but no consumer in the AOT codegen path
    /// (which is GPU-targeted and runs through `optimize_gpu` /
    /// `gpu_binaries`, neither of which load runtime libraries).
    /// Until a caller invokes this projection, the paths sit on the config
    /// inert; once invoked, they reach `engine::JitConfig` and propagate to
    /// `ExecutionEngine` symbol resolution at line ~646 of jit/engine.rs.
    pub fn to_jit_config(&self) -> crate::mlir::jit::JitConfig {
        crate::mlir::jit::JitConfig {
            optimization_level: (self.optimization_level as usize).min(3),
            enable_object_cache: true,
            shared_library_paths: self
                .shared_library_paths
                .iter()
                .map(|p| p.to_string())
                .collect(),
            verbose: self.verbose,
            enable_debug_info: self.debug_info,
            max_cache_size: 1024,
            enable_multithreading: true,
            object_dump_dir: None,
        }
    }
}

/// MLIR context wrapper with Verum dialect support.
pub struct MlirContext {
    /// Underlying melior context.
    context: Context,
}

impl MlirContext {
    /// Create a new MLIR context with all required dialects.
    ///
    /// This properly registers all dialects (including arith, func, scf, etc.)
    /// to enable type inference in MLIR operations.
    pub fn new() -> Result<Self> {
        let context = Context::new();

        // Create a dialect registry and register only the dialects Verum
        // actually targets. The explicit list lets link-time DCE drop
        // unused dialects (OpenMP, SparseTensor, Async, Shape, Quant,
        // PDL/IRDL, EmitC, …) — see `register_used_dialects` docstring.
        let registry = DialectRegistry::new();
        register_used_dialects(&registry);
        context.append_dialect_registry(&registry);

        // Now load all available dialects
        context.load_all_available_dialects();

        // Register LLVM translations for JIT compilation
        register_all_llvm_translations(&context);

        Ok(Self { context })
    }

    /// Get a reference to the underlying melior context.
    pub fn context(&self) -> &Context {
        &self.context
    }

    /// Create an unknown location.
    pub fn unknown_location(&self) -> Location<'_> {
        Location::unknown(&self.context)
    }

    /// Create a file location.
    pub fn file_location(&self, filename: &str, line: u32, column: u32) -> Location<'_> {
        Location::new(&self.context, filename, line as usize, column as usize)
    }

    /// Parse an MLIR type from string.
    pub fn parse_type(&self, type_str: &str) -> Result<Type<'_>> {
        Type::parse(&self.context, type_str)
            .ok_or_else(|| MlirError::type_translation(type_str, "failed to parse type"))
    }

    /// Get integer type with given bit width.
    pub fn integer_type(&self, bits: u32) -> Type<'_> {
        verum_mlir::ir::r#type::IntegerType::new(&self.context, bits).into()
    }

    /// Get index type.
    pub fn index_type(&self) -> Type<'_> {
        Type::index(&self.context)
    }

    /// Get f32 type.
    pub fn f32_type(&self) -> Type<'_> {
        Type::float32(&self.context)
    }

    /// Get f64 type.
    pub fn f64_type(&self) -> Type<'_> {
        Type::float64(&self.context)
    }
}

impl Default for MlirContext {
    fn default() -> Self {
        Self::new().expect("Failed to create MLIR context")
    }
}

/// Symbol table entry for tracking defined values.
#[derive(Debug, Clone)]
pub struct SymbolEntry {
    /// The MLIR value.
    pub value_index: usize,

    /// The Verum type (as string for now).
    pub verum_type: Text,

    /// Whether this is mutable.
    pub is_mutable: bool,
}

/// The verified IR and all state derived from that specific lowering.
/// The module owns its operations and borrows only the MLIR context.
struct LoweredModule<'ctx> {
    module: Module<'ctx>,
    config: GpuLoweringConfig,
    stats: GpuLoweringStats,
    optimized: bool,
}

impl LoweredModule<'_> {
    fn verify(&self) -> Result<()> {
        if self.stats.functions_lowered != 0 && self.module.body().first_operation().is_none() {
            return Err(MlirError::verification(format!(
                "Empty MLIR module after lowering {} GPU function(s) for {}",
                self.stats.functions_lowered,
                self.config.target.as_str()
            )));
        }
        if !self.module.as_operation().verify() {
            return Err(MlirError::verification("Module verification failed"));
        }
        Ok(())
    }
}

/// Main MLIR code generator for GPU path.
///
/// This provides the GPU compilation path:
/// VBC → MLIR → GPU binaries (CUDA/ROCm/Vulkan/Metal)
pub struct MlirCodegen<'ctx> {
    /// Configuration.
    config: MlirConfig,

    /// MLIR context.
    mlir_ctx: &'ctx MlirContext,

    /// Absent until successful lowering, or after a failed transformation.
    lowered: Option<LoweredModule<'ctx>>,

    /// Symbol table for variables.
    symbols: IndexMap<Text, SymbolEntry>,

    /// Function registry.
    functions: IndexMap<Text, FunctionEntry>,

    /// Type registry from verum_types (optional).
    type_registry: Option<TypeRegistry>,
}

/// Entry for a registered function.
#[derive(Debug, Clone)]
pub struct FunctionEntry {
    /// Function name.
    pub name: Text,

    /// Parameter types.
    pub param_types: List<Text>,

    /// Return type.
    pub return_type: Text,

    /// Whether this is async.
    pub is_async: bool,

    /// Context requirements.
    pub contexts: List<Text>,
}

impl<'ctx> MlirCodegen<'ctx> {
    /// Create a new MLIR codegen instance.
    pub fn new(mlir_ctx: &'ctx MlirContext, config: MlirConfig) -> Result<Self> {
        if !config.shared_library_paths.is_empty() {
            tracing::debug!(
                "MlirConfig.shared_library_paths has {} entries — these reach \
                 ExecutionEngine symbol resolution only via `to_jit_config()`. \
                 The AOT GPU path (optimize_gpu / gpu_binaries) does not \
                 load runtime libraries, so paths are ignored here.",
                config.shared_library_paths.len()
            );
        }

        // Phase-not-realised tracing for `MlirConfig.target_triple`
        // (Option<Text>, default None). The field has a builder
        // (`with_target_triple` at line 116) but no production
        // consumer reads it — neither the GPU pass pipeline
        // (optimize_gpu) nor the JIT/AOT lowering paths consult
        // the manifest's triple at this layer. Cross-target GPU
        // compilation is driven by the `target` enum on
        // GpuPassConfig (passes/gpu_pipeline.rs), not this Text
        // field. Surface a debug trace when it's set so embedders
        // writing `[codegen.mlir] target_triple = "nvptx64-..."`
        // see the value was observed but not threaded through.
        if let Some(ref triple) = config.target_triple {
            tracing::debug!(
                "MlirConfig.target_triple = {:?} — field is stored on the \
                 module config but no production reader consults it; the \
                 active GPU target selection lives on GpuPassConfig.target \
                 (cuda/rocm/vulkan/metal). Forward-looking knob for a \
                 future MLIR-target-attribute integration.",
                triple
            );
        }

        Ok(Self {
            config,
            mlir_ctx,
            lowered: None,
            symbols: IndexMap::new(),
            functions: IndexMap::new(),
            type_registry: None,
        })
    }

    /// Set type registry for type inference during codegen.
    pub fn set_type_registry(&mut self, registry: TypeRegistry) {
        self.type_registry = Some(registry);
    }

    /// Lower a VBC module to MLIR (GPU compilation path).
    ///
    /// This is the primary method for GPU code generation:
    /// AST → VBC → MLIR → GPU binaries.
    ///
    /// # Arguments
    ///
    /// * `vbc_module` - The VBC bytecode module to lower
    /// * `gpu_target` - The GPU target platform (CUDA, ROCm, Vulkan, Metal)
    ///
    /// # Example
    ///
    /// ```ignore
    /// use verum_codegen::mlir::{MlirCodegen, MlirConfig, GpuTarget};
    ///
    /// let config = MlirConfig::default();
    /// let mut codegen = MlirCodegen::new(&mlir_ctx, config)?;
    ///
    /// // Lower VBC to MLIR for GPU
    /// codegen.lower_vbc_module(&vbc_module, GpuTarget::Cuda)?;
    ///
    /// // Run GPU-specific optimization passes
    /// codegen.optimize()?;
    /// ```
    pub fn lower_vbc_module(
        &mut self,
        vbc_module: &VbcModule,
        gpu_target: GpuTarget,
    ) -> Result<()> {
        self.lower_partition(vbc_module, gpu_target, ExportAbi::Native)
    }

    /// Translate a VBC partition for checked scalar host calls. Only this
    /// route requests C interfaces from MLIR's function conversion pass.
    #[cfg(feature = "jit")]
    pub fn into_jit_module(
        mut self,
        vbc_module: &VbcModule,
        gpu_target: GpuTarget,
    ) -> Result<Module<'ctx>> {
        self.lower_partition(vbc_module, gpu_target, ExportAbi::PackedHost)?;
        self.validate_gpu_partition(gpu_target)?;
        self.optimize()?;
        self.into_module()
    }

    fn lower_partition(
        &mut self,
        vbc_module: &VbcModule,
        gpu_target: GpuTarget,
        abi: ExportAbi,
    ) -> Result<()> {
        // A failed retry must never expose a previous program or its statistics.
        self.lowered = None;
        let config = GpuLoweringConfig {
            opt_level: self.config.optimization_level.min(3),
            debug_info: self.config.debug_info,
            ..GpuLoweringConfig::for_target(gpu_target)
        };
        let mut lowering = VbcToMlirGpuLowering::new(self.mlir_ctx.context(), config.clone());
        let module = lowering
            .lower_module_with_abi(vbc_module, abi)
            .map_err(|error| {
                MlirError::lowering(
                    None,
                    format!("VBC → MLIR for {} failed: {error}", gpu_target.as_str()),
                )
            })?;
        let lowered = LoweredModule {
            module,
            config,
            stats: lowering.stats().clone(),
            optimized: false,
        };
        lowered.verify()?;
        self.lowered = Some(lowered);
        Ok(())
    }

    fn lowered(&self) -> Result<&LoweredModule<'ctx>> {
        self.lowered
            .as_ref()
            .or_internal("No successfully lowered MLIR module")
    }

    // MLIR mutates the module in place. A failed pass can leave it partially
    // transformed, so restore ownership only after verifying the result.
    fn transform<T>(
        &mut self,
        run: impl FnOnce(&mut LoweredModule<'ctx>) -> Result<T>,
    ) -> Result<T> {
        let mut lowered = self
            .lowered
            .take()
            .or_internal("No successfully lowered MLIR module")?;
        let result = run(&mut lowered)?;
        lowered.verify()?;
        self.lowered = Some(lowered);
        Ok(result)
    }

    /// Run optimization passes.
    pub fn optimize(&mut self) -> Result<()> {
        if self.lowered()?.optimized {
            return Ok(());
        }

        let pass_config = PassConfig {
            enable_cbgr_elimination: self.config.enable_cbgr_optimization,
            enable_context_mono: self.config.enable_context_mono,
            enable_refinement_propagation: true,
            enable_standard_opts: self.config.enable_standard_opts,
            enable_early_opts: true,
            enable_late_opts: self.config.optimization_level >= 2,
            optimization_level: self.config.optimization_level,
            cbgr_aggressive: false,
            verbose: self.config.verbose,
            debug_ir_printing: false,
            verify_after_each_pass: true,
        };

        let pipeline = PassPipeline::new(self.mlir_ctx.context(), pass_config);
        self.transform(|lowered| {
            pipeline.run(&mut lowered.module)?;
            lowered.optimized = true;
            Ok(())
        })
    }

    /// Require a complete, non-empty device partition before JIT or AOT execution.
    pub fn validate_gpu_partition(&self, gpu_target: GpuTarget) -> Result<()> {
        let lowered = self.lowered()?;
        let config = &lowered.config;
        if config.target != gpu_target {
            return Err(MlirError::aot(format!(
                "GPU target mismatch: lowered for {}, requested {}",
                config.target.as_str(),
                gpu_target.as_str()
            )));
        }
        // An empty GPU partition is legal for CPU-only VBC, but cannot
        // satisfy an explicit request for GPU code generation.
        if lowered.stats.functions_lowered == 0 {
            return Err(MlirError::aot(format!(
                "No GPU functions in the VBC partition for {}. Check @device(gpu) annotations and entry-point reachability",
                gpu_target.as_str()
            )));
        }
        if lowered.stats.unhandled_gpu_extended != 0 || lowered.stats.skipped_cpu_ops != 0 {
            return Err(MlirError::aot(format!(
                "Incomplete GPU lowering for {}: {} unhandled GPU instructions, {} skipped instructions inside GPU functions",
                gpu_target.as_str(),
                lowered.stats.unhandled_gpu_extended,
                lowered.stats.skipped_cpu_ops
            )));
        }
        Ok(())
    }

    /// Run GPU passes for the target selected during lowering.
    pub fn optimize_gpu(&mut self, gpu_target: GpuTarget) -> Result<GpuPipelineResult> {
        self.validate_gpu_partition(gpu_target)?;
        let config = &self.lowered()?.config;
        let gpu_config = GpuPassConfig {
            target: config.target,
            optimization_level: config.opt_level,
            enable_async: false,
            enable_tensor_cores: config.enable_tensor_cores,
            verbose: self.config.verbose,
            verify_after_each_phase: true,
        };

        let pipeline = GpuPassPipeline::new(self.mlir_ctx.context(), gpu_config);
        self.transform(|lowered| {
            // A native trap is not an error report from a device launch.
            // Reject before outlining until launchers can propagate the fault.
            if let Some((name, pc, reg)) = &lowered.stats.first_divisor_trap {
                return Err(MlirError::aot(format!(
                    "GPU function '{name}' at pc {pc}: {} has no device fault channel for integer divisor r{reg} that may be zero",
                    gpu_target.as_str()
                )));
            }
            pipeline.run(&mut lowered.module)
        })
    }

    /// Verify the MLIR module.
    pub fn verify(&self) -> Result<()> {
        self.lowered()?.verify()
    }

    /// Get the MLIR module as a string.
    pub fn get_mlir_string(&self) -> Result<Text> {
        Ok(Text::from(format!("{}", self.module()?.as_operation())))
    }

    /// Get GPU lowering statistics.
    pub fn gpu_stats(&self) -> Option<&GpuLoweringStats> {
        self.lowered.as_ref().map(|lowered| &lowered.stats)
    }

    /// Get a reference to the module.
    pub fn module(&self) -> Result<&Module<'ctx>> {
        Ok(&self.lowered()?.module)
    }

    /// Take ownership of the module (consumes the codegen).
    pub fn into_module(self) -> Result<Module<'ctx>> {
        Ok(self
            .lowered
            .or_internal("No successfully lowered MLIR module")?
            .module)
    }

    /// Get configuration.
    pub fn config(&self) -> &MlirConfig {
        &self.config
    }

    /// Get the MLIR context.
    pub fn mlir_context(&self) -> &'ctx MlirContext {
        self.mlir_ctx
    }

    /// Define a symbol.
    pub fn define_symbol(&mut self, name: Text, entry: SymbolEntry) {
        self.symbols.insert(name, entry);
    }

    /// Look up a symbol.
    pub fn lookup_symbol(&self, name: &str) -> Option<&SymbolEntry> {
        self.symbols.get(name)
    }

    /// Register a function.
    pub fn register_function(&mut self, entry: FunctionEntry) {
        self.functions.insert(entry.name.clone(), entry);
    }

    /// Look up a function.
    pub fn lookup_function(&self, name: &str) -> Option<&FunctionEntry> {
        self.functions.get(name)
    }
}

/// Builder for MlirCodegen with fluent API.
pub struct MlirCodegenBuilder {
    config: MlirConfig,
}

impl MlirCodegenBuilder {
    /// Create a new builder with default configuration.
    pub fn new() -> Self {
        Self {
            config: MlirConfig::default(),
        }
    }

    /// Set module name.
    pub fn module_name(mut self, name: impl Into<Text>) -> Self {
        self.config.module_name = name.into();
        self
    }

    /// Set optimization level.
    pub fn optimization_level(mut self, level: u8) -> Self {
        self.config.optimization_level = level.min(3);
        self
    }

    /// Enable CBGR optimization.
    pub fn cbgr_optimization(mut self, enable: bool) -> Self {
        self.config.enable_cbgr_optimization = enable;
        self
    }

    /// Enable context monomorphization.
    pub fn context_mono(mut self, enable: bool) -> Self {
        self.config.enable_context_mono = enable;
        self
    }

    /// Enable debug info.
    pub fn debug_info(mut self, enable: bool) -> Self {
        self.config.debug_info = enable;
        self
    }

    /// Enable verbose output.
    pub fn verbose(mut self, verbose: bool) -> Self {
        self.config.verbose = verbose;
        self
    }

    /// Build the codegen instance.
    pub fn build(self, mlir_ctx: &MlirContext) -> Result<MlirCodegen<'_>> {
        MlirCodegen::new(mlir_ctx, self.config)
    }
}

impl Default for MlirCodegenBuilder {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mlir_context_creation() {
        // Dialect registration is unconditional in `new` —
        // `append_dialect_registry` followed by
        // `load_all_available_dialects` — so what there is to check here is
        // that construction reports success. The assertion this replaces,
        // `assert!(ctx.dialects_loaded)`, read a field the constructor set to
        // a literal `true` and could never fail (T0132).
        assert!(MlirContext::new().is_ok());
    }

    #[test]
    fn test_config_builder() {
        let config = MlirConfig::new("test_module")
            .with_optimization_level(3)
            .with_cbgr_optimization(true)
            .with_debug_info(true);

        assert_eq!(config.module_name.as_str(), "test_module");
        assert_eq!(config.optimization_level, 3);
        assert!(config.enable_cbgr_optimization);
        assert!(config.debug_info);
    }

    #[test]
    fn to_jit_config_forwards_shared_library_paths() {
        let config = MlirConfig::new("m")
            .with_optimization_level(2)
            .with_debug_info(true)
            .with_verbose(true)
            .with_shared_library("/opt/lib/foo.so")
            .with_shared_library("/opt/lib/bar.so");

        let jit = config.to_jit_config();
        assert_eq!(jit.optimization_level, 2);
        assert!(jit.verbose);
        assert!(jit.enable_debug_info);
        assert_eq!(jit.shared_library_paths.len(), 2);
        assert_eq!(jit.shared_library_paths[0], "/opt/lib/foo.so");
        assert_eq!(jit.shared_library_paths[1], "/opt/lib/bar.so");
    }

    #[test]
    fn to_jit_config_clamps_optimization_level() {
        let mut config = MlirConfig::new("m");
        config.optimization_level = 9;
        let jit = config.to_jit_config();
        assert_eq!(jit.optimization_level, 3);
    }

    #[test]
    fn to_jit_config_empty_when_no_paths_added() {
        let jit = MlirConfig::new("m").to_jit_config();
        assert!(jit.shared_library_paths.is_empty());
    }
}
