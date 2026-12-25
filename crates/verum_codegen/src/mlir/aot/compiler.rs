//! AOT compiler implementation.
//!
//! Compiles lowered MLIR modules to verified LLVM artifacts.

use crate::mlir::context::MlirContext;
use crate::mlir::error::Result;

use std::path::Path;
use verum_common::Text;
use verum_mlir::ir::Module;

/// AOT compilation configuration.
#[derive(Debug, Clone)]
pub struct AotConfig {
    /// Target triple (e.g., "x86_64-unknown-linux-gnu").
    pub target_triple: Option<Text>,

    /// CPU model (e.g., "generic", "native").
    pub cpu: Text,

    /// CPU features (e.g., "+avx2,+fma").
    pub features: Text,

    /// LLVM IR and machine optimization level. Zero preserves translated IR.
    /// Levels 1–3 run the corresponding LLVM default pipeline before emission.
    pub optimization_level: usize,

    /// Request link-time optimization. Rejected during single-module emission.
    pub enable_lto: bool,

    /// Enable PIC (Position Independent Code).
    pub enable_pic: bool,

    /// Request debug metadata synthesis. Supply source locations during lowering instead.
    pub debug_info: bool,

    /// Output format.
    pub output_format: OutputFormat,

    /// Verbose output.
    pub verbose: bool,
}

/// Output format for AOT compilation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutputFormat {
    /// Object file (.o).
    Object,

    /// LLVM IR (.ll).
    LlvmIr,

    /// LLVM bitcode (.bc).
    LlvmBitcode,

    /// Assembly (.s).
    Assembly,
}

impl Default for AotConfig {
    fn default() -> Self {
        Self {
            target_triple: None,
            cpu: Text::from("generic"),
            features: Text::new(),
            optimization_level: 2,
            enable_lto: false,
            enable_pic: true,
            debug_info: false,
            output_format: OutputFormat::Object,
            verbose: false,
        }
    }
}

impl AotConfig {
    /// Create a new AOT configuration.
    pub fn new() -> Self {
        Self::default()
    }

    /// Set target triple.
    pub fn with_target_triple(mut self, triple: impl Into<Text>) -> Self {
        self.target_triple = Some(triple.into());
        self
    }

    /// Set CPU model.
    pub fn with_cpu(mut self, cpu: impl Into<Text>) -> Self {
        self.cpu = cpu.into();
        self
    }

    /// Set CPU features.
    pub fn with_features(mut self, features: impl Into<Text>) -> Self {
        self.features = features.into();
        self
    }

    /// Set optimization level.
    pub fn with_optimization_level(mut self, level: usize) -> Self {
        self.optimization_level = level;
        self
    }

    /// Enable LTO.
    pub fn with_lto(mut self, enable: bool) -> Self {
        self.enable_lto = enable;
        self
    }

    /// Enable PIC.
    pub fn with_pic(mut self, enable: bool) -> Self {
        self.enable_pic = enable;
        self
    }

    /// Enable debug info.
    pub fn with_debug_info(mut self, enable: bool) -> Self {
        self.debug_info = enable;
        self
    }

    /// Set output format.
    pub fn with_output_format(mut self, format: OutputFormat) -> Self {
        self.output_format = format;
        self
    }

    /// Enable verbose output.
    pub fn with_verbose(mut self, verbose: bool) -> Self {
        self.verbose = verbose;
        self
    }

    /// Optimize LLVM IR and machine code at O3 without a link step.
    pub fn release() -> Self {
        Self {
            optimization_level: 3,
            debug_info: false,
            ..Default::default()
        }
    }

    /// Disable IR and machine optimizations while preserving existing debug metadata.
    pub fn debug() -> Self {
        Self {
            optimization_level: 0,
            ..Default::default()
        }
    }
}

/// AOT compiler for Verum MLIR.
pub struct AotCompiler<'c> {
    /// Configuration.
    config: AotConfig,

    mlir_ctx: &'c MlirContext,
}

impl<'c> AotCompiler<'c> {
    /// Compile modules owned by this MLIR context.
    pub fn new(mlir_ctx: &'c MlirContext, config: AotConfig) -> Self {
        Self { config, mlir_ctx }
    }

    /// Compile a lowered module to a native object.
    pub fn compile_to_object(
        &self,
        module: &Module<'c>,
        output_path: &Path,
    ) -> Result<CompilationResult> {
        super::emit::compile(
            self.mlir_ctx,
            &self.config,
            module,
            output_path,
            OutputFormat::Object,
        )
    }

    /// Compile a lowered module to textual LLVM IR.
    pub fn compile_to_llvm_ir(
        &self,
        module: &Module<'c>,
        output_path: &Path,
    ) -> Result<CompilationResult> {
        super::emit::compile(
            self.mlir_ctx,
            &self.config,
            module,
            output_path,
            OutputFormat::LlvmIr,
        )
    }

    /// Compile a lowered module to native assembly.
    pub fn compile_to_assembly(
        &self,
        module: &Module<'c>,
        output_path: &Path,
    ) -> Result<CompilationResult> {
        super::emit::compile(
            self.mlir_ctx,
            &self.config,
            module,
            output_path,
            OutputFormat::Assembly,
        )
    }

    /// Compile a lowered module to LLVM bitcode.
    pub fn compile_to_bitcode(
        &self,
        module: &Module<'c>,
        output_path: &Path,
    ) -> Result<CompilationResult> {
        super::emit::compile(
            self.mlir_ctx,
            &self.config,
            module,
            output_path,
            OutputFormat::LlvmBitcode,
        )
    }

    /// Compile based on configuration.
    pub fn compile(&self, module: &Module<'c>, output_path: &Path) -> Result<CompilationResult> {
        super::emit::compile(
            self.mlir_ctx,
            &self.config,
            module,
            output_path,
            self.config.output_format,
        )
    }

    /// Get configuration.
    pub fn config(&self) -> &AotConfig {
        &self.config
    }
}

/// Result of AOT compilation.
#[derive(Debug)]
pub struct CompilationResult {
    /// Output file path.
    pub output_path: std::path::PathBuf,

    /// Output format.
    pub format: OutputFormat,

    /// Whether compilation was successful.
    pub success: bool,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_aot_config_default() {
        let config = AotConfig::default();
        assert_eq!(config.optimization_level, 2);
        assert!(!config.enable_lto);
        assert!(config.enable_pic);
        assert!(!config.debug_info);
    }

    #[test]
    fn test_aot_config_release() {
        let config = AotConfig::release();
        assert_eq!(config.optimization_level, 3);
        assert!(!config.enable_lto);
        assert!(!config.debug_info);
    }

    #[test]
    fn test_aot_config_debug() {
        let config = AotConfig::debug();
        assert_eq!(config.optimization_level, 0);
        assert!(!config.debug_info);
    }

    #[test]
    fn test_aot_config_builder() {
        let config = AotConfig::new()
            .with_target_triple("x86_64-unknown-linux-gnu")
            .with_cpu("native")
            .with_optimization_level(3)
            .with_lto(true);

        assert_eq!(
            config.target_triple.as_ref().unwrap().as_str(),
            "x86_64-unknown-linux-gnu"
        );
        assert_eq!(config.cpu.as_str(), "native");
        assert_eq!(config.optimization_level, 3);
        assert!(config.enable_lto);
    }
}
