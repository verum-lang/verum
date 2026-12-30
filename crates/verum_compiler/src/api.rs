//! Public API for verum_compiler
//!
//! This module provides a clean, well-designed public API for the Verum compiler.
//! It exposes the key compilation functions that can be used by:
//! - VCS test runner (vtest)
//! - CLI tools
//! - IDE integrations (LSP)
//! - Embedding applications
//!
//! # Architecture
//!
//! The compiler is split into two main pipelines:
//!
//! ## Common Pipeline (Source → TypedAST)
//!
//! This is the core of the language implementation, covering:
//! - Lexical analysis and parsing (verum_lexer, verum_fast_parser)
//! - Macro expansion (meta-system)
//! - Type inference and checking (verum_types)
//! - Refinement types verification (SMT via verum_smt)
//! - Contract verification (SMT-based pre/post conditions)
//! - Context system validation (using/provide)
//! - CBGR reference tier analysis (verum_cbgr) - determines reference safety tiers:
//!  - Tier 0: Runtime checked (~15ns overhead)
//!  - Tier 1: Compiler-proven safe (0ns overhead)
//!  - Tier 2: Unsafe (manual proof required)
//!
//! The Common Pipeline produces `TypedAST` which can be verified against
//! the full language specification.
//!
//! ## Backend Pipeline (TypedAST → Execution)
//!
//! Handles tier-specific compilation:
//! - VBC code generation
//! - Monomorphization
//! - Interpreter / JIT / AOT execution
//!
//! # Example
//!
//! ```ignore
//! use verum_compiler::api::{parse, typecheck, run_common_pipeline};
//!
//! // Parse only
//! let ast = parse("fn main() { print(\"hello\"); }")?;
//!
//! // Parse + type check
//! let typed = typecheck("fn main() { let x: Int = 42; }")?;
//!
//! // Full common pipeline with verification
//! let config = CommonPipelineConfig::default();
//! let result = run_common_pipeline(&["main.vr"], &config)?;
//! ```

use std::path::{Path, PathBuf};
use std::time::Duration;

use verum_ast::Module;
use verum_common::{List, Text};
use verum_diagnostics::Diagnostic;

use crate::phases::{
    ExecutionTier, HirModule, PhaseMetrics, VerificationResults, VerifyMode as PhaseVerifyMode,
};

// ============================================================================
// Error Types
// ============================================================================

/// Compilation error type
#[derive(Debug, Clone)]
pub struct CompilationError {
    /// Error kind
    pub kind: CompilationErrorKind,
    /// Human-readable message
    pub message: Text,
    /// Associated diagnostics
    pub diagnostics: List<Diagnostic>,
}

/// Kinds of compilation errors
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilationErrorKind {
    /// Lexer error (invalid tokens)
    LexerError,
    /// Parser error (syntax error)
    ParseError,
    /// Type checking error
    TypeError,
    /// Contract verification error
    VerificationError,
    /// Context system error
    ContextError,
    /// VBC codegen error
    CodegenError,
    /// I/O error (file not found, etc.)
    IoError,
    /// Internal compiler error
    InternalError,
}

impl std::fmt::Display for CompilationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}: {}", self.kind, self.message)?;
        // Include first diagnostic message if available (truncated to
        // 100 *characters*, not bytes — naive `&msg[..100]` panics
        // when byte 100 lands inside a multi-byte UTF-8 char, which
        // happens whenever a user identifier or string literal in
        // the diagnostic message is non-ASCII).
        if let Some(first_diag) = self.diagnostics.first() {
            let msg = first_diag.message();
            let preview = verum_common::text_utf8::truncate_chars(msg, 100);
            if preview.len() < msg.len() {
                write!(f, " - {}...", preview)?;
            } else {
                write!(f, " - {}", msg)?;
            }
        }
        Ok(())
    }
}

impl std::error::Error for CompilationError {}

impl CompilationError {
    /// Create a new compilation error
    pub fn new(kind: CompilationErrorKind, message: impl Into<Text>) -> Self {
        Self {
            kind,
            message: message.into(),
            diagnostics: List::new(),
        }
    }

    /// Create error with diagnostics
    pub fn with_diagnostics(
        kind: CompilationErrorKind,
        message: impl Into<Text>,
        diagnostics: List<Diagnostic>,
    ) -> Self {
        Self {
            kind,
            message: message.into(),
            diagnostics,
        }
    }

    /// Create parse error
    pub fn parse_error(message: impl Into<Text>) -> Self {
        Self::new(CompilationErrorKind::ParseError, message)
    }

    /// Create type error
    pub fn type_error(message: impl Into<Text>) -> Self {
        Self::new(CompilationErrorKind::TypeError, message)
    }

    /// Create internal error
    pub fn internal(message: impl Into<Text>) -> Self {
        Self::new(CompilationErrorKind::InternalError, message)
    }
}

// ============================================================================
// Configuration Types
// ============================================================================

/// Configuration for the common pipeline (Source → TypedAST)
#[derive(Debug, Clone)]
pub struct CommonPipelineConfig {
    /// Maximum independent source-check workers. Defaults to one so embedding
    /// applications can coordinate their own concurrent compilation requests.
    pub source_threads: std::num::NonZeroUsize,
    /// Enable SMT verification of contracts
    pub verify_contracts: bool,
    /// SMT solver timeout in milliseconds
    pub smt_timeout_ms: u64,
    /// Enable refinement type checking
    pub check_refinements: bool,
    /// Enable context system validation
    pub validate_contexts: bool,
    /// Collect detailed metrics
    pub collect_metrics: bool,
    /// Enable macro expansion
    pub expand_macros: bool,
    /// Path to the core stdlib directory. If set, core .vr files are prepended to sources.
    pub core_source_path: Option<PathBuf>,
    /// Enable cubical-type normalization in the unifier (sourced from
    /// `[types] cubical` in `verum.toml`). Default: true.
    pub cubical_enabled: bool,
    /// Enable dependent-type features (Pi, Sigma, dependent match).
    /// Sourced from `[types] dependent`. Default: true.
    pub dependent_enabled: bool,
    /// Enable the context / DI system (sourced from `[context] enabled`).
    /// When false, no context validation runs and `using [...]` clauses
    /// are parsed-and-ignored. Default: true.
    pub context_enabled: bool,
    /// Enable `@derive(...)` expansion (sourced from `[meta] derive`).
    pub derive_enabled: bool,
    /// Enable compile-time function evaluation (`meta fn`, `@const`).
    /// Sourced from `[meta] compile_time_functions`.
    pub compile_time_enabled: bool,
    /// Allow `unsafe { ... }` expressions (sourced from
    /// `[safety] unsafe_allowed`). When false, the safety-gate phase
    /// rejects unsafe blocks with a config-pointing diagnostic.
    pub unsafe_allowed: bool,
    /// Allow `@ffi` / extern function declarations (sourced from
    /// `[safety] ffi`). When false, the safety-gate rejects every
    /// FFI function with a diagnostic pointing at the config key.
    pub ffi_allowed: bool,
    /// Maximum recursion depth for compile-time meta-function
    /// evaluation. Sourced from `[meta] macro_recursion_limit`
    /// in `verum.toml`. Reaches the runtime gate at
    /// `MetaContext::execute_user_meta_fn` (evaluator.rs:2237) via
    /// `MacroExpansionPhase::with_macro_recursion_limit`. Default
    /// 128 — matches the manifest's `default_macro_depth()`.
    pub macro_recursion_limit: u32,
    /// Enable higher-kinded protocol declarations (sourced from
    /// `[types] higher_kinded`). Forwarded to `SemanticAnalysisPhase
    /// ::with_higher_kinded_enabled` and through to the type-checker.
    pub higher_kinded_enabled: bool,
    /// Enable universe-polymorphism (`Type(u)`, `@universe_poly`)
    /// (sourced from `[types] universe_polymorphism`). Default false.
    /// Forwarded via `with_universe_poly_enabled`.
    pub universe_poly_enabled: bool,
    /// Enable coinductive type declarations (`codata` + copatterns)
    /// (sourced from `[types] coinductive`). Forwarded via
    /// `with_coinductive_enabled`.
    pub coinductive_enabled: bool,
    /// Enable quotient types (HIT-based modular equivalence)
    /// (sourced from `[types] quotient`). Forwarded via
    /// `with_quotient_enabled`.
    pub quotient_enabled: bool,
    /// Enable automatic protocol-impl resolution (sourced from
    /// `[types] instance_search`). Forwarded via
    /// `with_instance_search_enabled`.
    pub instance_search_enabled: bool,
    /// Maximum coherence-check depth for instance resolution
    /// (sourced from `[types] coherence_check_depth`). Default 16.
    /// Forwarded via `with_coherence_check_depth`.
    pub coherence_check_depth: u32,
    /// `[protocols].resolution_strategy` — selects how
    /// `ProtocolChecker::find_impl` resolves multi-candidate
    /// matches: `"most_specific"` (default), `"first_declared"`,
    /// or `"error"`. Forwarded via
    /// `with_protocol_resolution_strategy`.
    pub protocol_resolution_strategy: verum_common::Text,
    /// `[protocols].blanket_impls` — when false, blanket impls
    /// (`impl<T> Protocol for T`) are excluded from the
    /// candidate set. Forwarded via `with_protocol_blanket_impls`.
    pub protocol_blanket_impls: bool,
    /// `[protocols].coherence` — selects how strictly orphan-rule
    /// + overlap checks gate `register_impl`:
    /// `"strict"` (default), `"lenient"`, or `"unchecked"`.
    /// Forwarded via `with_protocol_coherence_mode`.
    pub protocol_coherence_mode: verum_common::Text,
    /// `[protocols].higher_kinded_protocols` — when false (the
    /// default), HKT-bearing protocol declarations
    /// (`protocol Functor<F<_>>`) are rejected. Forwarded via
    /// `with_protocol_higher_kinded_protocols`.
    pub protocol_higher_kinded_protocols: bool,
    /// `[protocols].generic_associated_types` — when false (the
    /// default), GAT-bearing protocol declarations (`type
    /// Item<T>` inside a protocol body) are rejected. Forwarded
    /// via `with_protocol_generic_associated_types`.
    pub protocol_generic_associated_types: bool,
    /// Optional shared routing-stats collector. When present, the
    /// contract-verification phase installs it on the underlying
    /// `SmtContext` so every Z3 check records telemetry — making
    /// `verum smt-stats` show real data for callers that go through
    /// `run_common_pipeline` (e.g. the VCS test runner).
    #[cfg(feature = "smt-verification")]
    pub routing_stats: Option<std::sync::Arc<verum_smt::routing_stats::RoutingStats>>,
}

impl Default for CommonPipelineConfig {
    fn default() -> Self {
        Self {
            source_threads: std::num::NonZeroUsize::MIN,
            verify_contracts: true,
            smt_timeout_ms: 5000,
            check_refinements: true,
            validate_contexts: true,
            collect_metrics: true,
            expand_macros: true,
            core_source_path: None,
            cubical_enabled: true,
            dependent_enabled: true,
            context_enabled: true,
            derive_enabled: true,
            compile_time_enabled: true,
            unsafe_allowed: true,
            ffi_allowed: true,
            macro_recursion_limit: 128,
            higher_kinded_enabled: true,
            universe_poly_enabled: false,
            coinductive_enabled: true,
            quotient_enabled: true,
            instance_search_enabled: true,
            coherence_check_depth: 16,
            protocol_resolution_strategy: verum_common::Text::from("most_specific"),
            protocol_blanket_impls: true,
            protocol_coherence_mode: verum_common::Text::from("strict"),
            protocol_higher_kinded_protocols: false,
            protocol_generic_associated_types: false,
            #[cfg(feature = "smt-verification")]
            routing_stats: None,
        }
    }
}

impl CommonPipelineConfig {
    /// Create minimal config (fast, no verification)
    pub fn minimal() -> Self {
        Self {
            source_threads: std::num::NonZeroUsize::MIN,
            verify_contracts: false,
            smt_timeout_ms: 0,
            check_refinements: false,
            validate_contexts: false,
            collect_metrics: false,
            expand_macros: true,
            core_source_path: None,
            cubical_enabled: true,
            dependent_enabled: true,
            context_enabled: true,
            derive_enabled: true,
            compile_time_enabled: true,
            unsafe_allowed: true,
            ffi_allowed: true,
            macro_recursion_limit: 128,
            higher_kinded_enabled: true,
            universe_poly_enabled: false,
            coinductive_enabled: true,
            quotient_enabled: true,
            instance_search_enabled: true,
            coherence_check_depth: 16,
            protocol_resolution_strategy: verum_common::Text::from("most_specific"),
            protocol_blanket_impls: true,
            protocol_coherence_mode: verum_common::Text::from("strict"),
            protocol_higher_kinded_protocols: false,
            protocol_generic_associated_types: false,
            #[cfg(feature = "smt-verification")]
            routing_stats: None,
        }
    }

    /// Create strict config (full verification)
    pub fn strict() -> Self {
        Self {
            source_threads: std::num::NonZeroUsize::MIN,
            verify_contracts: true,
            smt_timeout_ms: 10000,
            check_refinements: true,
            validate_contexts: true,
            collect_metrics: true,
            expand_macros: true,
            core_source_path: None,
            cubical_enabled: true,
            dependent_enabled: true,
            context_enabled: true,
            derive_enabled: true,
            compile_time_enabled: true,
            unsafe_allowed: true,
            ffi_allowed: true,
            macro_recursion_limit: 128,
            higher_kinded_enabled: true,
            universe_poly_enabled: false,
            coinductive_enabled: true,
            quotient_enabled: true,
            instance_search_enabled: true,
            coherence_check_depth: 16,
            protocol_resolution_strategy: verum_common::Text::from("most_specific"),
            protocol_blanket_impls: true,
            protocol_coherence_mode: verum_common::Text::from("strict"),
            protocol_higher_kinded_protocols: false,
            protocol_generic_associated_types: false,
            #[cfg(feature = "smt-verification")]
            routing_stats: None,
        }
    }
}

/// Configuration for the full compiler
#[derive(Debug, Clone)]
pub struct CompilerConfig {
    /// Common pipeline configuration
    pub common: CommonPipelineConfig,
    /// Target execution tier
    pub target_tier: ExecutionTier,
    /// Optimization level (0-3)
    pub optimization_level: u8,
    /// Output type
    pub output_type: OutputType,
    /// Enable debug information
    pub debug_info: bool,
}

impl Default for CompilerConfig {
    fn default() -> Self {
        Self {
            common: CommonPipelineConfig::default(),
            target_tier: ExecutionTier::Interpreter,
            optimization_level: 2,
            output_type: OutputType::Executable,
            debug_info: false,
        }
    }
}

/// Output type for compilation
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutputType {
    /// Standalone executable
    Executable,
    /// Shared library (.so/.dylib/.dll)
    SharedLibrary,
    /// Static library (.a/.lib)
    StaticLibrary,
    /// VBC bytecode module
    VbcModule,
    /// Object file (.o)
    ObjectFile,
}

// ============================================================================
// Result Types
// ============================================================================

/// Result of running the common pipeline
#[derive(Debug, Clone)]
pub struct CommonPipelineResult {
    /// Typed AST modules (HIR)
    pub typed_modules: List<HirModule>,
    /// Target-selected AST modules after checked compile-time materialization.
    pub ast_modules: List<Module>,
    /// Lexical owner and source path retained for each selected AST file.
    pub source_owners: verum_common::Map<verum_ast::FileId, (Text, Text)>,
    /// Diagnostics (errors and warnings)
    pub diagnostics: List<Diagnostic>,
    /// Contract verification results
    pub verification_results: VerificationResults,
    /// Pipeline metrics
    pub metrics: PipelineMetrics,
    /// Whether the pipeline completed successfully
    pub success: bool,
}

impl CommonPipelineResult {
    /// Check if there are any errors
    pub fn has_errors(&self) -> bool {
        self.diagnostics
            .iter()
            .any(|d| d.severity() == verum_diagnostics::Severity::Error)
    }

    /// Get error count
    pub fn error_count(&self) -> usize {
        self.diagnostics
            .iter()
            .filter(|d| d.severity() == verum_diagnostics::Severity::Error)
            .count()
    }

    /// Get warning count
    pub fn warning_count(&self) -> usize {
        self.diagnostics
            .iter()
            .filter(|d| d.severity() == verum_diagnostics::Severity::Warning)
            .count()
    }
}

/// Pipeline execution metrics
#[derive(Debug, Clone, Default)]
pub struct PipelineMetrics {
    /// Total pipeline duration
    pub total_duration: Duration,
    /// Per-phase metrics
    pub phase_metrics: List<PhaseMetrics>,
    /// Number of modules processed
    pub modules_processed: usize,
    /// Number of functions processed
    pub functions_processed: usize,
    /// Number of types processed
    pub types_processed: usize,
}

/// Result of full compilation
#[derive(Debug, Clone)]
pub struct CompilationResult {
    /// Common pipeline result
    pub common: CommonPipelineResult,
    /// VBC modules (if generated)
    pub vbc_modules: Option<List<crate::phases::VbcModuleData>>,
    /// Output artifacts
    pub artifacts: Option<CompilationArtifacts>,
}

/// Compilation output artifacts
#[derive(Debug, Clone)]
pub struct CompilationArtifacts {
    /// Path to main output file
    pub output_path: Option<std::path::PathBuf>,
    /// Additional generated files
    pub additional_files: List<std::path::PathBuf>,
}

// ============================================================================
// Source File Types
// ============================================================================

/// Source file for compilation
#[derive(Debug, Clone)]
pub struct SourceFile {
    /// File path (can be virtual for in-memory sources)
    pub path: Text,
    /// Source content
    pub content: Text,
}

impl SourceFile {
    /// Create from path and content
    pub fn new(path: impl Into<Text>, content: impl Into<Text>) -> Self {
        Self {
            path: path.into(),
            content: content.into(),
        }
    }

    /// Create from string (virtual file)
    pub fn from_string(content: impl Into<Text>) -> Self {
        Self {
            path: Text::from("<string>"),
            content: content.into(),
        }
    }

    /// Load from file path
    pub fn load(path: impl AsRef<Path>) -> Result<Self, std::io::Error> {
        let path = path.as_ref();
        let content = std::fs::read_to_string(path)?;
        Ok(Self {
            path: Text::from(path.display().to_string()),
            content: Text::from(content),
        })
    }
}

impl From<&str> for SourceFile {
    fn from(content: &str) -> Self {
        Self::from_string(content)
    }
}

impl From<String> for SourceFile {
    fn from(content: String) -> Self {
        Self::from_string(content)
    }
}

// ============================================================================
// Public API Functions
// ============================================================================

/// Parse source code into AST.
///
/// This is Phase 1 of the compilation pipeline.
///
/// # Arguments
///
/// * `source` - Source code to parse
///
/// # Returns
///
/// Parsed AST module or parse error
///
/// # Example
///
/// ```ignore
/// let ast = verum_compiler::api::parse("fn main() { print(\"hello\"); }")?;
/// ```
pub fn parse(source: &str) -> Result<Module, CompilationError> {
    use verum_ast::FileId;
    use verum_fast_parser::VerumParser;
    use verum_lexer::Lexer;

    let file_id = FileId::new(0); // Virtual file
    let lexer = Lexer::new(source, file_id);
    let parser = VerumParser::new();

    parser
        .parse_module(lexer, file_id)
        .map_err(|e| CompilationError::parse_error(format!("Parse error: {:?}", e)))
}

/// Parse and type check source code.
///
/// This runs Phases 1-4 of the compilation pipeline:
/// - Phase 1: Lexical parsing
/// - Phase 2: Meta registry (minimal)
/// - Phase 3: Macro expansion
/// - Phase 4: Semantic analysis (type checking)
///
/// # Arguments
///
/// * `source` - Source code to compile
///
/// # Returns
///
/// Typed AST (HIR) module or compilation error
///
/// # Example
///
/// ```ignore
/// let typed = verum_compiler::api::typecheck("fn main() { let x: Int = 42; }")?;
/// ```
pub fn typecheck(source: &str) -> Result<HirModule, CompilationError> {
    let config = CommonPipelineConfig::minimal();
    let source_file = SourceFile::from_string(source);
    let result = run_common_pipeline(&[source_file], &config)?;

    if result.has_errors() {
        return Err(CompilationError::with_diagnostics(
            CompilationErrorKind::TypeError,
            "Type checking failed",
            result.diagnostics,
        ));
    }

    result
        .typed_modules
        .first()
        .cloned()
        .ok_or_else(|| CompilationError::internal("No typed module produced"))
}

/// Run the common pipeline (Source → TypedAST).
///
/// This runs Phases 1-4b of the compilation pipeline:
/// - Phase 1: Lexical parsing
/// - Phase 2: Meta registry
/// - Phase 3: Macro expansion
/// - Phase 3a: Contract verification (if enabled)
/// - Phase 4: Semantic analysis (type inference, refinements)
/// - Phase 4b: Context validation (if enabled)
///
/// The common pipeline is the core of the language implementation and should
/// be fully verified against the language specification.
///
/// # Arguments
///
/// * `sources` - Source files to compile
/// * `config` - Pipeline configuration
///
/// # Returns
///
/// Common pipeline result containing typed AST and diagnostics
///
/// # Example
///
/// ```ignore
/// let config = CommonPipelineConfig::default();
/// let result = run_common_pipeline(&[SourceFile::load("main.vr")?], &config)?;
///
/// if result.has_errors() {
///  for diag in &result.diagnostics {
///  eprintln!("{}", diag);
///  }
/// }
/// ```
pub fn run_common_pipeline(
    sources: &[SourceFile],
    config: &CommonPipelineConfig,
) -> Result<CommonPipelineResult, CompilationError> {
    use crate::phases::*;
    use std::time::Instant;
    use verum_fast_parser::VerumParser;
    use verum_lexer::Lexer;

    let start = Instant::now();
    let user_source_count = sources.len();

    // Load core stdlib sources if configured
    let mut all_sources: Vec<SourceFile> = Vec::new();
    if let Some(ref core_path) = config.core_source_path {
        match crate::core_source::CoreSource::local(core_path) {
            Ok(core_src) => {
                let loaded = core_src.load_all_source_files();
                tracing::debug!("Loaded {} core source files", loaded.len());
                all_sources = loaded;
            }
            Err(e) => {
                tracing::warn!("Failed to load core sources from {:?}: {}", core_path, e);
            }
        }
    }
    all_sources.extend(sources.iter().cloned());
    let all_sources = std::sync::Arc::<[SourceFile]>::from(all_sources);
    let sources = all_sources.as_ref();

    let mut all_diagnostics: List<Diagnostic> = List::new();
    let mut phase_metrics: List<PhaseMetrics> = List::new();

    // Phase context.
    //

    // `verify_mode` is enabled when EITHER `verify_contracts` (SMT
    // proof of `requires` / `ensures` clauses) or `check_refinements`
    // (refinement-type predicate verification) is set. The two flags
    // historically described overlapping but conceptually-distinct
    // checks; in the current architecture both flow through the same
    // SMT-backed verification phase, so they're now treated as
    // siblings on the same gate. Pre-fix `check_refinements` was an
    // inert config field — set in three preset constructors but never
    // read, making the documented "Enable refinement type checking"
    // contract a no-op when `verify_contracts` happened to be false.
    let context = PhaseContext {
        profile: LanguageProfile::Application,
        target_tier: ExecutionTier::Interpreter,
        verify_mode: if config.verify_contracts || config.check_refinements {
            PhaseVerifyMode::Proof
        } else {
            PhaseVerifyMode::None
        },
        opt_level: OptimizationLevel::O0,
    };

    // Phase 1: Lexical Parsing (directly from content, not files)
    let parse_start = Instant::now();
    let mut ast_modules: List<Module> = List::new();
    let parser = VerumParser::new();

    let core_source_count = sources.len() - user_source_count;
    for (i, source) in sources.iter().enumerate() {
        let file_id = verum_ast::FileId::new(i as u32);
        let is_core_source = i < core_source_count;
        let lexer = Lexer::new(source.content.as_str(), file_id);

        match parser.parse_module(lexer, file_id) {
            Ok(module) => {
                tracing::debug!(
                    "Successfully parsed {} ({} items)",
                    source.path,
                    module.items.len()
                );
                ast_modules.push(module);
            }
            Err(errors) => {
                if is_core_source {
                    // Core/stdlib parse errors are non-fatal — log and skip the module
                    tracing::debug!(
                        "Skipping core module {} ({} parse errors)",
                        source.path,
                        errors.len()
                    );
                } else {
                    // User source parse errors are fatal
                    for error in errors {
                        let diag = verum_diagnostics::DiagnosticBuilder::new(
                            verum_diagnostics::Severity::Error,
                        )
                        .message(format!("Parse error in {}: {}", source.path, error))
                        .build();
                        all_diagnostics.push(diag);
                    }
                }
            }
        }
    }

    // If we have errors and no successful modules, fail
    if !all_diagnostics.is_empty() && ast_modules.is_empty() {
        return Err(CompilationError::with_diagnostics(
            CompilationErrorKind::ParseError,
            "Parsing failed",
            all_diagnostics,
        ));
    }

    let parse_duration = parse_start.elapsed();
    phase_metrics.push(
        PhaseMetrics::new("Lexical Parsing")
            .with_duration(parse_duration)
            .with_items_processed(ast_modules.len()),
    );

    // Preserve file ownership across the phase API, including headerless files.
    let mut source_root = sources.first().and_then(|source| Path::new(source.path.as_str()).parent())
        .unwrap_or_else(|| Path::new("")).to_path_buf();
    for source in sources {
        while !Path::new(source.path.as_str()).starts_with(&source_root) && source_root.pop() {}
    }
    let mut source_owners = verum_common::Map::new();
    for module in &ast_modules {
        let source = &sources[module.file_id.raw() as usize];
        let path = Path::new(source.path.as_str());
        let owner = if source.path.as_str().starts_with('<') {
            crate::owned_source_semantics::declared_owner(module, "cog")
        } else {
            let derived = verum_modules::ModulePath::for_source_file(&source_root, "cog", path);
            let parent = derived.parent().map(|parent| parent.to_string()).unwrap_or_else(|| "cog".into());
            crate::module_utils::source_file_module_path(&parent, path, module).into()
        };
        source_owners.insert(module.file_id, (owner, source.path.clone()));
    }
    // Every staged phase receives the same selected source identities.
    let selected = semantic_analysis::SemanticAnalysisPhase::new()
        .with_source_owners(source_owners.clone()).select_owned_sources(&ast_modules)
        .map_err(|error| CompilationError::type_error(error.to_string()))?;
    ast_modules = selected.into_iter().map(|(_, _, module)| module).collect();

    if config.expand_macros {
        for module in &mut ast_modules {
            crate::derives::expand_source_derives(&mut module.items, config.derive_enabled)
                .map_err(|error| CompilationError::type_error(error.to_string()))?;
        }
    }

    // Phase 2: Meta Registry (if macros enabled)
    let mut registered_handlers = None;
    let mut current_data = PhaseData::AstModules(ast_modules.clone());

    if config.expand_macros {
        let mut meta_phase = meta_registry_phase::MetaRegistryPhase::new()
            .with_source_owners(source_owners.clone());
        let meta_input = PhaseInput {
            data: current_data.clone(),
            context: context.clone(),
        };

        let meta_output = meta_phase.execute_and_register(meta_input).map_err(|diags| {
            CompilationError::with_diagnostics(
                CompilationErrorKind::InternalError,
                "Meta registry failed",
                diags,
            )
        })?;

        all_diagnostics.extend(meta_output.warnings.clone());
        phase_metrics.push(meta_output.metrics.clone());
        current_data = meta_output.data;
        registered_handlers = Some(meta_phase.into_registries());
    }

    // Phase 3: Macro Expansion
    if let Some((meta, literals)) = registered_handlers {
        let expansion_phase = macro_expansion::MacroExpansionPhase::with_registries(
            crate::derives::DeriveRegistry::new(), meta, literals,
        )
            .with_syntax_sources(crate::meta::SyntaxSources::Common(all_sources.clone()))
            .with_source_owners(source_owners.clone())
            .with_derive_enabled(config.derive_enabled)
            .with_compile_time_enabled(config.compile_time_enabled)
            .with_macro_recursion_limit(config.macro_recursion_limit);
        let expansion_input = PhaseInput {
            data: current_data.clone(),
            context: context.clone(),
        };

        let expansion_output = expansion_phase.execute(expansion_input).map_err(|diags| {
            CompilationError::with_diagnostics(
                CompilationErrorKind::InternalError,
                "Macro expansion failed",
                diags,
            )
        })?;

        all_diagnostics.extend(expansion_output.warnings.clone());
        phase_metrics.push(expansion_output.metrics.clone());
        current_data = expansion_output.data;
    }

    // Phase 3a: Contract Verification (if enabled)
    #[allow(unused_mut)]
    let mut verification_results = VerificationResults::default();

    // Run the contract-verification phase when EITHER flag is on —
    // see the `verify_mode` rationale in the PhaseContext setup
    // above for why these two flags are sibling gates.
    #[cfg(feature = "smt-verification")]
    if config.verify_contracts || config.check_refinements {
        // Forward `CommonPipelineConfig.smt_timeout_ms` to the
        // contract-verification phase so the documented session-
        // level SMT budget actually constrains every Z3 check
        // during contract / refinement verification. Without this
        // wiring the field was inert: the phase always defaulted
        // to its own 30 000 ms cap regardless of caller intent.
        let phase_config = contract_verification::VerificationConfig {
            timeout_ms: config.smt_timeout_ms,
            ..contract_verification::VerificationConfig::default()
        };
        let mut contract_phase =
            contract_verification::ContractVerificationPhase::with_config(phase_config);
        if let Some(stats) = config.routing_stats.clone() {
            contract_phase = contract_phase.with_routing_stats(stats);
        }
        let contract_input = PhaseInput {
            data: current_data.clone(),
            context: context.clone(),
        };

        let contract_output = contract_phase.execute(contract_input).map_err(|diags| {
            CompilationError::with_diagnostics(
                CompilationErrorKind::VerificationError,
                "Contract verification failed",
                diags,
            )
        })?;

        all_diagnostics.extend(contract_output.warnings.clone());
        phase_metrics.push(contract_output.metrics.clone());

        // Extract verification results
        if let PhaseData::AstModulesWithContracts {
            modules,
            verification_results: vr,
        } = contract_output.data
        {
            current_data = PhaseData::AstModules(modules);
            verification_results = vr;
        } else {
            current_data = contract_output.data;
        }
    }

    // Phase 3b: Safety Gate
    // Pre-typecheck AST walker that rejects language constructs
    // disabled by the current [safety] feature set. Runs before
    // semantic analysis so type-checking errors aren't compounded
    // onto gate errors.
    {
        let modules = match &current_data {
            PhaseData::AstModules(ms) => Some(ms),
            PhaseData::AstModulesWithContracts { modules, .. } => Some(modules),
            _ => None,
        };
        if let Some(modules) = modules {
            let slice: Vec<_> = modules.iter().cloned().collect();
            let policy = crate::phases::safety_gate::SafetyPolicy {
                unsafe_allowed: config.unsafe_allowed,
                ffi: config.ffi_allowed,
                ffi_boundary: verum_common::Text::from("strict"),
                capability_required: false,
                mls_level: verum_common::Text::from("public"),
                forbid_stdlib_extern: false,
            };
            let gate_diags = crate::phases::safety_gate::check_safety(&slice, policy);
            if !gate_diags.is_empty() {
                return Err(CompilationError::with_diagnostics(
                    CompilationErrorKind::TypeError,
                    "Safety gate rejected disallowed language constructs",
                    gate_diags,
                ));
            }
        }
    }

    // Phase 4: Semantic Analysis (Type Checking)
    // Every selected body is checked, including explicitly supplied core sources.
    // All [types] flags forward through CommonPipelineConfig — closes the
    // inert-defense gap where six builders
    // (with_higher_kinded_enabled / with_universe_poly_enabled /
    //  with_coinductive_enabled / with_quotient_enabled /
    //  with_instance_search_enabled / with_coherence_check_depth)
    // existed on SemanticAnalysisPhase but had no production caller.
    let semantic_phase = if config.core_source_path.is_some() {
        semantic_analysis::SemanticAnalysisPhase::new()
            .with_user_module_count(user_source_count)
            .with_cubical_enabled(config.cubical_enabled)
            .with_dependent_enabled(config.dependent_enabled)
            .with_higher_kinded_enabled(config.higher_kinded_enabled)
            .with_universe_poly_enabled(config.universe_poly_enabled)
            .with_coinductive_enabled(config.coinductive_enabled)
            .with_quotient_enabled(config.quotient_enabled)
            .with_instance_search_enabled(config.instance_search_enabled)
            .with_coherence_check_depth(config.coherence_check_depth)
            .with_protocol_resolution_strategy(config.protocol_resolution_strategy.clone())
            .with_protocol_blanket_impls(config.protocol_blanket_impls)
            .with_protocol_coherence_mode(config.protocol_coherence_mode.clone())
            .with_protocol_higher_kinded_protocols(config.protocol_higher_kinded_protocols)
            .with_protocol_generic_associated_types(config.protocol_generic_associated_types)
    } else {
        semantic_analysis::SemanticAnalysisPhase::new()
            .with_cubical_enabled(config.cubical_enabled)
            .with_dependent_enabled(config.dependent_enabled)
            .with_higher_kinded_enabled(config.higher_kinded_enabled)
            .with_universe_poly_enabled(config.universe_poly_enabled)
            .with_coinductive_enabled(config.coinductive_enabled)
            .with_quotient_enabled(config.quotient_enabled)
            .with_instance_search_enabled(config.instance_search_enabled)
            .with_coherence_check_depth(config.coherence_check_depth)
            .with_protocol_resolution_strategy(config.protocol_resolution_strategy.clone())
            .with_protocol_blanket_impls(config.protocol_blanket_impls)
            .with_protocol_coherence_mode(config.protocol_coherence_mode.clone())
            .with_protocol_higher_kinded_protocols(config.protocol_higher_kinded_protocols)
            .with_protocol_generic_associated_types(config.protocol_generic_associated_types)
    };
    let semantic_phase = semantic_phase.with_source_owners(source_owners.clone())
        .with_source_threads(config.source_threads);
    let semantic_input = PhaseInput {
        data: current_data,
        context: context.clone(),
    };

    let semantic_output = semantic_phase.execute(semantic_input).map_err(|diags| {
        CompilationError::with_diagnostics(
            CompilationErrorKind::TypeError,
            "Type checking failed",
            diags,
        )
    })?;

    all_diagnostics.extend(semantic_output.warnings.clone());
    phase_metrics.push(semantic_output.metrics.clone());

    // Semantic admission returns precisely the target-selected original ASTs.
    // Only these bodies may subsequently be replaced by compile-time values.
    ast_modules = match &semantic_output.data {
        PhaseData::AstModules(modules) | PhaseData::AstModulesWithContracts { modules, .. } => modules.clone(),
        _ => return Err(CompilationError::internal("Semantic admission did not retain checked source ASTs")),
    };
    let typed_modules = match semantic_output.data {
        PhaseData::Hir(modules) => modules,
        PhaseData::AstModules(modules) | PhaseData::AstModulesWithContracts { modules, .. } => {
            // Fallback: convert AST to minimal HIR
            modules
                .iter()
                .map(|m| HirModule {
                    name: Text::from(format!("module_{}", m.file_id.raw())),
                    items: List::new(),
                    ffi_boundaries: List::new(),
                    #[cfg(feature = "smt-verification")]
                    verified_contracts: List::new(),
                    context_requirements: List::new(),
                })
                .collect()
        }
        _ => return Err(CompilationError::internal("Unexpected semantic output")),
    };

    // Original staged bodies have passed semantic checking before replacement.
    {
        let modules = &mut ast_modules;
        let mut meta = crate::meta::MetaContext::new();
        meta.syntax_sources = Some(crate::meta::SyntaxSources::Common(all_sources.clone()));
        let mut lowering = crate::meta::const_lowering::ConstLowering::new(meta);
        let owners: List<Text> = modules.iter().map(|module| {
            source_owners.get(&module.file_id).map(|(owner, _)| owner.clone())
                .ok_or_else(|| CompilationError::internal("Checked source lost its lexical owner"))
        }).collect::<Result<_, _>>()?;
        let lower_result = (|| {
            for (owner, module) in owners.iter().zip(modules.iter()) { lowering.register(owner, module)?; }
            for (owner, module) in owners.iter().zip(modules.iter_mut()) { lowering.lower(owner, module)?; }
            Ok::<(), crate::meta::const_lowering::ConstLoweringError>(())
        })();
        lower_result.map_err(|error| {
            let location = sources.get(error.span.file_id.raw() as usize).and_then(|source| {
                verum_common::span::SourceFile::new(error.span.file_id, source.path.to_string(), source.content.to_string())
                    .span_to_line_col(error.span)
            }).unwrap_or_else(|| verum_common::LineColSpan::new(
                format!("<file:{}>", error.span.file_id.raw()), 1, error.span.start as usize, error.span.end as usize,
            ));
            let diagnostic = verum_diagnostics::DiagnosticBuilder::error()
                .message(error.to_string())
                .span(location)
                .build();
            CompilationError::with_diagnostics(
                CompilationErrorKind::InternalError,
                format!("compile-time value materialization failed: {error}"),
                List::from(vec![diagnostic]),
            )
        })?;
    }

    // Phase 4b: Context Validation (if enabled)
    // Both `validate_contexts` (per-invocation override) and
    // `context_enabled` (from `[context] enabled` in `verum.toml`)
    // must be on. Disabling either skips the phase entirely.
    if config.validate_contexts && config.context_enabled {
        let context_phase = context_validation::ContextValidationPhase::new();
        let context_input = PhaseInput {
            data: PhaseData::Hir(typed_modules.clone()),
            context: context.clone(),
        };

        match context_phase.execute(context_input) {
            Ok(output) => {
                all_diagnostics.extend(output.warnings);
                phase_metrics.push(output.metrics);
            }
            Err(diags) => {
                // Context validation errors are warnings, not fatal
                all_diagnostics.extend(diags);
            }
        }
    }

    let total_duration = start.elapsed();

    // `collect_metrics` was previously inert — the per-phase
    // `phase_metrics.push(...)` calls always ran and were always
    // returned to the caller, so toggling the flag had no effect.
    // Honour it here at the result-assembly boundary: when the
    // caller has opted out (`minimal()` preset, scripted CI,
    // hot-path benches), strip the per-phase detail and the
    // aggregate function/type counts from the returned metrics.
    // The phases themselves still execute — we can't skip them —
    // but the cost of walking typed modules to count items and
    // shipping the per-phase list is paid only when asked.
    let metrics = if config.collect_metrics {
        PipelineMetrics {
            total_duration,
            phase_metrics,
            modules_processed: ast_modules.len(),
            functions_processed: typed_modules
                .iter()
                .map(|m| {
                    m.items
                        .iter()
                        .filter(|item| matches!(item.kind, HirItemKind::Function(_)))
                        .count()
                })
                .sum(),
            types_processed: typed_modules
                .iter()
                .map(|m| {
                    m.items
                        .iter()
                        .filter(|item| {
                            matches!(item.kind, HirItemKind::Type(_) | HirItemKind::Protocol(_))
                        })
                        .count()
                })
                .sum(),
        }
    } else {
        PipelineMetrics {
            total_duration,
            phase_metrics: List::new(),
            modules_processed: ast_modules.len(),
            functions_processed: 0,
            types_processed: 0,
        }
    };

    let has_errors = all_diagnostics
        .iter()
        .any(|d| d.severity() == verum_diagnostics::Severity::Error);

    Ok(CommonPipelineResult {
        typed_modules,
        ast_modules,
        source_owners,
        diagnostics: all_diagnostics,
        verification_results,
        metrics,
        success: !has_errors,
    })
}

/// Compile source code to VBC bytecode.
///
/// This runs Phases 1-5 of the compilation pipeline:
/// - Phases 1-4b: Common pipeline
/// - Phase 5: VBC code generation
///
/// # Arguments
///
/// * `source` - Source code to compile
///
/// # Returns
///
/// VBC module or compilation error
///
/// # Example
///
/// ```ignore
/// let vbc = verum_compiler::api::compile_to_vbc("fn main() { print(42); }")?;
/// ```
pub fn compile_to_vbc(source: &str) -> Result<verum_vbc::VbcModule, CompilationError> {
    let config = CommonPipelineConfig::minimal();
    let source_file = SourceFile::from_string(source);
    let result = run_common_pipeline(&[source_file], &config)?;

    if result.has_errors() {
        return Err(CompilationError::with_diagnostics(
            CompilationErrorKind::TypeError,
            "Compilation failed",
            result.diagnostics,
        ));
    }

    // Get AST module for VBC codegen
    let ast_module = result
        .ast_modules
        .first()
        .ok_or_else(|| CompilationError::internal("No AST module produced"))?;

    // Run VBC codegen
    use verum_vbc::codegen::VbcCodegen;

    let mut codegen = VbcCodegen::new();
    codegen.compile_module(ast_module).map_err(|e| {
        CompilationError::new(
            CompilationErrorKind::CodegenError,
            format!("VBC codegen error: {}", e),
        )
    })
}

/// Compile a Verum **script** to a self-contained, runnable VBC module WITH the
/// embedded standard library linked — the compiler behind the `core.script`
/// engine. Unlike [`compile_to_vbc`] (a minimal, stdlib-free compile used by the
/// integration harness), this links the embedded stdlib archive so scripts can
/// use `List` / `Map` / collections and their combinators (`map`, `fold`,
/// `filter`, `sum`, …).
///
/// It uses `single_module::compile_module_with_stdlib` — the single source of
/// truth for stdlib-aware codegen that the test runner and `verum run` use. The
/// linker pulls in only the archive symbols the script references; process-wide
/// caches (archive decode + symbol graph) make repeat compiles cheap.
///
/// NOTE: this path runs parse → stdlib-linked codegen; it does not run macro
/// expansion, so `@`-macros in scripts are not expanded (the common scripting
/// surface — values, control flow, stdlib methods — needs none).
pub fn compile_script_to_vbc(source: &str) -> Result<verum_vbc::VbcModule, CompilationError> {
    use crate::pipeline::CompilationPipeline;
    use crate::{CompilerOptions, Session};

    // Route the script through the FULL pipeline frontend — including
    // `phase_type_check`'s stdlib type setup + inference — then codegen, but
    // without executing it. This is what gives scripts the same type inference
    // `verum run` programs get: array-literal-as-`List`, closure parameter /
    // deref inference (`|acc, x| acc + *x`), and generic stdlib construction
    // (`Map.new()`). `new_interpreter` selects NormalBuild + the embedded
    // `LazyEmbedded` stdlib metadata that `phase_type_check` consumes.
    let options = CompilerOptions {
        input: std::path::PathBuf::from("<script>"),
        // Script MODE, not just script entry: the engine's sources are
        // top-level statements (REPL cells, embedded eval) with no
        // shebang to autodetect — without this flag they parse in
        // module mode and every statement is "expected item".
        // Script-mode parsing is a superset (plain items still parse),
        // so shebang'd and module-shaped sources are unaffected.
        script_mode: true,
        ..Default::default()
    };
    // The private session records the same image for cache publication.
    // End its ownership before extracting the module for the scripting hook.
    let vbc = {
        let mut session = Session::new(options);
        let mut pipeline = CompilationPipeline::new_interpreter(&mut session);
        pipeline.compile_string_to_vbc(source).map_err(|e| {
            CompilationError::new(
                CompilationErrorKind::CodegenError,
                format!("script compilation failed: {e}"),
            )
        })?
    };
    Ok(std::sync::Arc::unwrap_or_clone(vbc))
}

static SCRIPTING_HOOK_INIT: std::sync::Once = std::sync::Once::new();

/// Install the process-wide source→VBC compiler hook that backs the embedded
/// scripting engine (`core.script`), so a host program can compile and run
/// Verum scripts at runtime via `script_engine_eval`.
///
/// `verum_vbc`'s scripting engine lives *below* this crate and so cannot call
/// the compiler directly; this inverts that dependency by installing
/// [`compile_script_to_vbc`] as the engine's compiler.  Idempotent — the interpret
/// entry points call it unconditionally before running user code, and only
/// the first call installs the hook.
pub fn ensure_scripting_compiler_installed() {
    SCRIPTING_HOOK_INIT.call_once(|| {
        verum_vbc::interpreter::install_compiler_hook(std::sync::Arc::new(|src: &str| {
            compile_script_to_vbc(src).map_err(|e| e.to_string())
        }));
    });
}

/// Run full compilation pipeline.
///
/// This runs all phases from source to final output:
/// - Phases 1-4b: Common pipeline
/// - Phase 5: VBC code generation
/// - Phase 6: Monomorphization (see `phases/vbc_mono.rs`)
/// - Phase 7: Execution/compilation (tier-dependent)
///
/// # Arguments
///
/// * `sources` - Source files to compile
/// * `config` - Compiler configuration
///
/// # Returns
///
/// Full compilation result including artifacts
///
/// # Example
///
/// ```ignore
/// let config = CompilerConfig {
///  target_tier: ExecutionTier::Aot,
///  ..Default::default()
/// };
/// let result = compile(&[SourceFile::load("main.vr")?], &config)?;
/// ```
pub fn compile(
    sources: &[SourceFile],
    config: &CompilerConfig,
) -> Result<CompilationResult, CompilationError> {
    // Run common pipeline
    let common_result = run_common_pipeline(sources, &config.common)?;

    if common_result.has_errors() {
        return Ok(CompilationResult {
            common: common_result,
            vbc_modules: None,
            artifacts: None,
        });
    }

    // Run VBC backend pipeline: TypedAST → VBC bytecode
    use crate::phases::VbcTierStats;
    use verum_vbc::codegen::VbcCodegen;

    // Log the requested target tier + output type so callers
    // and telemetry have a record of what was asked, even when
    // the higher-tier codegen (AOT / object files / shared libs)
    // is not yet realised in `compile()` itself. Closes the
    // inert-defense pattern around `target_tier` and
    // `output_type` at the API-entry layer: previously these
    // fields were passed in but their values disappeared
    // without trace. The actual AOT lowering runs via
    // `pipeline.rs::lower_vbc_to_llvm` at a higher integration
    // layer; the `compile()` API entry-point is the
    // VBC-bytecode-only fast path.
    tracing::debug!(
        "compile() invoked: target_tier={:?}, output_type={:?}, opt_level={}, debug_info={}",
        config.target_tier,
        config.output_type,
        config.optimization_level,
        config.debug_info
    );
    if !matches!(config.output_type, OutputType::VbcModule) {
        tracing::warn!(
            "compile() returns VBC modules only; output_type={:?} requires additional \
             lowering through `CompilationPipeline::run_native_compilation` \
             (use pipeline.rs entry-point for AOT artifacts)",
            config.output_type
        );
    }

    let mut vbc_modules = List::new();
    let mut codegen_errors = List::new();

    // Forward `CompilerConfig.debug_info` and `optimization_level`
    // to VBC codegen so the documented session-level toggles
    // actually shape the emitted bytecode. Closes the inert-
    // defense pattern: prior to wiring, both fields were held
    // on `CompilerConfig` for show — `compile()` always called
    // `VbcCodegen::new()` which used the codegen's own defaults
    // (`debug_info: false`, `optimization_level: 0`) regardless
    // of caller intent.
    let codegen_config_template = verum_vbc::codegen::CodegenConfig {
        debug_info: config.debug_info,
        optimization_level: config.optimization_level,
        ..verum_vbc::codegen::CodegenConfig::default()
    };

    for (idx, ast_module) in common_result.ast_modules.iter().enumerate() {
        let mut module_config = codegen_config_template.clone();
        // Per-module name keeps diagnostics and emitted
        // artifacts distinguishable when multiple modules are
        // compiled in one batch. The AST `Module` itself doesn't
        // carry a path (only a `file_id`), so the index is
        // used as a stable disambiguator.
        module_config.module_name = format!("module_{}", idx);
        let mut codegen = VbcCodegen::with_config(module_config);
        match codegen.compile_module(ast_module) {
            Ok(vbc_module) => {
                vbc_modules.push(crate::phases::VbcModuleData {
                    module: vbc_module,
                    tier_stats: VbcTierStats::default(),
                });
            }
            Err(e) => {
                codegen_errors.push(
                    verum_diagnostics::DiagnosticBuilder::error()
                        .message(format!("VBC codegen error: {}", e))
                        .build(),
                );
            }
        }
    }

    if !codegen_errors.is_empty() {
        // Return result with errors but no VBC modules
        let mut result_common = common_result;
        result_common.diagnostics.extend(codegen_errors);
        return Ok(CompilationResult {
            common: result_common,
            vbc_modules: None,
            artifacts: None,
        });
    }

    let has_modules = !vbc_modules.is_empty();

    Ok(CompilationResult {
        common: common_result,
        vbc_modules: if has_modules { Some(vbc_modules) } else { None },
        artifacts: None,
    })
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_simple() {
        let result = parse("fn main() {}");
        assert!(result.is_ok());
    }

    #[test]
    fn test_parse_error() {
        let result = parse("fn main( {}");
        assert!(result.is_err());
    }

    #[test]
    fn test_source_file_from_string() {
        let sf = SourceFile::from_string("let x = 42;");
        assert_eq!(sf.path.as_str(), "<string>");
        assert_eq!(sf.content.as_str(), "let x = 42;");
    }

    #[test]
    fn test_common_pipeline_config_default() {
        let config = CommonPipelineConfig::default();
        assert!(config.verify_contracts);
        assert!(config.expand_macros);
    }

    #[test]
    fn test_common_pipeline_config_minimal() {
        let config = CommonPipelineConfig::minimal();
        assert!(!config.verify_contracts);
        assert!(config.expand_macros);
    }

    #[test]
    fn test_compilation_error_display() {
        let err = CompilationError::parse_error("unexpected token");
        assert!(err.to_string().contains("ParseError"));
    }

    #[test]
    fn test_common_pipeline_config_minimal_disables_metrics() {
        // Pin the contract: minimal() opts out of detailed metrics.
        // Pre-fix this assertion held vacuously (the flag was set
        // but never read); the field-to-result wiring at the end of
        // run_common_pipeline now actually honours it.
        let config = CommonPipelineConfig::minimal();
        assert!(!config.collect_metrics);
    }

    #[test]
    fn test_common_pipeline_config_default_enables_metrics() {
        let config = CommonPipelineConfig::default();
        assert!(config.collect_metrics);
    }

    #[test]
    fn test_common_pipeline_config_strict_enables_metrics() {
        let config = CommonPipelineConfig::strict();
        assert!(config.collect_metrics);
    }
}
