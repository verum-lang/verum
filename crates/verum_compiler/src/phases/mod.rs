//! Compilation Pipeline Phases
//!
//! This module implements all phases of the Verum compilation pipeline
//! Multi-pass compilation phases: parsing, meta registry, macro expansion,
//!
//! ## VBC-First Pipeline (Target Architecture)
//!
//! ### Common Pipeline (Source → TypedAST)
//!
//! - **Phase 1**: Lexical Analysis & Parsing
//! - **Phase 2**: Meta Registry & AST Registration
//! - **Phase 3**: Macro Expansion & Literal Processing
//! - **Phase 3a**: Contract Verification (SMT-based)
//! - **Phase 4**: Semantic Analysis (Type Inference, CBGR Tier Analysis)
//! - **Phase 4b**: Context System Validation
//!
//! ### Backend Pipeline (TypedAST → Execution)
//!
//! - **Phase 5**: VBC Code Generation (TypedAST → VBC bytecode)
//! - **Phase 6**: VBC Monomorphization (Generic specialization)
//! - **Phase 7**: VBC Execution (Interpreter Tier 0 | AOT Tier 1)
//! - **Phase 7.5**: Final Linking (for AOT)
//!
//! ## Legacy MIR Pipeline (Deprecated - for verification only)
//!
//! MIR infrastructure exists only for:
//! - SMT-based verification
//! - CBGR analysis
//! - Advanced optimization passes
//!
//! **NOT** used in main compilation path.
//!
//! ## Key Features
//!
//! - VBC-first: All tiers share the same VBC intermediate representation
//! - CBGR tier analysis determines reference safety levels
//! - Context system requires explicit 'using' declarations
//! - Persistent monomorphization cache for fast recompilation
//!
//! Multi-pass compilation pipeline: Parse → Meta Registry → Macro Expansion →
//! Contract Verification → Semantic Analysis → HIR → MIR → Optimization → Codegen.
//! VBC-first execution: Source → VBC → Interpreter (Tier 0) or LLVM AOT (Tier 1).

pub mod admission_cache;
pub mod autodiff_compilation;
pub mod bridge_discharge_check;
pub mod cfg_constructor;
pub mod codegen_tiers;
pub mod context_validation;
#[cfg(feature = "smt-verification")]
pub mod contract_verification;
#[cfg(feature = "smt-verification")]
pub mod contract_verification_diagnostics;
pub mod delegate_expansion;
pub mod dependency_analysis;
pub mod entry_detection;
pub mod ffi_boundary;
pub mod lexical_parsing;
#[cfg(feature = "aot")]
pub mod linking;
pub mod macro_expansion;
pub mod meta_registry_phase;
pub mod mir_lowering;
pub mod optimization;
pub mod phase0_stdlib;
pub mod proof_erasure;
#[cfg(feature = "smt-verification")]
pub(crate) mod proof_dependencies;
#[cfg(feature = "smt-verification")]
pub mod proof_verification;
pub mod safety_gate;
pub mod semantic_analysis;
pub mod send_sync_validation;
pub mod vbc_codegen;
// Note: vbc_execution.rs was removed - Phase 7 execution is handled directly in pipeline.rs
// via phase_interpret() (Tier 0) and run_native_compilation() (Tier 1).
// See pipeline.rs "Phase 7: VBC Execution" comment block for architecture details.
pub mod vbc_mono;
#[cfg(feature = "smt-verification")]
pub mod verification_phase;
#[cfg(feature = "smt-verification")]
pub mod verified_contract;

use anyhow::Result;
use std::time::Duration;
use verum_common::{List, Text};
use verum_diagnostics::Diagnostic;

#[cfg(feature = "smt-verification")]
pub use verified_contract::{
    ContractTarget, RegistryStats, VerifiedContract, VerifiedContractRegistry,
};

// Re-export the full internal MIR module structure for use by other phases
// This enables proper optimization capabilities through the pipeline
pub use mir_lowering::MirModule;

// Re-export linking types
#[cfg(feature = "aot")]
pub use linking::{FinalLinker, LTOConfig, LinkingConfig, OutputKind};

// Re-export stdlib types
pub use phase0_stdlib::{Phase0CoreCompiler, StdlibArtifacts};

// Re-export VBC phases for VBC-first pipeline
pub use vbc_codegen::VbcCodegenPhase;
pub use vbc_mono::VbcMonomorphizationPhase;
// Note: VbcExecutionPhase was removed - execution is in pipeline.rs directly

// Re-export verification phase for full verification pipeline integration
#[cfg(feature = "smt-verification")]
pub use verification_phase::{
    BoundsEliminationResults, CBGROptimizationResults, SmtVerificationResults, VerificationPhase,
    VerificationPhaseConfig, VerificationPhaseResults,
};

// Re-export dependency analysis for embedded constraints
pub use dependency_analysis::{DependencyAnalyzer, ItemRequirements, TargetError, TargetProfile};

/// Common trait for all compilation phases
pub trait CompilationPhase: Send + Sync {
    /// Name of the phase (for logging and diagnostics)
    fn name(&self) -> &str;

    /// Description of what this phase does
    fn description(&self) -> &str;

    /// Execute the phase
    fn execute(&self, input: PhaseInput) -> Result<PhaseOutput, List<Diagnostic>>;

    /// Can this phase be parallelized with others?
    fn can_parallelize(&self) -> bool {
        false
    }

    /// Get performance metrics for this phase
    fn metrics(&self) -> PhaseMetrics;
}

/// Input for a compilation phase
///
/// Note: Session reference is managed separately by the pipeline
/// to avoid lifetime issues with Clone. Access to Session for span conversion
/// should be provided via the compilation phase implementation.
#[derive(Debug, Clone)]
pub struct PhaseInput {
    /// Phase-specific data
    pub data: PhaseData,

    /// Shared context across phases
    pub context: PhaseContext,
}

/// **Pipeline track** for a [`PhaseData`] payload. Verum has two
/// parallel paths through the compilation pipeline:
///
///  - **Compilation track** (TypedAST → VBC): the canonical
///  execution path. HIR / VBC are this track's IRs.
///  - **Verification track** (TypedAST → MIR → SMT / CBGR): the
///  sidecar IR path used for verification, optimization, and
///  CBGR bounds elimination. MIR / OptimizedMir live here.
///
/// `PhaseData::pipeline_track()` classifies any phase data by its
/// track so consumers (audit gates, diagnostics, dependency
/// analysis) can route uniformly.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PipelineTrack {
    /// Source / AST — pre-pipeline, applies to both tracks.
    Frontend,
    /// HIR / VBC — main compilation path (TypedAST → VBC → execute).
    Compilation,
    /// MIR / OptimizedMir — verification + optimization sidecar.
    Verification,
}

impl PipelineTrack {
    /// Stable diagnostic tag.
    pub fn tag(self) -> &'static str {
        match self {
            PipelineTrack::Frontend => "frontend",
            PipelineTrack::Compilation => "compilation",
            PipelineTrack::Verification => "verification",
        }
    }
}

/// Payload-free **discriminator** for [`PhaseData`]. Surfaces the
/// 7 variants as a single typed enum for audit gates and
/// diagnostics that classify phase data by IR shape.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PhaseDataKind {
    /// `PhaseData::SourceFiles`.
    SourceFiles,
    /// `PhaseData::AstModules`.
    AstModules,
    /// `PhaseData::AstModulesWithContracts`.
    AstModulesWithContracts,
    /// `PhaseData::Hir`.
    Hir,
    /// `PhaseData::Mir`.
    Mir,
    /// `PhaseData::OptimizedMir`.
    OptimizedMir,
    /// `PhaseData::Vbc`.
    Vbc,
}

impl PhaseDataKind {
    /// Stable diagnostic tag (snake_case).
    pub fn tag(self) -> &'static str {
        match self {
            PhaseDataKind::SourceFiles => "source_files",
            PhaseDataKind::AstModules => "ast_modules",
            PhaseDataKind::AstModulesWithContracts => "ast_modules_with_contracts",
            PhaseDataKind::Hir => "hir",
            PhaseDataKind::Mir => "mir",
            PhaseDataKind::OptimizedMir => "optimized_mir",
            PhaseDataKind::Vbc => "vbc",
        }
    }

    /// Which pipeline track this kind belongs to. See [`PipelineTrack`].
    pub fn track(self) -> PipelineTrack {
        match self {
            PhaseDataKind::SourceFiles
            | PhaseDataKind::AstModules
            | PhaseDataKind::AstModulesWithContracts => PipelineTrack::Frontend,
            PhaseDataKind::Hir | PhaseDataKind::Vbc => PipelineTrack::Compilation,
            PhaseDataKind::Mir | PhaseDataKind::OptimizedMir => PipelineTrack::Verification,
        }
    }
}

/// Phase-specific data
#[derive(Debug, Clone)]
pub enum PhaseData {
    /// Source files (Phase 0-1)
    SourceFiles(List<Text>),

    /// Parsed AST modules (Phase 2-3)
    AstModules(List<verum_ast::Module>),

    /// AST modules with verified contracts (Phase 3a output → Phase 4 input)
    AstModulesWithContracts {
        modules: List<verum_ast::Module>,
        verification_results: VerificationResults,
    },

    /// High-level IR (Phase 4-5)
    Hir(List<HirModule>),

    /// Mid-level IR (Phase 6) — verification-track sidecar.
    ///
    /// **NOT in the main TypedAST → VBC compilation path.** MIR is
    /// produced and consumed only by:
    ///
    ///  - `phases::optimization` — optimization passes.
    ///  - `phases::verification_phase` — SMT-based verification.
    ///  - `passes::cbgr_integration` — CBGR bounds elimination.
    ///
    /// The compilation pipeline goes TypedAST → VBC directly. See
    /// [`PipelineTrack`] for the architectural classification.
    Mir(List<mir_lowering::MirModule>),

    /// Optimized IR (Phase 7) — verification-track sidecar.
    /// Same isolation as `Mir`.
    OptimizedMir(List<mir_lowering::MirModule>),

    /// VBC bytecode modules (VBC-first pipeline)
    ///
    /// This variant is used when compiling directly to VBC bytecode
    /// instead of going through MIR. All tier analysis happens before
    /// VBC generation, and the bytecode includes tier-aware instructions.
    Vbc(List<VbcModuleData>),
}

impl PhaseData {
    /// Project the discriminator without inspecting payload contents.
    /// Constant-time; used by audit gates, dependency-graph builders,
    /// and pipeline-routing diagnostics.
    pub fn kind(&self) -> PhaseDataKind {
        match self {
            PhaseData::SourceFiles(_) => PhaseDataKind::SourceFiles,
            PhaseData::AstModules(_) => PhaseDataKind::AstModules,
            PhaseData::AstModulesWithContracts { .. } => PhaseDataKind::AstModulesWithContracts,
            PhaseData::Hir(_) => PhaseDataKind::Hir,
            PhaseData::Mir(_) => PhaseDataKind::Mir,
            PhaseData::OptimizedMir(_) => PhaseDataKind::OptimizedMir,
            PhaseData::Vbc(_) => PhaseDataKind::Vbc,
        }
    }

    /// Pipeline track this phase data belongs to. Frontend (Source /
    /// AST), Compilation (HIR / VBC), or Verification (MIR /
    /// OptimizedMir). Routes the architectural separation between
    /// the main compilation pipeline and the verification sidecar.
    pub fn track(&self) -> PipelineTrack {
        self.kind().track()
    }

    /// Whether this phase data lives on the main compilation path
    /// (TypedAST → VBC). False for MIR / OptimizedMir which are
    /// verification-track sidecar IRs.
    pub fn is_compilation_track(&self) -> bool {
        matches!(self.track(), PipelineTrack::Compilation)
    }

    /// Whether this phase data lives on the verification track
    /// (MIR / OptimizedMir for SMT / optimization / CBGR). False
    /// for the compilation track. An audit assertion that an
    /// optimization pass receives only `Mir` / `OptimizedMir` data
    /// can call `assert!(input.data.is_verification_track())`.
    pub fn is_verification_track(&self) -> bool {
        matches!(self.track(), PipelineTrack::Verification)
    }

    /// Whether this phase data is frontend (source or AST).
    pub fn is_frontend(&self) -> bool {
        matches!(self.track(), PipelineTrack::Frontend)
    }

    /// Whether this is one of the MIR-based variants. Convenience
    /// for verification-track guards.
    pub fn is_mir_based(&self) -> bool {
        matches!(
            self.kind(),
            PhaseDataKind::Mir | PhaseDataKind::OptimizedMir
        )
    }
}

/// VBC module data with tier analysis results.
///
/// Produced by the VBC codegen phase after tier analysis.
#[derive(Debug, Clone)]
pub struct VbcModuleData {
    /// The compiled VBC module.
    pub module: verum_vbc::module::VbcModule,

    /// Statistics from tier analysis.
    pub tier_stats: VbcTierStats,
}

/// Statistics from VBC tier analysis and codegen.
#[derive(Debug, Clone, Default)]
pub struct VbcTierStats {
    /// Number of Tier 0 references (runtime checked, ~15ns).
    pub tier0_refs: usize,
    /// Number of Tier 1 references (compiler proven safe, 0ns).
    pub tier1_refs: usize,
    /// Number of Tier 2 references (unsafe, 0ns).
    pub tier2_refs: usize,
    /// Tier 1 promotion rate (tier1 / total).
    pub promotion_rate: f64,
}

/// Results from contract verification phase
#[derive(Debug, Clone, Default)]
pub struct VerificationResults {
    /// Verified contracts by function name
    #[cfg(feature = "smt-verification")]
    pub verified_contracts: List<VerifiedContract>,

    /// Verification statistics
    #[cfg(feature = "smt-verification")]
    pub stats: contract_verification::VerificationStats,

    /// Was verification successful overall?
    pub success: bool,
}

/// High-level intermediate representation (HIR) module.
///
/// HIR is the typed AST representation produced by Phase 4 (Semantic Analysis).
/// It contains all type information, resolved names, and validated contracts.
///
/// Phase 4: Semantic analysis with bidirectional type checking, refinement
/// subsumption (syntactic + SMT), reference validation, context resolution.
#[derive(Debug, Clone)]
pub struct HirModule {
    pub name: Text,
    pub items: List<HirItem>,
    /// FFI boundaries declared in this module
    pub ffi_boundaries: List<verum_ast::ffi::FFIBoundary>,
    /// Verified contracts from Phase 3a
    #[cfg(feature = "smt-verification")]
    pub verified_contracts: List<VerifiedContract>,
    /// Context requirements for this module
    pub context_requirements: List<Text>,
}

/// A typed item in the HIR.
#[derive(Debug, Clone)]
pub struct HirItem {
    pub name: Text,
    pub kind: HirItemKind,
    /// Span for error reporting
    pub span: verum_ast::Span,
    /// Visibility of this item
    pub visibility: HirVisibility,
}

/// Visibility in HIR
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum HirVisibility {
    /// Public to all
    Public,
    /// Public within crate
    PublicCrate,
    /// Private (default)
    #[default]
    Private,
}

/// Kind of HIR item, matching the AST ItemKind but with type information resolved.
#[derive(Debug, Clone)]
pub enum HirItemKind {
    /// Function declaration with resolved types
    Function(HirFunction),
    /// Type declaration
    Type(HirTypeDecl),
    /// Const declaration with evaluated value
    Const(HirConst),
    /// Static variable declaration
    Static(HirStatic),
    /// Protocol (trait) declaration
    Protocol(HirProtocol),
    /// Implementation block
    Impl(HirImpl),
    /// Module declaration
    Module(HirModule),
    /// Import statement (resolved)
    Import(HirImport),
    /// Context declaration
    Context(HirContext),
    /// Predicate declaration
    Predicate(HirPredicate),
}

/// HIR function with resolved types
#[derive(Debug, Clone)]
pub struct HirFunction {
    /// Resolved return type
    pub return_type: HirType,
    /// Parameter types (resolved)
    pub param_types: List<HirType>,
    /// Whether this is async
    pub is_async: bool,
    /// Whether this is a meta function
    pub is_meta: bool,
    /// Context requirements
    pub contexts: List<Text>,
    /// Verified contracts (preconditions/postconditions)
    #[cfg(feature = "smt-verification")]
    pub contracts: List<VerifiedContract>,
}

/// HIR type declaration
#[derive(Debug, Clone)]
pub struct HirTypeDecl {
    /// Generic parameters (resolved)
    pub generics: List<Text>,
    /// The underlying type
    pub underlying: HirType,
}

/// HIR const declaration
#[derive(Debug, Clone)]
pub struct HirConst {
    /// Resolved type
    pub ty: HirType,
    /// Evaluated constant value (if available)
    pub value: Option<HirConstValue>,
}

/// HIR static declaration
#[derive(Debug, Clone)]
pub struct HirStatic {
    /// Resolved type
    pub ty: HirType,
    /// Is mutable
    pub is_mut: bool,
}

/// HIR protocol (trait) declaration
#[derive(Debug, Clone)]
pub struct HirProtocol {
    /// Required methods
    pub methods: List<Text>,
    /// Associated types
    pub associated_types: List<Text>,
}

/// HIR impl block
#[derive(Debug, Clone)]
pub struct HirImpl {
    /// Target type
    pub target_type: HirType,
    /// Protocol being implemented (if any)
    pub protocol: Option<Text>,
    /// Implemented methods
    pub methods: List<Text>,
}

/// HIR import (resolved)
#[derive(Debug, Clone)]
pub struct HirImport {
    /// Fully resolved path
    pub resolved_path: Text,
    /// What is being imported
    pub imported_names: List<Text>,
}

/// HIR context declaration
#[derive(Debug, Clone)]
pub struct HirContext {
    /// Is async context
    pub is_async: bool,
    /// Methods
    pub methods: List<Text>,
}

/// HIR predicate declaration
#[derive(Debug, Clone)]
pub struct HirPredicate {
    /// Return type (should be Bool)
    pub return_type: HirType,
    /// Parameter types
    pub param_types: List<HirType>,
}

/// HIR type representation
#[derive(Debug, Clone)]
pub enum HirType {
    /// Primitive type
    Primitive(HirPrimitiveType),
    /// Named type (user-defined or stdlib)
    Named(Text),
    /// Generic type instantiation
    Generic { name: Text, args: List<HirType> },
    /// Reference type with CBGR tier
    Reference {
        tier: HirRefTier,
        inner: Box<HirType>,
        is_mut: bool,
    },
    /// Function type
    Function {
        params: List<HirType>,
        ret: Box<HirType>,
    },
    /// Tuple type
    Tuple(List<HirType>),
    /// Unit type
    Unit,
    /// Inferred (not yet resolved - should not appear in final HIR)
    Infer,
}

/// HIR primitive types
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HirPrimitiveType {
    Bool,
    Int,
    Float,
    Text,
    Char,
    Never,
}

/// HIR reference tier (CBGR)
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HirRefTier {
    /// Tier 0: Full CBGR checks (~15ns overhead)
    Tier0Managed,
    /// Tier 1: Compiler-proven safe (0ns overhead)
    Tier1Checked,
    /// Tier 2: Manual safety proof required (0ns overhead)
    Tier2Unsafe,
}

/// HIR constant value
#[derive(Debug, Clone)]
pub enum HirConstValue {
    Bool(bool),
    Int(i64),
    Float(f64),
    Text(Text),
    Unit,
}

// NOTE: MirModule, MirBlock, MirInstruction types have been removed.
// PhaseData::Mir and PhaseData::OptimizedMir now use the full internal
// mir_lowering::MirModule structure directly, which enables proper
// optimization capabilities including:
// - CBGR check elimination (requires function/local access)
// - Bounds check elimination (requires statement-level analysis)
// - Function inlining (requires cross-function access)
// - Loop vectorization hints (requires CFG analysis)
// - SBGL optimizations (requires escape analysis on full MIR)

/// Shared context across phases
#[derive(Debug, Clone)]
pub struct PhaseContext {
    /// Language profile (Application/Systems/Research)
    pub profile: LanguageProfile,

    /// Target execution tier
    pub target_tier: ExecutionTier,

    /// Verification mode
    pub verify_mode: VerifyMode,

    /// Optimization level
    pub opt_level: OptimizationLevel,
}

/// The compiler-wide profile concept — Application / Systems /
/// Research — lives in [`crate::profile_system::Profile`].  Pre-
/// unification, `phases::LanguageProfile` was a separate 3-variant
/// enum carrying no methods, used only as a `PhaseContext` field
/// type, with an identity-shape mapper
/// (`ffi_boundary::language_profile_to_profile`) bridging it to the
/// canonical type.  The two enums had identical shape, identical
/// variant names, and zero divergent semantics.
///
/// Collapsing them into a single canonical type:
///   * removes ~6 lines of structural-duplicate enum definition;
///   * removes the identity-shape mapper at
///     [`crate::phases::ffi_boundary::FfiBoundaryAnalysisPhase`];
///   * preserves every existing call site (e.g.
///     `verum_compiler::phases::LanguageProfile::Application` still
///     resolves) because `LanguageProfile` is now a type alias of
///     the canonical `Profile`;
///   * unlocks every consolidated meta() projection
///     (`is_vbc_interpretable`, `requires_aot`, `allows_embedded`,
///     `default_execution_tier`, `enabled_features`, etc. — see
///     `profile_system::Profile`) at every phase-side use site
///     without re-implementing per-variant logic.
///
/// The alias is the structural source of truth for "are these two
/// types the same now?" — the
/// [`tests::language_profile_alias_contract`] pin would stop
/// compiling if a future refactor accidentally re-introduced a
/// distinct nominal type for the phase context.
pub use crate::profile_system::Profile as LanguageProfile;

/// Execution tier for Verum compilation.
///
/// Verum uses a two-tier model:
/// - Interpreter: VBC bytecode execution for development/debugging
/// - Aot: Native code via LLVM for production
///
/// Note: JIT infrastructure (in verum_codegen/src/mlir/jit/) is preserved
/// as an internal implementation detail of the AOT pipeline.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ExecutionTier {
    /// Tier 0: VBC interpreter (~100ns CBGR overhead)
    #[default]
    Interpreter,

    /// Tier 1: AOT compilation via LLVM
    Aot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyMode {
    Runtime,
    Proof,
    Auto,
    None,
}

/// Optimization level passed through the phase pipeline.
///
/// Canonical home for the `verum_compiler::phases` module — the
/// `phases::optimization::OptimizationLevel` re-export at the
/// pass-implementation site is wired in that module rather than
/// as a duplicate definition.  Pre-collapse the two enums had
/// identical 4-variant lists kept in sync by an explicit
/// 4-arm identity-shape mapper in `phases/mir_lowering.rs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum OptimizationLevel {
    /// No optimization — preserve every operation, emit debug
    /// info for every position, run zero passes that could
    /// reorder or fold.  Used for `-O0` debug builds and
    /// `verum check` paths that don't need codegen.
    O0,
    /// Basic optimization — DCE, simple constant folding,
    /// trivial inlining.  Closer to clang `-O1`.
    O1,
    /// Standard optimization — vectorisation, escape analysis-
    /// driven CBGR elimination, full inlining heuristic.  Closer
    /// to clang `-O2`.  Default for release builds.
    O2,
    /// Aggressive optimization — adds loop unrolling, more
    /// aggressive inlining, LTO-friendly transforms.  Closer to
    /// clang `-O3`.
    O3,
}

/// Static fact-pack for a [`OptimizationLevel`] — the partition
/// table behind the optimization-pass dispatch + IDE warning
/// gates.  Pinned via `meta_pin_optimization_level_round_trip`
/// so the per-level pass set is kept in lock-step with the
/// dispatch consumers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OptimizationLevelMeta {
    /// Canonical wire form — `"O0"`/`"O1"`/`"O2"`/`"O3"`.
    pub name: &'static str,
    /// Numeric level (0-3) — used by `-O<n>` CLI flags and the
    /// LLVM/MLIR opt-level mapping at the codegen boundary.
    pub level: u8,
    /// Whether this level is the *debug-build* baseline — only
    /// O0 carries this.  Optimization passes that would reorder
    /// or fold gate themselves on the negation.
    pub is_debug_baseline: bool,
    /// Whether this level enables *inlining* (function-body
    /// substitution).  O1+ all enable some form of inlining;
    /// O0 disables it completely.
    pub enables_inlining: bool,
    /// Whether this level enables *vectorisation* and
    /// auto-vectorising loop transforms.  O2+.
    pub enables_vectorisation: bool,
    /// Whether this level enables *aggressive* transforms —
    /// loop unrolling, profile-driven inlining, LTO-friendly
    /// shape changes.  O3 singleton.
    pub enables_aggressive: bool,
}

impl OptimizationLevel {
    /// All variants in declaration order.
    pub const ALL: &'static [OptimizationLevel] = &[
        OptimizationLevel::O0,
        OptimizationLevel::O1,
        OptimizationLevel::O2,
        OptimizationLevel::O3,
    ];

    /// Static fact-pack — the partition table behind the
    /// optimization-pass dispatch surface.
    pub const fn meta(self) -> OptimizationLevelMeta {
        match self {
            OptimizationLevel::O0 => OptimizationLevelMeta {
                name: "O0",
                level: 0,
                is_debug_baseline: true,
                enables_inlining: false,
                enables_vectorisation: false,
                enables_aggressive: false,
            },
            OptimizationLevel::O1 => OptimizationLevelMeta {
                name: "O1",
                level: 1,
                is_debug_baseline: false,
                enables_inlining: true,
                enables_vectorisation: false,
                enables_aggressive: false,
            },
            OptimizationLevel::O2 => OptimizationLevelMeta {
                name: "O2",
                level: 2,
                is_debug_baseline: false,
                enables_inlining: true,
                enables_vectorisation: true,
                enables_aggressive: false,
            },
            OptimizationLevel::O3 => OptimizationLevelMeta {
                name: "O3",
                level: 3,
                is_debug_baseline: false,
                enables_inlining: true,
                enables_vectorisation: true,
                enables_aggressive: true,
            },
        }
    }

    /// Lookup by numeric level (0-3).  Higher values clamp to
    /// `O3` to match the historical `2.. => Default` semantics
    /// of the CLI dispatcher.
    pub const fn from_level(n: u8) -> OptimizationLevel {
        match n {
            0 => OptimizationLevel::O0,
            1 => OptimizationLevel::O1,
            2 => OptimizationLevel::O2,
            _ => OptimizationLevel::O3,
        }
    }

    /// Wire-form name (`"O0"`/`"O1"`/`"O2"`/`"O3"`).
    pub const fn as_str(self) -> &'static str {
        self.meta().name
    }
}

/// Output from a compilation phase
#[derive(Debug, Clone)]
pub struct PhaseOutput {
    /// Phase-specific data
    pub data: PhaseData,

    /// Any warnings generated
    pub warnings: List<Diagnostic>,

    /// Performance metrics
    pub metrics: PhaseMetrics,
}

/// Performance metrics for a phase
#[derive(Debug, Clone, Default)]
pub struct PhaseMetrics {
    /// Phase name
    pub phase_name: Text,

    /// Time taken to execute
    pub duration: Duration,

    /// Number of items processed
    pub items_processed: usize,

    /// Memory allocated (bytes)
    pub memory_allocated: usize,

    /// Phase-specific metrics
    pub custom_metrics: List<(Text, Text)>,
}

impl PhaseMetrics {
    pub fn new(phase_name: impl Into<Text>) -> Self {
        Self {
            phase_name: phase_name.into(),
            duration: Duration::from_secs(0),
            items_processed: 0,
            memory_allocated: 0,
            custom_metrics: List::new(),
        }
    }

    pub fn with_duration(mut self, duration: Duration) -> Self {
        self.duration = duration;
        self
    }

    pub fn with_items_processed(mut self, count: usize) -> Self {
        self.items_processed = count;
        self
    }

    pub fn with_memory_allocated(mut self, bytes: usize) -> Self {
        self.memory_allocated = bytes;
        self
    }

    pub fn add_custom_metric(&mut self, key: impl Into<Text>, value: impl Into<Text>) {
        self.custom_metrics.push((key.into(), value.into()));
    }

    /// Generate a report of the metrics
    pub fn report(&self) -> Text {
        let mut report = format!(
            "Phase: {}\n  Duration: {:.2}ms\n  Items: {}\n  Memory: {} KB\n",
            self.phase_name,
            self.duration.as_millis(),
            self.items_processed,
            self.memory_allocated / 1024
        );

        for (key, value) in &self.custom_metrics {
            report.push_str(&format!("  {}: {}\n", key, value));
        }

        report.into()
    }

    /// Convert to PhasePerformanceMetrics for compilation profiling
    ///
    /// This is used to integrate phase metrics into the overall compilation
    /// profiling report. Percentages will be calculated by the report.
    pub fn to_performance_metrics(&self) -> crate::compilation_metrics::PhasePerformanceMetrics {
        use verum_common::Map;

        let mut custom_map: Map<Text, Text> = Map::new();
        for (key, value) in &self.custom_metrics {
            custom_map.insert(key.clone(), value.clone());
        }

        crate::compilation_metrics::PhasePerformanceMetrics {
            phase_name: self.phase_name.clone(),
            duration: self.duration,
            memory_allocated: self.memory_allocated,
            items_processed: self.items_processed,
            time_percentage: 0.0, // Will be calculated by CompilationProfileReport
            memory_percentage: 0.0, // Will be calculated by CompilationProfileReport
            custom_metrics: custom_map,
        }
    }
}

/// Convert a verum_ast::Span to a verum_diagnostics::Span (LineColSpan).
///
/// This function provides proper span conversion using the Session's source file
/// cache. It performs efficient O(log n) lookup via binary search on line starts.
///
/// # Performance
///
/// - Conversion time: < 1ms (typically ~100ns)
/// - Binary search on cached line start positions
/// - Graceful fallback for missing source files or synthetic spans
///
/// # Arguments
///
/// * `ast_span` - The byte-offset span from AST
/// * `session_opt` - Optional reference to the compilation session for source lookup
///
/// # Returns
///
/// A LineColSpan with 1-indexed line/column numbers for diagnostic display.
/// Returns placeholder if session is None or source file not found.
///
/// # Examples
///
/// ```ignore
/// use crate::session::Session;
/// use verum_ast::Span;
///
/// let session = Session::new(options);
/// let file_id = session.load_file(Path::new("test.vr"))?;
/// let ast_span = Span::new(0, 10, file_id);
/// let diag_span = ast_span_to_diagnostic_span(ast_span, Some(&session));
/// assert_eq!(diag_span.file, "test.vr");
/// ```
pub fn ast_span_to_diagnostic_span(
    ast_span: verum_ast::Span,
    session_opt: Option<&crate::session::Session>,
) -> verum_diagnostics::Span {
    // Handle dummy/synthetic spans consistently whether or not a session is present.
    if ast_span.is_dummy() {
        return verum_diagnostics::Span::new("<generated>", 1, 1, 1);
    }

    // Prefer the explicit session source table when available and the file is registered there.
    if let Some(session) = session_opt {
        let converted = session.convert_span(ast_span);
        if !converted.file.starts_with("<unknown file ") {
            return converted;
        }
    }

    // Resolve via the process-wide source registry populated by Session::load_file,
    // Session::load_source_string, and LexicalParsingPhase.
    if verum_common::global_get_filename(ast_span.file_id).is_some() {
        let resolved = verum_common::global_span_to_line_col(ast_span);
        if resolved.line > 0 {
            return resolved;
        }
    }

    // Last-resort fallback only when the FileId was never registered in any source table
    // (never leak raw byte offsets as line/column numbers).
    verum_diagnostics::Span::new("<unknown>", 1, 1, 1)
}

/// Convert a TypeError to a Diagnostic with proper source location information.
///
/// This function uses the session (or the global source registry fallback) to
/// convert AST byte-offset spans to line/column diagnostic spans, enabling
/// file:line:column error reporting.
///
/// # Examples
///
/// ```ignore
/// use crate::session::Session;
/// use verum_types::TypeError;
///
/// let session = Session::new(options);
/// let type_error: TypeError = /* ... */;
/// let diagnostic = type_error_to_diagnostic(&type_error, Some(&session));
/// // diagnostic now includes proper file:line:column information
/// ```
pub fn type_error_to_diagnostic(
    error: &verum_types::TypeError,
    session_opt: Option<&crate::session::Session>,
) -> verum_diagnostics::Diagnostic {
    error.to_diagnostic_with_span(Some(|ast_span| {
        ast_span_to_diagnostic_span(ast_span, session_opt)
    }))
}

#[cfg(test)]
mod ir_track_tests {
    use super::*;

    /// Drift-pin: `OptimizationLevel` is the canonical home —
    /// pre-collapse the same 4-variant enum lived in
    /// `phases::optimization` too, kept in sync via a 4-arm
    /// identity-shape mapper at `mir_lowering.rs`.  This test
    /// pins the partition table, name round-trip, and
    /// monotonicity invariant.
    #[test]
    fn meta_pin_optimization_level_round_trip_and_partitions() {
        // 1. Variant count + names + level mapping.
        assert_eq!(OptimizationLevel::ALL.len(), 4);
        let names: Vec<_> = OptimizationLevel::ALL
            .iter()
            .map(|l| l.meta().name)
            .collect();
        assert_eq!(names, vec!["O0", "O1", "O2", "O3"]);

        for (i, l) in OptimizationLevel::ALL.iter().enumerate() {
            assert_eq!(l.meta().level as usize, i);
            assert_eq!(OptimizationLevel::from_level(i as u8), *l);
            assert_eq!(l.as_str(), l.meta().name);
        }
        // Higher levels clamp to O3 (matches CLI dispatcher
        // `2.. => Default` semantics).
        assert_eq!(
            OptimizationLevel::from_level(99),
            OptimizationLevel::O3,
        );

        // 2. Debug-baseline partition — O0 singleton.
        let debug: Vec<_> = OptimizationLevel::ALL
            .iter()
            .filter(|l| l.meta().is_debug_baseline)
            .copied()
            .collect();
        assert_eq!(debug, vec![OptimizationLevel::O0]);

        // 3. Inlining partition — O1+ enables it.
        let inline: Vec<_> = OptimizationLevel::ALL
            .iter()
            .filter(|l| l.meta().enables_inlining)
            .copied()
            .collect();
        assert_eq!(
            inline,
            vec![
                OptimizationLevel::O1,
                OptimizationLevel::O2,
                OptimizationLevel::O3,
            ],
        );

        // 4. Vectorisation partition — O2+ enables it.
        let vec_set: Vec<_> = OptimizationLevel::ALL
            .iter()
            .filter(|l| l.meta().enables_vectorisation)
            .copied()
            .collect();
        assert_eq!(
            vec_set,
            vec![OptimizationLevel::O2, OptimizationLevel::O3],
        );

        // 5. Aggressive partition — O3 singleton.
        let aggro: Vec<_> = OptimizationLevel::ALL
            .iter()
            .filter(|l| l.meta().enables_aggressive)
            .copied()
            .collect();
        assert_eq!(aggro, vec![OptimizationLevel::O3]);

        // 6. Monotonicity invariant: every classifier flag is
        //    monotone non-decreasing in level.  A higher
        //    optimization level enables a strict superset of
        //    the lower level's transforms.  Pinned so a future
        //    "O4 disables vectorisation" misconfiguration
        //    surfaces here.
        for i in 0..OptimizationLevel::ALL.len() - 1 {
            let lo = OptimizationLevel::ALL[i].meta();
            let hi = OptimizationLevel::ALL[i + 1].meta();
            assert!(
                lo.level < hi.level,
                "level field non-monotone at i={}",
                i,
            );
            assert!(
                !lo.enables_inlining || hi.enables_inlining,
                "inlining must be monotone at i={}",
                i,
            );
            assert!(
                !lo.enables_vectorisation || hi.enables_vectorisation,
                "vectorisation must be monotone at i={}",
                i,
            );
            assert!(
                !lo.enables_aggressive || hi.enables_aggressive,
                "aggressive must be monotone at i={}",
                i,
            );
            // Debug baseline is the inverse — only the lowest
            // level carries it.
            assert!(
                !hi.is_debug_baseline || !lo.is_debug_baseline
                    || lo.is_debug_baseline,
                "debug-baseline invariant at i={}",
                i,
            );
        }
    }

    /// Alias contract: `phases::optimization::OptimizationLevel`
    /// is a `pub use` re-export of `phases::OptimizationLevel`.
    /// Asserts both paths refer to the same type so values flow
    /// through without an identity-shape mapper.
    #[test]
    fn optimization_level_alias_contract() {
        // Compile-time alias check via assignment.
        let l: crate::phases::optimization::OptimizationLevel =
            OptimizationLevel::O2;
        assert_eq!(l, OptimizationLevel::O2);

        let canonical: OptimizationLevel = OptimizationLevel::O3;
        let aliased: crate::phases::optimization::OptimizationLevel = canonical;
        assert_eq!(aliased, OptimizationLevel::O3);
    }

    #[test]
    fn phase_data_kind_classifies_each_variant() {
        let source = PhaseData::SourceFiles(List::new());
        assert_eq!(source.kind(), PhaseDataKind::SourceFiles);
        let ast = PhaseData::AstModules(List::new());
        assert_eq!(ast.kind(), PhaseDataKind::AstModules);
        let hir = PhaseData::Hir(List::new());
        assert_eq!(hir.kind(), PhaseDataKind::Hir);
        let mir = PhaseData::Mir(List::new());
        assert_eq!(mir.kind(), PhaseDataKind::Mir);
        let opt_mir = PhaseData::OptimizedMir(List::new());
        assert_eq!(opt_mir.kind(), PhaseDataKind::OptimizedMir);
        let vbc = PhaseData::Vbc(List::new());
        assert_eq!(vbc.kind(), PhaseDataKind::Vbc);
    }

    #[test]
    fn pipeline_track_separates_compilation_and_verification() {
        // Frontend
        assert_eq!(
            PhaseData::SourceFiles(List::new()).track(),
            PipelineTrack::Frontend,
        );
        assert_eq!(
            PhaseData::AstModules(List::new()).track(),
            PipelineTrack::Frontend,
        );
        // Compilation
        assert_eq!(
            PhaseData::Hir(List::new()).track(),
            PipelineTrack::Compilation,
        );
        assert_eq!(
            PhaseData::Vbc(List::new()).track(),
            PipelineTrack::Compilation,
        );
        // Verification
        assert_eq!(
            PhaseData::Mir(List::new()).track(),
            PipelineTrack::Verification,
        );
        assert_eq!(
            PhaseData::OptimizedMir(List::new()).track(),
            PipelineTrack::Verification,
        );
    }

    #[test]
    fn track_predicates_match_classification() {
        assert!(PhaseData::SourceFiles(List::new()).is_frontend());
        assert!(PhaseData::Vbc(List::new()).is_compilation_track());
        assert!(PhaseData::Mir(List::new()).is_verification_track());
        assert!(PhaseData::OptimizedMir(List::new()).is_verification_track());
        assert!(!PhaseData::Vbc(List::new()).is_verification_track());
        assert!(!PhaseData::Mir(List::new()).is_compilation_track());
    }

    #[test]
    fn is_mir_based_only_for_mir_and_optimized_mir() {
        assert!(PhaseData::Mir(List::new()).is_mir_based());
        assert!(PhaseData::OptimizedMir(List::new()).is_mir_based());
        assert!(!PhaseData::Vbc(List::new()).is_mir_based());
        assert!(!PhaseData::Hir(List::new()).is_mir_based());
    }

    #[test]
    fn phase_data_kind_tags_distinct() {
        let kinds = [
            PhaseDataKind::SourceFiles,
            PhaseDataKind::AstModules,
            PhaseDataKind::AstModulesWithContracts,
            PhaseDataKind::Hir,
            PhaseDataKind::Mir,
            PhaseDataKind::OptimizedMir,
            PhaseDataKind::Vbc,
        ];
        let tags: std::collections::BTreeSet<_> = kinds.iter().map(|k| k.tag()).collect();
        assert_eq!(tags.len(), 7);
    }

    #[test]
    fn pipeline_track_tags_distinct() {
        let tracks = [
            PipelineTrack::Frontend,
            PipelineTrack::Compilation,
            PipelineTrack::Verification,
        ];
        let tags: std::collections::BTreeSet<_> = tracks.iter().map(|t| t.tag()).collect();
        assert_eq!(tags.len(), 3);
    }

    /// Pin: `phases::LanguageProfile` is a type alias of
    /// `profile_system::Profile` after the structural-duplicate
    /// collapse. If a future refactor accidentally re-introduces a
    /// distinct nominal type for the phase context, the let-bindings
    /// below stop compiling — the previous identity-shape mapper
    /// (`ffi_boundary::language_profile_to_profile`) is gone, so any
    /// drift surfaces immediately at the `input.context.profile`
    /// flow site.
    #[test]
    fn language_profile_alias_contract() {
        let phases_side: LanguageProfile = LanguageProfile::Application;
        let canonical: crate::profile_system::Profile = phases_side;
        let _: LanguageProfile = canonical;
        // Variant set preserved through the alias.
        let _ = LanguageProfile::Systems;
        let _ = LanguageProfile::Research;
    }
}
