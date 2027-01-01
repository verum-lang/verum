#![allow(unexpected_cfgs)]
// Suppress informational clippy lints
#![allow(clippy::result_large_err)]
#![allow(clippy::large_enum_variant)]
#![allow(clippy::type_complexity)]
#![allow(clippy::too_many_arguments)]
#![allow(clippy::missing_safety_doc)]
#![allow(clippy::cast_precision_loss)]
#![allow(clippy::cast_possible_truncation)]
#![allow(clippy::collapsible_if)]
#![allow(clippy::collapsible_match)]
// Intentional patterns:
// - `only_used_in_recursion`: recursive helper functions need consistent parameter signatures
// - `should_implement_trait`: custom from_str methods may have different return types than std::str::FromStr
// - `single_match`: sometimes match is clearer than if-let for future extensibility
// - `match_single_binding`: sometimes match is clearer for documentation purposes
// - `doc_lazy_continuation`: complex documentation formatting
// - `doc_overindented_list_items`: intentional alignment in proofs/equations
// - `manual_unwrap_or_default`: explicit error handling is clearer for SMT verification
// - `redundant_guards`: sometimes guards make the code clearer
// - `double_must_use`: explicit #[must_use] on guard-returning functions documents intent
// - `needless_range_loop`: sometimes indexing is clearer for matrix operations
// - `new_without_default`: not all types want Default semantics
// - `manual_strip`: explicit slicing is sometimes clearer
// - `manual_ok_err`: explicit match is clearer for complex error handling
// - `while_let_loop`: complex SCC algorithm benefits from explicit loop structure
#![allow(clippy::only_used_in_recursion)]
#![allow(clippy::should_implement_trait)]
#![allow(clippy::single_match)]
#![allow(clippy::match_single_binding)]
#![allow(clippy::doc_lazy_continuation)]
#![allow(clippy::doc_overindented_list_items)]
#![allow(clippy::manual_unwrap_or_default)]
#![allow(clippy::manual_unwrap_or)]
#![allow(clippy::redundant_guards)]
#![allow(clippy::double_must_use)]
#![allow(clippy::needless_range_loop)]
#![allow(clippy::new_without_default)]
#![allow(clippy::manual_strip)]
#![allow(clippy::manual_ok_err)]
#![allow(clippy::while_let_loop)]
//! Verum Type System with Bidirectional Type Checking
//!
//! This crate implements Verum's complete type system including:
//! - **Bidirectional type checking** (3x faster than Algorithm W)
//! - **Refinement types** with SMT integration and five binding rules
//! - **Three-tier reference model** (&T, &checked T, &unsafe T)
//! - **Hindley-Milner inference** with let-polymorphism
//! - **Protocol system** (traits/type classes)
//! - **Context tracking** through types
//! - **Meta parameters** for compile-time computation
//!
//! # Refinement Types (Refinement types with gradual verification: types can carry predicates (Int{> 0}) verified at compile-time or runtime depending on verification level — )
//!
//! Verum supports five binding rules for refinement types:
//!
//! 1. **Inline refinement** - `Int{> 0}` (implicit `it` binding) - **Preferred**
//! 2. **Lambda-style** - `Int where |x| x > 0` (explicit binding) - **Recommended**
//! 3. **Sigma-type** - `x: Int where x > 0` (canonical form) - **Dependent types**
//! 4. **Named predicate** - `Int where is_positive` (reusable logic) - **Reusable**
//! 5. **Bare where** - `Int where it > 0` (deprecated) - **Backward compatibility**
//!
//! # Three-Tier Reference Model (Three-tier reference model: &T (managed, CBGR ~15ns), &checked T (statically verified, 0ns), &unsafe T (unchecked, 0ns). Memory layouts: ThinRef 16 bytes (ptr+generation+epoch), FatRef 24 bytes (+len) — )
//!
//! - **&T** - CBGR-managed reference (~15ns overhead, runtime safety)
//! - **&checked T** - Statically verified reference (0ns, compile-time proof)
//! - **&unsafe T** - Unsafe reference (0ns, no checks, manual safety)
//!
//! Coercion hierarchy: `&unsafe T <: &checked T <: &T` (implicit upcasts only)
//!
//! # Architecture
//!
//! The type checker operates in two modes:
//! - **Synthesis mode (⇒)**: Infer type from expression
//! - **Checking mode (⇐)**: Check expression against expected type
//!
//! This bidirectional approach provides:
//! - 3-5x faster type checking than traditional unification
//! - Better error messages with context
//! - Fewer type annotations required
//! - Foundation for IDE integration
//!
//! # Key Components
//!
//! - [`ty`]: Type representation (primitives, compounds, refinements)
//! - [`infer`]: **PRIMARY** bidirectional type inference engine
//! - [`unify`]: Type unification algorithm
//! - [`subtype`]: Subtyping with refinement types
//! - [`refinement`]: Refinement type checking (P0 for v1.0!)
//! - [`protocol`]: Protocol (trait) system
//! - [`context`]: Type environment and context management
//!
//! # Performance Targets
//!
//! - **Type checking**: < 100ms for 10K LOC
//! - **Inference speed**: 3-5x faster than Algorithm W
//! - **Memory usage**: < 10% overhead vs naive approach
//! - **Compilation**: > 50K LOC/sec in release mode
//!
//! # Example
//!
//! ```ignore
//! use verum_types::TypeChecker;
//! use verum_ast::expr::Expr;
//!
//! // Create type checker
//! let mut checker = TypeChecker::new();
//!
//! // Infer type from expression (synthesis mode)
//! let expr = /* ... */;
//! let result = checker.infer(&expr)?;
//!
//! // Check expression against expected type (checking mode)
//! let expected = /* ... */;
//! checker.check(&expr, &expected)?;
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! # Integration Points
//!
//! - **verum_ast**: AST definition and traversal
//! - **verum_parser**: Parsing produces AST
//! - **verum_codegen**: Code generation from typed AST
//! - **verum_error**: Error reporting and diagnostics
//! - **verum_smt**: SMT-backed refinement checking

#![allow(missing_docs)]
#![allow(unused_variables)]
#![allow(unused_imports)]
#![allow(dead_code)]

pub mod metadata_snapshot;
pub use metadata_snapshot::CoreMetadataSnapshot;
pub mod analysis_control;
pub use analysis_control::AnalysisControl;

pub mod attr; // Attribute registry and validation (Attribute registry: validation rules for @derive, @verify, @cfg, @repr and other compile-time attributes — )
pub mod capability; // Capability attenuation for contexts (Context system core: "context Name { fn method(...) }" declarations, "using [Ctx1, Ctx2]" on functions, "provide Ctx = impl" for injection — 0)
pub mod const_eval;
pub mod context;
pub mod core_metadata; // Stdlib type metadata definitions (Stdlib type metadata: definitions extracted from core .vr files during compilation pipeline — )
pub mod core_metadata_index; // VRMETA2 per-module zstd-sharded demand-loaded metadata index (M4A / T5584)
pub use core_metadata_index::CoreMetadataIndex;
pub mod module_projection;
pub mod core_pipeline; // Dependency-ordered stdlib compilation (Stdlib bootstrap: dependency-ordered compilation of core .vr modules, type metadata extracted from parsed stdlib files — )
// Strict-positivity check for user-declared inductive types
// (AST-level, runs before kernel elaboration; mirrors verum_kernel's
// CoreTerm-level walker so any path that bypasses one still hits the
// other).
pub mod positivity;
// MOD-MED-2 — glob import provenance discipline. Tags
// every glob-imported name with its `ImportOrigin` (Stdlib /
// External / Project) so glob-vs-glob conflicts resolve via a total
// ordering rather than source-text position. Project always beats
// stdlib; explicit imports win over both.
pub mod context_check;
pub mod context_resolution; // Context group resolution for type checking
pub mod contract_integration;
pub mod import_origin; // Phase 3a → Phase 4 contract integration
// =========================================================================
// TYPE-CHECKER INFRASTRUCTURE
// These modules are actively used by the type-checker pipeline
// (infer.rs, unify.rs, pipeline.rs) during compilation.
// =========================================================================
pub mod cubical; // Cubical normalizer: WHNF for path types
pub mod cubical_bridge; // EqTerm ↔ CubicalTerm translator (used by unifier)
pub mod expr_to_eqterm; // AST Expr → EqTerm lowering (used by HIT metadata)
pub mod instance_search; // Protocol instance search + coherence (used by DependentVerifier)
pub mod qtt_usage; // QTT usage counting (used by check_function_qtt)
pub mod qtt_walker; // QTT AST walker (used by check_function_qtt)
pub mod universe_level;
pub mod universe_inference;
pub mod universe_solver; // Universe constraint solving (used by Phase 2.5)

// =========================================================================
// THEORETICAL ANALYSIS LIBRARIES
// Self-contained algebraic cores. Each is independently tested
// and has a corresponding stdlib .vr surface module. They are
// NOT called by the type-checker — they exist as reusable
// libraries for tools, proofs, and future integration.
//

// Architectural note: these would ideally live in a separate
// `verum_theory` crate. They are kept here to avoid a cargo
// workspace restructure that would break existing dependency
// graphs. The separation is documented; physical extraction is
// a safe future cleanup.
// =========================================================================
pub mod bitvec_decision; // Bit-vector decision procedure
pub mod category_algebra; // Categorical morphism algebra
pub mod cbpv; // Call-by-push-value
pub mod coinductive_analysis; // Productivity + bisimulation
pub mod continuation_calculus; // Delimited continuations
pub mod contracts; // Precondition and postcondition validation
pub mod contracts_old; // Dependent contracts with old()
pub mod control_flow; // Flow-sensitive analysis for @must_handle
pub mod cow_collections; // O(1) Arc-backed copy-on-write collections for prelude forks
pub mod dependent_helpers; // Helper methods for dependent type checking
pub mod dependent_integration; // Integration with verum_smt dependent types (Dependent types (future v2.0+): Pi types, Sigma types, equality types, universe hierarchy, dependent pattern matching, termination checking — )
pub mod dependent_match; // Dependent pattern matching (Dependent pattern matching: patterns that refine types in branches, with coverage checking and type narrowing — )
pub mod error_conversions; // Conversions to verum_error::VerumError
pub mod exhaustiveness; // Pattern exhaustiveness checking (Pattern exhaustiveness checking: ensure match expressions cover all possible values, witness generation for missing patterns — )
pub mod existential; // Existential type inference (Existential types: hiding concrete types behind protocol bounds (impl Protocol return types) — )
pub mod implicit; // Implicit argument resolution (Implicit arguments: compiler-inferred function arguments resolved by unification or type class search — )
pub mod infer;
// infer_path_resolution and infer_patterns are now infer/path_resolution.rs + infer/patterns.rs
pub mod integer_hierarchy;
pub mod kripke; // Kripke semantics: modal worlds
pub mod linear_logic; // Full linear logic: ⊗ ⅋ & ⊕ ! ?
pub mod modal_types; // Security labels + information flow
pub mod module_context; // Module-level type inference context
pub mod observational_equality; // OTT: type-directed equality
pub mod pi_calculus; // π-calculus process algebra
pub mod poly_kinds; // Polymorphic kinds: kind variables + unification
pub mod projection; // Associated type projection resolution (Associated type bounds: constraining associated types in where clauses (where T.Item: Display)
// NOTE (T0105 / PROOF-TACTIC-ACCEPT-1): a `proof_checker` module used
// to live here — a second, never-wired proof checker whose tactic
// arms were `Ok(())` "for now, accept" (it would have passed any
// invalid proof). It had ZERO callers workspace-wide; per the
// redundancy-elimination directive the lying duplicate was REMOVED
// rather than speculatively implemented. The live proof-checking
// authority is `verum_compiler::phases::proof_verification` (AST →
// `verum_smt::ProofSearchEngine` discharge, orchestrated by
// `pipeline::theorem_proofs::verify_theorem_proofs`, surfaced as
// E0319/W0319 diagnostics). Any future type-level proof checking
// must integrate with that path, not resurrect a parallel one.
pub mod proof_obligations; // T1-R phase 2: model-theoretic discharge of protocol axioms
pub mod protocol;
pub mod references; // Deref protocol implementations for reference types
pub mod refinement;
mod refinement_substitution;
pub mod refinement_diagnostics;
mod source_diagnostic;
pub mod refinement_entailment;
pub(crate) mod value_parameter_domain;
pub mod refinement_evidence; // Refinement types enhancement: flow-sensitive refinement propagation, evidence tracking for verified predicates — Flow-sensitive refinement propagation
pub mod region_calculus; // Tofte-Talpin region calculus
pub mod sdg; // Synthetic differential geometry
pub mod send_sync;
pub mod session_types; // Session-typed channel protocols
pub mod tactic_meta; // Tactic metaprogramming: quote/splice/reflect
pub mod two_level; // Two-Level Type Theory: fibrant vs strict
// smt_backend: moved to `verum_smt::refinement_backend` (cycle break).
pub mod source_files; // Source file registry for span→line:col conversion
pub mod subtype;
pub mod termination; // Termination checking for recursive functions (Termination checking: ensuring recursive functions terminate via structural recursion on well-founded orderings — )
pub mod ty;
pub mod type_algebra;
pub mod type_algebra_replay;
pub mod type_level_computation; // Type-level computation for dependent types (Type-level computation: compile-time evaluation of type expressions, reduction rules, normalization — )
pub mod type_registry; // AST → Type mapping for codegen
pub mod unify;
pub mod variance;

/// Cached gate for the `VERUM_TRACE_CTOR` diagnostics (template-var-capture
/// forensics: TEMPLATE-PIN / TYPE-REDEFINE traps, bind log, ctor-arm traces).
/// The env var is read ONCE per process — several of these diagnostics sit on
/// the hottest unifier path (`bind_var`), where a per-call `env::var` lookup
/// is a measurable cost.
/// LANGUAGE-LAWS mode (docs/architecture/
/// language-law-visibility-and-boolean-clarity.md §4). Stage W default
/// is WARN; `VERUM_LANGUAGE_LAWS=strict` upgrades E430/E431/E432 to
/// hard TypeErrors; `=legacy` (post-flip escape hatch) silences them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LanguageLawsMode {
    Legacy,
    Warn,
    Strict,
}

pub fn language_laws_mode() -> LanguageLawsMode {
    static ONCE: std::sync::OnceLock<LanguageLawsMode> = std::sync::OnceLock::new();
    *ONCE.get_or_init(|| match std::env::var("VERUM_LANGUAGE_LAWS").as_deref() {
        Ok("strict") => LanguageLawsMode::Strict,
        Ok("legacy") => LanguageLawsMode::Legacy,
        _ => LanguageLawsMode::Warn,
    })
}

pub fn ctor_trace_enabled() -> bool {
    static ONCE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ONCE.get_or_init(|| std::env::var("VERUM_TRACE_CTOR").is_ok())
}

/// Check whether a process-static diagnostic/trace environment variable is set,
/// cached once per call site in a lock-free `OnceLock<bool>`.
///
/// Eliminates global `ENV_LOCK` contention and linear `environ` scans on hot
/// type-checking and unification paths across parallel Rayon workers.
#[macro_export]
macro_rules! env_flag_set {
    ($name:literal) => {{
        static ONCE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *ONCE.get_or_init(|| std::env::var_os($name).is_some())
    }};
}

/// Read a process-static diagnostic/trace environment variable once per call
/// site into a lock-free `OnceLock<Option<String>>`, returning `Option<&'static str>`.
#[macro_export]
macro_rules! env_var_cached {
    ($name:literal) => {{
        static ONCE: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
        ONCE.get_or_init(|| std::env::var($name).ok()).as_deref()
    }};
}

// New features (Spec compliance)
pub mod affine; // Spec 1.12: Affine type system
pub mod aliasing; // Spec 4.2.3: Reference aliasing detection
pub mod annotations; // Spec 1.13-1.14: @must_handle, @cold
pub mod computational_properties; // Computational properties: tracking Pure, IO, Async, Fallible, Mutates as compile-time properties (Pure/IO/Async/etc)
pub mod dependency_injection; // Spec 1.11.7: DI type checking
pub mod di;
pub mod literal_conversion; // Spec 1.4: Protocol-based literals
pub mod meta_context; // Meta context validation for meta fn (Meta contexts: meta functions have restricted context access (only compile-time-safe contexts) — )
pub mod stage_checker; // Staged metaprogramming validation (N-level meta: meta(N) fn)
pub mod where_clause; // Where clause disambiguation: separating value refinements from type constraints // Context system (dependency injection): provide/using for runtime DI, ~5-30ns overhead

// Advanced Protocol Features (Advanced protocols (future v2.0+): GATs, higher-rank bounds, specialization with lattice ordering, coherence rules — )
pub mod advanced_protocol_errors; // Enhanced error messages for advanced protocols
pub mod advanced_protocols; // GATs, Specialization, GenRef, Higher-Kinded Types
pub mod kind_inference; // Higher-Kinded Type Inference (Higher-kinded type (HKT) inference and specialization selection: kind inference for type constructors (Type -> Type), automatic selection of most specific specialization — )
pub mod specialization; // Specialization validation and enforcement (Specialization: more specific protocol implementations override general ones, with lattice-based specificity ordering — )
pub mod specialization_selection; // Automatic specialization selection during type inference (Higher-kinded type (HKT) inference and specialization selection: kind inference for type constructors (Type -> Type), automatic selection of most specific specialization — )

// SIMD and Tensor Protocol (Tensor protocol: operations on Tensor<T, Shape> including element-wise ops, reductions, reshaping with compile-time shape validation — )
pub mod simd; // SIMD type validation (Vec<T, N>, Mask<N>, intrinsics)
pub mod tensor_protocol; // FromTensorLiteral protocol for compile-time tensor construction
pub mod tensor_shape_checker; // Tensor shape validation and broadcasting

// Stdlib-agnostic type system architecture
pub mod core_integration; // Bridge between stdlib-agnostic architecture and ProtocolChecker
pub mod method_resolution; // Protocol-based method resolution
pub mod operator_protocols; // Operator -> Protocol mapping for stdlib-agnostic operators
pub mod type_exporter; // Type metadata serialization for separate compilation
pub mod unified_type_error; // Unified type error wrapper for Phase 2 error consolidation

// Tests moved to tests/ directory

// Re-export main types for convenience
// PRIMARY API: Use these for all type checking operations
pub use capability::{
    CapabilityChecker, CapabilityError, CapabilityRequirement, ContextCapabilities, TypeCapability,
    TypeCapabilitySet,
};
pub use context::{
    // Definite assignment analysis (L0-critical/memory-safety/uninitialized)
    InitState,
    InitTracker,
    ModuleId,
    PartialInit,
    TypeContext,
    TypeEnv,
    TypeScheme,
    // Universe hierarchy tracking (Universe hierarchy: Type : Type1 : Type2 : ... preventing paradoxes, universe polymorphism via Level parameter — )
    UniverseConstraint,
    UniverseContext,
    UniverseSubstitution,
    UniverseVar,
};
pub use contracts::{
    ContractStats, PostconditionError, PostconditionValidator, PreconditionError,
    PreconditionValidator,
};
pub use implicit::{
    ConstraintSource, ImplicitArg, ImplicitConstraint, ImplicitContext, ImplicitElaborator,
    ImplicitResolver,
};
pub use infer::core::{apply_resolved_call_targets, PreludeSeed, ResolvedCommitState, SiblingPrelude};
pub use infer::{InferMode, InferResult, TypeChecker};
pub use module_context::{
    DependencyGraph, FunctionTypeInfo, InferenceState, ModuleContext, ModuleInferenceMetrics,
    ModuleTypeInference, TypeSource,
};
pub use subtype::Subtyping;
pub use ty::{
    // Dependent Types (Dependent types (future v2.0+): Pi types, Sigma types, equality types, universe hierarchy, dependent pattern matching, termination checking — )
    CoinductiveDestructor,
    EqConst,
    EqTerm,
    InductiveConstructor,
    PathConstructor,
    PathEndpoints,
    ProjComponent,
    Quantity,
    // Core types
    Substitution,
    Type,
    TypeVar,
    UniverseLevel,
};
pub use type_registry::TypeRegistry;
pub use unify::Unifier;

// Advanced features
pub use const_eval::{ConstEvalError, ConstEvaluator};
pub use dependent_match::{ConstructorRefinement, DependentPatternChecker, Motive};
pub use verum_common::ConstValue;
// Note: ContextChecker types from context_check with unique names to avoid conflict with di module
pub use advanced_protocol_errors::{
    CandidateInfo, GATArityError, GATWhereClauseError, GenerationMismatchError, ImplementId,
    NegativeSpecializationError, SpecializationAmbiguityError,
};
pub use advanced_protocols::{
    // Errors
    AdvancedProtocolError,
    AssociatedTypeGAT,
    AssociatedTypeKind,
    BinaryOp,
    // ConstValue is exported from const_eval module
    // GAT Support
    GATTypeParam,
    GATWhereClause,
    // GenRef
    GenRefType,
    GenerationPredicate,
    // Kind is exported from kind_inference module
    ProtocolBoundPolarity,
    // Refinement Integration
    RefinementConstraint,
    RefinementKind,
    RefinementPredicate as AdvancedRefinementPredicate,
    // Specialization
    SpecializationInfo,
    SpecializationLattice,
    // Variance is exported from variance module
};
pub use context_check::{
    AliasConflict,
    // Advanced context patterns - module-level alias validation: verifying @using module annotations don't conflict with function-level contexts
    AliasUsage,
    CallChainStep,
    // Advanced context patterns - call graph analysis: ensuring context requirements are satisfied transitively through all callees
    CallGraph,
    CallGraphNode,
    CallSiteInfo,
    ContextAccess,
    ContextChecker,
    ContextEnv as TwoLevelContextEnv, // Two-Level context environment (check-time)
    ContextPath,
    ContextRequirement as TwoLevelContextRequirement, // Two-Level context requirements (check-time)
    ContextSet,
    FunctionContextInfo,
    ModuleAliasRegistry,
    // Advanced context patterns - negative context verification: checking !Ctx constraints across transitive call chains
    NegativeContextViolation,
    TransitiveViolationInfo,
    build_negative_context_map,
    check_function_contexts,
    collect_context_accesses,
    validate_module_aliases,
    verify_direct_negative_contexts,
};
pub use integer_hierarchy::{
    CheckedOps, IntegerHierarchy, IntegerKind, OverflowMode, SaturatingOps, WrappingOps,
};
pub use kind_inference::{
    // HKT instantiation: applying type constructors to type arguments (e.g., List applied to Int gives List<Int>)
    HKTInstantiationResult,
    // Kind System
    Kind,
    Kind as KindType, // Alias for backward compatibility
    KindConstraint,
    KindError,
    KindInference,
    // Kind Inference
    KindInferer,
    KindSubstitution,
};
pub use projection::{
    DeferredProjection, Projection, ProjectionError, ProjectionResolver, ProjectionResult,
    check_associated_type_bound, parse_projection,
};
pub use protocol::{
    AssociatedConst, AssociatedType, ConformanceError, MethodResolution, MethodSource, Protocol,
    ProtocolBound, ProtocolChecker, ProtocolError, ProtocolImpl, ProtocolMethod,
    UnifiedProtocolError, VTable, VTableLayout, WhereClause,
};
pub use refinement::{
    CounterExample, NamedPredicate, RefinementChecker, RefinementConfig, RefinementError,
    RefinementErrorGenerator, RefinementPredicate, RefinementType, SmtBackend, SmtResult,
    VerificationCondition, VerificationResult, VerificationStats,
};
pub use refinement_diagnostics::{
    ConstraintEvaluation, ConstraintResult, ErrorContext, PredicateEvaluator, RefinementDiagnostic,
    RefinementDiagnosticBuilder, RefinementSource, Suggestion, SuggestionGenerator,
};
pub use send_sync::{
    SendSyncDerivation, register_send_sync_protocols, register_standard_send_sync_impls,
};
pub use variance::Variance;
// smt_backend::{BackendStats, Z3Backend, check_subsumption_smt} moved to
// verum_smt::refinement_backend::{BackendStats, RefinementZ3Backend, check_subsumption_smt}.
// Callers that want the full concrete SMT bridge should depend on verum_smt.

// New features (where clause disambiguation, type aliases, HKTs, existential types, type-level strings)
pub use affine::{AffineTracker, check_linear_modifier, check_resource_modifier};
pub use annotations::{
    AnnotationRegistry, ColdFunctionRegistry, MustHandleRegistry, OptimizationHint, ResultUsage,
};
pub use control_flow::{
    BasicBlock, BlockId, ControlFlowGraph, FlowSensitiveChecker, ResultInfo, ResultState,
    Statement, Terminator, VarId,
};
pub use where_clause::{DisambiguatedWhereClause, WhereClauseContext, WhereClauseKind};
// Note: DI module DependencyGraph renamed to avoid conflict with module_context::DependencyGraph
pub use computational_properties::{
    ComputationalProperty, PropertyInferenceContext, PropertySet, lift_ffi_function_to_properties,
};
pub use dependency_injection::{
    DITypeChecker,
    DependencyGraph as DIGraph, // Renamed to avoid conflict
    DependencyRef,
    InjectableMetadata,
    InjectableRegistry,
    Scope,
};
pub use literal_conversion::{LiteralConverter, LiteralProtocol};
pub use references::{CheckedRef, CheckedRefMut, UnsafeRef, UnsafeRefMut};

// Specialization - Specialization: more specific protocol implementations override general ones, with lattice-based specificity ordering
pub use specialization::{OverlapDetector, SpecializationValidationError, SpecializationValidator};

// Specialization Selection - Higher-kinded type (HKT) inference and specialization selection: kind inference for type constructors (Type -> Type), automatic selection of most specific specialization
// Note: ImplementId is exported from advanced_protocol_errors module
pub use specialization_selection::{
    CoherenceChecker, CoherenceViolation, NegativeBoundResult, SelectionStats, SpecializationError,
    SpecializationSelector,
};

// Context System (Dependency Injection) - Context system: capability-based dependency injection with "context" declarations, "using" requirements, "provide" injection, ~5-30ns runtime overhead via task-local storage
// Note: TypeParam renamed to avoid conflict with module_context::TypeParam
pub use di::{
    ContextDecl,
    ContextEnv,
    ContextError,
    ContextGroup,
    ContextGroupRegistry,
    ContextOperation,
    ContextProvider,
    ContextRef, // DI context requirements (runtime)
    ContextRequirement,
    GroupError,
    ProviderError,
    ProviderScope,
    SharedContextEnv,         // DI context environment (runtime)
    TypeParam as DITypeParam, // Renamed to avoid conflict
};

// Tensor Protocol - Tensor protocol: operations on Tensor<T, Shape> including element-wise ops, reductions, reshaping with compile-time shape validation
pub use tensor_protocol::{
    NestedArray, TensorLiteralValidator, create_from_tensor_literal_protocol,
    register_tensor_literal_protocol,
};

// Tensor Shape Checker - SIMD and tensor system: unified Tensor<T, Shape> type with compile-time shape validation, SIMD acceleration (SSE/AVX/NEON), auto-differentiation
pub use tensor_shape_checker::{TensorShapeChecker, TensorShapeError};

// SIMD Type Validation - SIMD type validation: verifying SIMD vector types match hardware capabilities and element type constraints
pub use simd::{
    MultiversionInfo, SimdCheckStats, SimdElementType, SimdErrorKind, SimdMaskInfo,
    SimdTargetFeature, SimdTypeChecker, SimdTypeError, SimdVecInfo, SimdWidth,
    TargetArch as SimdTargetArch,
};

// Staged Metaprogramming - N-level meta (meta(N) fn)
pub use stage_checker::{FunctionStageInfo, StageChecker, StageConfig, StageError, StageWarning};

// Dependent Type Integration - Dependent types (future v2.0+): Pi types, Sigma types, equality types, universe hierarchy, dependent pattern matching, termination checking
pub use dependent_helpers::{DependentTypeCheckerExt, enable_dependent_types, has_dependent_types};
pub use dependent_integration::{
    DependentTypeChecker, DependentTypeConstraint, DependentVerificationStats,
};
// SmtDependentTypeChecker moved to verum_smt::dependent_backend::SmtDependentTypeChecker.

// Termination Checking - Termination checking: ensuring recursive functions terminate via structural recursion on well-founded orderings
pub use termination::{TerminationChecker, TerminationError};

// Unified type error wrapper
pub use unified_type_error::UnifiedTypeError;

use thiserror::Error;
use verum_common::{Heap, List, Shared, Text};
use verum_diagnostics::{Diagnostic, DiagnosticBuilder};

/// The selected constructor and the argument count after filling defaults.
/// Keep these facts until rendering so two checks of the same application
/// can be recognized independently of the diagnostic's wording.
#[derive(Debug, PartialEq, Eq)]
pub struct TypeApplicationArity {
    pub constructor: Text,
    pub expected: usize,
    pub supplied: usize,
    pub span: verum_ast::Span,
}

impl std::fmt::Display for TypeApplicationArity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "type `{}` takes {} type argument(s), but {} {} supplied\n  \
             help: write `{}` on its own to name the unapplied type constructor",
            self.constructor,
            self.expected,
            self.supplied,
            if self.supplied == 1 { "was" } else { "were" },
            self.constructor,
        )
    }
}

/// Type checking errors.
/// Error codes follow Verum specification:
/// - E310-E319: Type system errors (mismatch, inference, etc.)
/// - E320-E329: Memory safety errors (stack overflow, etc.)
/// - E400-E409: Semantic errors (type confusion, invalid cast)
/// - E500-E509: Concurrency errors (data race, Send/Sync)
#[derive(Debug, Error)]
pub enum TypeError {
    #[error("Analysis cancelled or deadline exceeded; no verdict is available")]
    AnalysisCancelled,

    /// LANGUAGE LAWS E430/E431/E432 (docs/architecture/
    /// language-law-visibility-and-boolean-clarity.md). One variant for
    /// the whole family — the code rides in the payload so the strict
    /// mode reuses one renderer and the warn mode prints the same text.
    #[error("{code}: {message}")]
    LanguageLaw {
        code: &'static str,
        message: String,
        help: String,
        span: verum_ast::span::Span,
    },

    #[error("Type mismatch: expected '{expected}', found '{actual}'")]
    Mismatch {
        expected: Text,
        actual: Text,
        span: verum_ast::span::Span,
    },

    #[error("{0}")]
    TypeArgumentCount(TypeApplicationArity),

    #[error("cannot infer type for lambda without annotation")]
    CannotInferLambda { span: verum_ast::span::Span },

    #[error(
        "dependent type family '{family}' declares {declared} value parameter(s) \
         but this application supplies {supplied}"
    )]
    DependentValueArgArityMismatch {
        family: Text,
        declared: usize,
        supplied: usize,
        span: verum_ast::span::Span,
    },

    #[error("infinite type: {var} = {ty}")]
    InfiniteType {
        var: Text,
        ty: Text,
        span: verum_ast::span::Span,
    },

    #[error("unbound variable: {name}")]
    UnboundVariable {
        name: Text,
        span: verum_ast::span::Span,
    },

    #[error("not a function type: {ty}")]
    NotAFunction {
        ty: Text,
        span: verum_ast::span::Span,
    },

    #[error(
        "Type mismatch: if-expression branches have incompatible types: then has '{then_ty}', else has '{else_ty}'"
    )]
    BranchMismatch {
        then_ty: Text,
        else_ty: Text,
        span: verum_ast::span::Span,
    },

    #[error("{message}")]
    InvalidIndex {
        message: Text,
        span: verum_ast::span::Span,
    },

    #[error("Protocol constraint not satisfied: '{ty}' does not implement '{protocol}'")]
    ProtocolNotSatisfied {
        ty: Text,
        protocol: Text,
        span: verum_ast::span::Span,
    },

    #[error("refinement constraint not satisfied: {predicate}")]
    RefinementFailed {
        predicate: Text,
        span: verum_ast::span::Span,
    },

    #[error("invalid refinement predicate: {message}")]
    RefinementPredicateInvalid {
        message: Text,
        span: verum_ast::span::Span,
    },

    #[error("context not allowed: {context}")]
    ContextNotAllowed {
        context: Text,
        span: verum_ast::span::Span,
    },

    #[error("const generic mismatch: expected {expected}, found {actual}")]
    ConstMismatch {
        expected: Text,
        actual: Text,
        span: verum_ast::span::Span,
    },

    #[error("ambiguous type: cannot infer without more context")]
    AmbiguousType { span: verum_ast::span::Span },

    #[error("affine type violation: {ty} used more than once")]
    AffineViolation {
        ty: Text,
        first_use: verum_ast::span::Span,
        second_use: verum_ast::span::Span,
    },

    /// Visibility error - attempting to access a private item from outside its module
    /// Visibility control: private (default), public (pub), cog-public (internal), module-scoped pub(module) — Visibility
    #[error("visibility error: '{name}' is {visibility} in module '{module_path}'")]
    VisibilityError {
        name: Text,
        visibility: Text,
        module_path: Text,
        span: verum_ast::span::Span,
        /// Identifier in the selected live declaration, when its source is available.
        declaration_span: Option<verum_ast::Span>,
    },

    /// Ambiguous name error - the same name is imported from multiple modules
    /// Name resolution across modules: qualified paths, import disambiguation, re-exports, path resolution in imports — Import Ambiguity
    #[error("ambiguous name: '{name}' is imported from multiple modules: {sources}")]
    AmbiguousName {
        name: Text,
        sources: Text,
        span: verum_ast::span::Span,
    },

    /// Circular constant dependency error - constants cannot depend on each other cyclically
    /// Constant initialization ordering: topological sort of dependencies, cycle detection for const declarations — Constant Initialization Order
    #[error("circular constant dependency: {cycle_path}")]
    CircularConstantDependency {
        /// The cycle path, e.g., "VALUE_A -> VALUE_B -> VALUE_A"
        cycle_path: Text,
        /// The constants involved in the cycle
        constants_in_cycle: List<Text>,
        span: verum_ast::span::Span,
    },

    #[error("linear type violation: `{ty}` not used exactly once (used {usage_count} times)")]
    LinearViolation {
        ty: Text,
        usage_count: usize,
        span: verum_ast::span::Span,
    },

    #[error("value `{name}` used after move (moved at {moved_at}, used at {used_at})")]
    MovedValueUsed {
        name: Text,
        moved_at: verum_ast::span::Span,
        used_at: verum_ast::span::Span,
    },

    #[error("affine value `{name}` cannot be used in loop (would be moved multiple times)")]
    AffineValueInLoop {
        name: Text,
        binding_span: verum_ast::span::Span,
        use_span: verum_ast::span::Span,
    },

    #[error("value `{name}` used after partial move (field `{moved_field}` was moved)")]
    PartiallyMovedValue {
        name: Text,
        moved_field: Text,
        moved_at: verum_ast::span::Span,
        used_at: verum_ast::span::Span,
    },

    /// Linear value must be consumed exactly once but was not used.
    /// Type system improvements: refinement evidence tracking, flow-sensitive propagation, prototype mode — Section 6 (Linear Types)
    #[error("linear value `{name}` must be consumed exactly once but was not used")]
    LinearNotConsumed {
        name: Text,
        binding_span: verum_ast::span::Span,
        scope_end: verum_ast::span::Span,
    },

    // Context System errors (Two-Level Model)
    #[error("missing context: {context}")]
    MissingContext {
        context: Text,
        span: verum_ast::span::Span,
    },

    #[error("undefined context: {name}")]
    UndefinedContext {
        name: Text,
        span: verum_ast::span::Span,
    },

    /// E808: Duplicate provide for same context in same scope
    /// Context requirements: functions declare needed contexts with "using [Ctx1, Ctx2]" after return type, callers must provide all — Provide Statements
    #[error("duplicate provide for context '{context}' in same scope")]
    DuplicateProvide {
        context: Text,
        span: verum_ast::span::Span,
    },

    #[error("undefined context method: {context}.{method}")]
    UndefinedContextMethod {
        context: Text,
        method: Text,
        span: verum_ast::span::Span,
    },

    #[error("invalid sub-context: {context}.{sub_context}")]
    InvalidSubContext {
        context: Text,
        sub_context: Text,
        available: List<Text>,
        span: verum_ast::span::Span,
    },

    #[error("context mismatch: expected {expected}, found {actual}")]
    ContextMismatch {
        expected: Text,
        actual: Text,
        span: verum_ast::span::Span,
    },

    #[error("context propagation error: function requires {context} but caller doesn't provide it")]
    ContextPropagationError {
        context: Text,
        callee: Text,
        span: verum_ast::span::Span,
    },

    // Negative Context errors (Advanced context patterns (negative contexts, call graph verification, module aliases))
    // Context declaration: "context Name { ... }" with method signatures, contexts are NOT types (separate namespace) — 1.4 - Negative Contexts
    #[error("excluded context violation: cannot use `{context}` which is explicitly excluded")]
    ExcludedContextViolation {
        context: Text,
        span: verum_ast::span::Span,
    },

    #[error(
        "transitive negative context violation: calling `{callee}` uses excluded context `{excluded_context}`"
    )]
    TransitiveNegativeContextViolation {
        excluded_context: Text,
        callee: Text,
        span: verum_ast::span::Span,
    },

    /// Direct negative context violation (E611)
    /// Function body directly accesses a context that is excluded in the signature.
    ///
    /// Context declaration: "context Name { ... }" with method signatures, contexts are NOT types (separate namespace) — 1.4 - Negative Contexts
    ///
    /// Example:
    /// ```verum
    /// fn pure_compute() using [!Database] {
    ///  Database.query(...); // E611: Direct violation
    /// }
    /// ```
    #[error(
        "direct negative context violation: `{context}` is accessed but excluded via `!{context}`"
    )]
    DirectNegativeContextViolation {
        /// The excluded context that was directly accessed
        context: Text,
        /// Function where the violation occurred
        function_name: Text,
        /// Location of the direct access
        usage_span: verum_ast::span::Span,
        /// Location of the negative constraint declaration
        declaration_span: verum_ast::span::Span,
    },

    /// Context alias conflict within a module (E612)
    /// Two functions in the same module use the same alias for different contexts.
    ///
    /// Context declaration: "context Name { ... }" with method signatures, contexts are NOT types (separate namespace) — 1.2 - Aliased Contexts
    ///
    /// Example:
    /// ```verum
    /// fn migrate() using [Database as primary] { ... }
    /// fn verify() using [Cache as primary] { ... } // E612: Alias 'primary' conflicts
    /// ```
    #[error("context alias conflict: alias `{alias}` used for different contexts")]
    ContextAliasConflict {
        /// The conflicting alias name
        alias: Text,
        /// First context using this alias
        first_context: Text,
        /// First function using this alias
        first_function: Text,
        /// Location of the first usage
        first_span: verum_ast::span::Span,
        /// Second context using this alias
        second_context: Text,
        /// Second function using this alias
        second_function: Text,
        /// Location of the second usage
        second_span: verum_ast::span::Span,
    },

    #[error("invalid cast: cannot cast {from} to {to}")]
    InvalidCast {
        from: Text,
        to: Text,
        reason: Text,
        span: verum_ast::span::Span,
    },

    #[error("cannot infer the receiver type for method `{method}`")]
    UnresolvedMethodReceiver {
        method: Text,
        span: verum_ast::span::Span,
    },

    #[error("method `{method}` not found for type `{ty}`")]
    MethodNotFound {
        ty: Text,
        method: Text,
        span: verum_ast::span::Span,
        did_you_mean: Option<Text>,
        /// The receiver HAS a field of this name holding a function, and
        /// this is its rendered type (T1037).  A bare `x.f(a)` is a
        /// method call; calling a function-typed field needs `(x.f)(a)`.
        /// Without this channel the diagnostic told the author to check
        /// their spelling while the compiler could already see the field.
        field_fn: Option<Text>,
    },

    /// Capability violation - method requires a capability not available in the restricted type.
    ///
    /// Type system improvements: refinement evidence tracking, flow-sensitive propagation, prototype mode — Section 12 - Capability Attenuation as Types
    ///
    /// Example:
    /// ```verum
    /// fn analyze(db: Database with [Read]) -> Stats {
    ///  db.query("SELECT * FROM users"); // OK - query requires Read
    ///  db.delete("DELETE FROM users"); // ERROR - delete requires Write
    /// }
    /// ```
    #[error(
        "method `{method}` on `{type_name}` requires `{required_capability}` capability but only [{available_capabilities:?}] are available"
    )]
    CapabilityViolation {
        /// Method name that was called
        method: Text,
        /// Type name with capability restrictions
        type_name: Text,
        /// The capability required by this method
        required_capability: Text,
        /// Capabilities available on this value
        available_capabilities: List<Text>,
        span: verum_ast::span::Span,
    },

    #[error(
        "method `{method}` requires protocol `{protocol}` but type `{ty}` does not implement it"
    )]
    ProtocolNotImplemented {
        ty: Text,
        protocol: Text,
        method: Text,
        span: verum_ast::span::Span,
    },

    #[error("wrong number of arguments for method `{method}`: expected {expected}, found {actual}")]
    WrongArgCount {
        method: Text,
        expected: usize,
        actual: usize,
        span: verum_ast::span::Span,
    },

    #[error("ambiguous method call: `{method}` could refer to multiple protocols")]
    AmbiguousMethod {
        method: Text,
        candidates: List<Text>,
        span: verum_ast::span::Span,
    },

    // Module system errors
    // Name resolution across modules: qualified paths, import disambiguation, re-exports, path resolution in imports — Name resolution errors
    #[error("type not found: {name}")]
    TypeNotFound {
        name: Text,
        span: verum_ast::span::Span,
    },

    #[error("`{name}` is not a type (it is a {actual_kind})")]
    NotAType {
        name: Text,
        actual_kind: Text,
        span: verum_ast::span::Span,
    },

    // Try operator (?) errors. Keep full type and diagnostic payloads indirect:
    // the largest error variant also sizes every successful Result<Type>.
    // E0204 Multiple conversion paths: when try (?) operator finds multiple From implementations for error conversion, requiring explicit disambiguation — Specialized Diagnostics
    #[error("cannot use '?' operator outside of function context")]
    TryOperatorOutsideFunction { span: verum_ast::span::Span },

    #[error("cannot use '?' on non-Result/Maybe type")]
    TryOnNonResult {
        ty: Heap<Type>,
        span: verum_ast::span::Span,
    },

    #[error("'?' operator error type mismatch")]
    TryOperatorMismatch {
        expr_type: Heap<Type>,
        return_type: Heap<Type>,
        span: verum_ast::span::Span,
    },

    #[error("type mismatch in '?' operator: cannot convert {inner_error} to {outer_error}")]
    ResultTypeMismatch {
        inner_error: Text,
        outer_error: Text,
        span: verum_ast::span::Span,
        diagnostic: Heap<verum_diagnostics::Diagnostic>,
    },

    #[error("multiple conversion paths from {from_type} to {to_type}")]
    MultipleConversionPaths {
        from_type: Text,
        to_type: Text,
        paths: List<Text>,
        span: verum_ast::span::Span,
        diagnostic: Heap<verum_diagnostics::Diagnostic>,
    },

    #[error("cannot use '?' operator in function returning {function_return_type}")]
    TryInNonResultContext {
        expr_type: Text,
        function_return_type: Text,
        span: verum_ast::span::Span,
        diagnostic: Heap<verum_diagnostics::Diagnostic>,
    },

    #[error("type {ty} is not Result or Maybe")]
    NotResultOrMaybe {
        ty: Text,
        span: verum_ast::span::Span,
    },

    // Two-pass type resolution errors
    #[error("cyclic type definition detected: {cycle_path}")]
    TypeCycle {
        /// The cycle path, e.g., "A -> B -> C -> A"
        cycle_path: Text,
        /// The types involved in the cycle
        types_in_cycle: List<Text>,
        span: verum_ast::span::Span,
    },

    /// Error: a `mount` / glob / re-export expansion re-entered a module
    /// that was already being expanded on the same call stack.
    ///
    /// The canonical triggers are:
    ///  * `module core.X; mount core.*;` combined with a sibling
    ///  `public mount core.X.sub;` — the glob pulls `core.X` back
    ///  into its own expansion.
    ///  * `public mount .foo;` / `public mount .bar;` chains that
    ///  re-export an item through a ring of siblings.
    ///
    /// Without this guard the expansion recursed unbounded and blew
    /// the stack as a SIGBUS. Cycles are almost always programmer
    /// error, so we surface them as a hard diagnostic (`E0811`) rather
    /// than silently breaking and losing the signal.
    #[error("import cycle detected: module '{cycle_path}' cycles through mount expansion")]
    ImportCycle {
        /// The cycle path, e.g., "core.action -> core.action.primitives -> core.action"
        cycle_path: Text,
        /// The module paths involved in the cycle, in visit order.
        modules_in_cycle: List<Text>,
        span: verum_ast::span::Span,
    },

    #[error("unresolved type placeholder: {name}")]
    UnresolvedPlaceholder {
        name: Text,
        span: verum_ast::span::Span,
    },

    #[error("type `{name}` is not yet fully defined (forward reference in same declaration)")]
    IncompleteTypeReference {
        name: Text,
        span: verum_ast::span::Span,
    },

    /// Error: Protocol used in `using [...]` clause is not a context protocol.
    ///
    /// Verum distinguishes between:
    /// - **Constraint protocols**: Used in `where T: Protocol` bounds
    /// - **Context protocols**: Used in `using [Protocol]` dependency injection clauses
    ///
    /// A context protocol must be declared with the `context` modifier:
    /// ```verum
    /// context protocol Database { ... } // Can be used in `using [Database]`
    /// protocol Comparable { ... } // Can only be used in `where T: Comparable`
    /// ```
    ///
    /// Context type system integration: context requirements tracked in function types, checked at call sites — Context Protocol Validation
    #[error("protocol '{name}' cannot be used as a context")]
    NonContextProtocolInUsing {
        /// Name of the protocol that was incorrectly used in a using clause
        name: Text,
        /// Source location of the using clause
        span: verum_ast::span::Span,
    },

    // ========== Advanced type syntax errors: malformed HKTs, invalid associated type projections, existential type misuse ==========
    /// Existential type escapes its scope
    ///
    /// Existential types: hiding concrete types behind protocol bounds (impl Protocol return types) — Existential Types
    ///
    /// Existential types are opaque - their concrete type cannot escape
    /// the scope where they are unpacked.
    #[error("existential type escapes its scope: {skolem_name} cannot be used outside")]
    ExistentialEscape {
        /// The skolem constant that escaped
        skolem_name: Text,
        /// Where the existential was unpacked
        unpacking_span: verum_ast::span::Span,
        /// Where it escaped
        escape_span: verum_ast::span::Span,
    },

    /// Existential bound not satisfied
    ///
    /// When packing an existential type, the witness must satisfy all bounds.
    #[error("existential bound not satisfied: {witness_type} does not implement {protocol}")]
    ExistentialBoundNotSatisfied {
        witness_type: Text,
        protocol: Text,
        span: verum_ast::span::Span,
    },

    /// Kind mismatch in higher-kinded type application
    ///
    /// Higher-kinded types (HKTs): type constructors as first-class entities, kind inference (Type -> Type), HKT instantiation — Higher-Kinded Types
    #[error("kind mismatch: expected {expected_kind}, found {actual_kind}")]
    KindMismatch {
        expected_kind: Text,
        actual_kind: Text,
        type_name: Text,
        span: verum_ast::span::Span,
    },

    /// Wrong arity for type constructor
    ///
    /// E.g., using `List` where `Map` (2 args) is expected
    #[error("type constructor '{name}' has arity {actual_arity}, expected {expected_arity}")]
    TypeConstructorArityMismatch {
        name: Text,
        expected_arity: usize,
        actual_arity: usize,
        span: verum_ast::span::Span,
    },

    /// Cannot resolve associated type projection
    ///
    /// Associated type bounds: constraining associated types in where clauses (where T.Item: Display) — Associated Type Bounds
    #[error("cannot resolve associated type '{assoc_name}' for type '{base_type}'")]
    CannotResolveAssociatedType {
        base_type: Text,
        assoc_name: Text,
        reason: Text,
        span: verum_ast::span::Span,
    },

    /// Ambiguous associated type - multiple implementations provide it
    #[error("ambiguous associated type '{assoc_name}': multiple implementations for '{base_type}'")]
    AmbiguousAssociatedType {
        base_type: Text,
        assoc_name: Text,
        candidates: List<Text>,
        span: verum_ast::span::Span,
    },

    /// Negative bound violated - type implements a forbidden protocol
    ///
    /// Multi-protocol bounds: combining multiple protocol constraints (T: Display + Debug) — Negative Bounds
    #[error("negative bound violated: {ty} implements {protocol}, but {protocol} is forbidden")]
    NegativeBoundViolated {
        ty: Text,
        protocol: Text,
        span: verum_ast::span::Span,
    },

    /// Specialization overlap due to negative bounds conflict
    #[error("specialization overlap: implementations conflict for type '{ty}'")]
    SpecializationOverlap {
        ty: Text,
        impl1: Text,
        impl2: Text,
        span: verum_ast::span::Span,
    },

    /// HKT protocol bound not satisfied
    #[error("higher-kinded bound not satisfied: {type_constructor} does not implement {protocol}")]
    HKTBoundNotSatisfied {
        type_constructor: Text,
        protocol: Text,
        span: verum_ast::span::Span,
    },

    // ========== Definite Assignment Analysis Errors (E201) ==========
    // Spec: L0-critical/memory-safety/uninitialized - Compile-time detection of partial initialization
    /// Use of completely uninitialized variable
    ///
    /// Detected when a variable declared without initializer is used before any assignment.
    ///
    /// Example:
    /// ```verum
    /// let x: Int;
    /// print(x); // E201: Use of uninitialized variable 'x'
    /// ```
    #[error("use of uninitialized variable '{name}'")]
    UseOfUninitializedVariable {
        /// Name of the uninitialized variable
        name: Text,
        /// Location where the variable is used
        span: verum_ast::span::Span,
    },

    /// Use of partially initialized compound variable
    ///
    /// Detected when a tuple, array, or struct has some but not all elements/fields initialized.
    ///
    /// Example:
    /// ```verum
    /// let tuple: (Int, Int, Int);
    /// tuple.0 = 1;
    /// tuple.1 = 2;
    /// // tuple.2 not initialized
    /// let sum = tuple.0 + tuple.1 + tuple.2; // E201: Partially initialized variable
    /// ```
    #[error("use of partially initialized variable '{name}' (missing: {missing})")]
    PartiallyInitializedVariable {
        /// Name of the partially initialized variable
        name: Text,
        /// Description of missing initialization (e.g., "field 'age'" or "element 2")
        missing: Text,
        /// Location where the variable is used
        span: verum_ast::span::Span,
    },

    /// Access to uninitialized struct field
    ///
    /// Example:
    /// ```verum
    /// let mut person: Person;
    /// person.name = "Alice";
    /// // person.age not initialized
    /// print(person.age); // E201: Field 'age' is not initialized
    /// ```
    #[error("field '{field}' of variable '{var}' is not initialized")]
    UninitializedField {
        /// Variable name
        var: Text,
        /// Uninitialized field name
        field: Text,
        /// Location of the access
        span: verum_ast::span::Span,
    },

    /// Access to uninitialized array element
    ///
    /// Example:
    /// ```verum
    /// let mut arr: [Int; 5];
    /// arr[0] = 10;
    /// arr[1] = 20;
    /// let val = arr[2]; // E201: Array element at index 2 is not initialized
    /// ```
    #[error("array element at index {index} of '{var}' is not initialized")]
    UninitializedArrayElement {
        /// Variable name
        var: Text,
        /// Uninitialized index
        index: usize,
        /// Location of the access
        span: verum_ast::span::Span,
    },

    /// Access to uninitialized tuple element
    ///
    /// Example:
    /// ```verum
    /// let mut tuple: (Int, Int, Int);
    /// tuple.0 = 1;
    /// tuple.1 = 2;
    /// let val = tuple.2; // E201: Tuple element 2 is not initialized
    /// ```
    #[error("tuple element {index} of '{var}' is not initialized")]
    UninitializedTupleElement {
        /// Variable name
        var: Text,
        /// Uninitialized index
        index: usize,
        /// Location of the access
        span: verum_ast::span::Span,
    },

    /// Iteration over partially initialized array
    ///
    /// Example:
    /// ```verum
    /// let mut arr: [Int; 5];
    /// arr[0] = 10;
    /// for elem in arr { ... } // E201: Cannot iterate over partially initialized array
    /// ```
    #[error("cannot iterate over partially initialized array '{var}'")]
    IterationOverPartialArray {
        /// Variable name
        var: Text,
        /// Missing indices
        missing_indices: List<usize>,
        /// Location of the for loop
        span: verum_ast::span::Span,
    },

    // Reference Aliasing Errors
    // Reference safety invariants: managed refs validated at dereference, checked refs proven safe at compile time, unsafe refs unchecked — Borrow Rules
    /// Borrow conflict: attempting to create conflicting borrows
    ///
    /// Example:
    /// ```verum
    /// let mut x = 42;
    /// let r1 = &mut x; // Mutable borrow
    /// let r2 = &x; // E310: Cannot borrow `x` as immutable because it's already mutably borrowed
    /// ```
    #[error("cannot borrow `{var}` - conflicting borrows")]
    BorrowConflict {
        /// Variable being borrowed
        var: Text,
        /// Span of existing borrow
        existing_borrow_span: verum_ast::span::Span,
        /// Whether existing borrow is mutable
        existing_is_mut: bool,
        /// Span of new borrow attempt
        new_borrow_span: verum_ast::span::Span,
        /// Whether new borrow is mutable
        new_is_mut: bool,
    },

    /// Field-level borrow conflict: attempting to borrow a field while another borrow conflicts
    ///
    /// Example:
    /// ```verum
    /// let mut point = Point { x: 1, y: 2 };
    /// let rx = &mut point.x;
    /// let rp = &mut point; // E311: Cannot borrow `point` while field `x` is borrowed
    /// ```
    #[error("cannot borrow `{var}` because field `{field}` is already borrowed")]
    FieldBorrowConflict {
        /// Variable being borrowed
        var: Text,
        /// Field that's already borrowed
        field: Text,
        /// Span of existing field borrow
        existing_span: verum_ast::span::Span,
        /// Span of new borrow attempt
        new_span: verum_ast::span::Span,
    },

    /// Dangling reference: reference outlives its referent
    ///
    /// Example:
    /// ```verum
    /// fn get_ref() -> &Int {
    ///  let x = 42;
    ///  &x // E312: `x` does not live long enough
    /// }
    /// ```
    #[error("`{var}` does not live long enough - reference outlives referent")]
    DanglingReference {
        /// Variable that doesn't live long enough
        var: Text,
        /// Span of the reference creation
        ref_span: verum_ast::span::Span,
        /// Independently located end of the referent's lifetime, when known.
        drop_span: Option<verum_ast::Span>,
    },

    /// A read of a loan-bearing value after a write of unknown provenance.
    #[error("cannot establish the lifetime of references stored in `{place}` after a possible write")]
    UnverifiedPayloadLoan {
        place: Text,
        read_span: verum_ast::Span,
        write_span: verum_ast::Span,
    },

    /// &checked reference may escape through function call
    ///
    /// Example:
    /// ```verum
    /// fn capture(r: &Int) -> &Int { r }
    /// fn main() {
    ///  let local = 42;
    ///  let checked_ref: &checked Int = &checked local;
    ///  capture(checked_ref); // E310: checked ref may escape
    /// }
    /// ```
    #[error("`&checked` reference to `{var}` may escape through function call")]
    CheckedRefEscape {
        /// Variable being referenced
        var: Text,
        /// Span of the escaping reference argument
        span: verum_ast::span::Span,
    },

    /// Cannot move while borrowed
    ///
    /// Example:
    /// ```verum
    /// let x = vec![1, 2, 3];
    /// let r = &x;
    /// let y = x; // E313: Cannot move `x` while it is borrowed
    /// println("{:?}", r);
    /// ```
    #[error("cannot move `{var}` while it is borrowed")]
    MoveWhileBorrowed {
        /// Variable being moved
        var: Text,
        /// Span of the move
        move_span: verum_ast::span::Span,
        /// Span of the active borrow
        borrow_span: verum_ast::span::Span,
    },

    /// Cannot assign while borrowed
    ///
    /// Example:
    /// ```verum
    /// let mut x = 42;
    /// let r = &x;
    /// x = 100; // E314: Cannot assign to `x` while it is borrowed
    /// println("{}", r);
    /// ```
    #[error("cannot assign to `{var}` while it is borrowed")]
    AssignWhileBorrowed {
        /// Variable being assigned
        var: Text,
        /// Span of the assignment
        assign_span: verum_ast::span::Span,
        /// Span of the active borrow
        borrow_span: verum_ast::span::Span,
    },

    // =====================================================================
    // Stack Safety Errors (E320-E329)
    // Spec: L0-critical/memory-safety/buffer_overflow/no_stack_overflow
    // =====================================================================
    /// Stack allocation exceeds safe limit (E320)
    ///
    /// Verum prevents stack overflow by enforcing limits on stack-allocated data.
    /// Arrays and large structs should use heap allocation (Heap<T> or List<T>).
    ///
    /// Example:
    /// ```verum
    /// fn bad() {
    ///  let huge: [Int; 134_217_728] = [0; 134_217_728]; // E320
    /// }
    /// ```
    #[error("stack allocation exceeds safe limit ({size} bytes exceeds {limit} byte limit)")]
    StackAllocationExceedsLimit {
        /// Size of the attempted allocation in bytes
        size: u64,
        /// Maximum allowed stack allocation
        limit: u64,
        /// Span of the allocation
        span: verum_ast::span::Span,
    },

    /// Potential stack overflow from unbounded recursion (E321)
    ///
    /// Verum detects functions that may recurse infinitely without a base case.
    /// Use @allow(unbounded_recursion) for intentionally unbounded recursion.
    ///
    /// Example:
    /// ```verum
    /// fn infinite(n: Int) -> Int {
    ///  infinite(n + 1) // E321: no base case, unbounded recursion
    /// }
    /// ```
    #[error("potential stack overflow from unbounded recursion in function `{func_name}`")]
    UnboundedRecursionDetected {
        /// Name of the recursive function
        func_name: Text,
        /// Span of the recursive call
        span: verum_ast::span::Span,
        /// Optional: functions involved in mutual recursion cycle
        cycle: List<Text>,
        /// What the author is owed instead of the generic wording: when the
        /// function DECLARED a `decreases` measure, the refusal is about
        /// that measure, not about a stack the author never mentioned
        /// (T1026). Every termination error used to be flattened into the
        /// generic message at the mapping boundary, so an author who wrote
        /// `decreases n` was told "potential stack overflow".
        detail: Option<Text>,
    },

    // =====================================================================
    // Import Resolution Errors (E401-E409)
    // Import and re-export system: "mount module.{item1, item2}" for imports, pub use for re-exports, glob imports — Import Resolution
    // =====================================================================
    /// Imported item not found in module (E401)
    ///
    /// The specified item does not exist in the target module's exports.
    /// This is a compile-time error that prevents building incorrect code.
    ///
    /// Example:
    /// ```verum
    /// import core.{size_of}; // E401: `size_of` not found in module `core`
    /// ```
    #[error("cannot find `{item_name}` in module `{module_path}`")]
    ImportItemNotFound {
        /// Name of the item that was not found
        item_name: Text,
        /// Path of the module being imported from
        module_path: Text,
        /// Available exports in the module (for suggestions)
        available_items: Shared<List<Text>>,
        /// Modules that DO export this name.
        ///
        /// A mount naming the wrong module is the common shape — the
        /// item exists, one module over. Listing the ten exports the
        /// named module happens to have alphabetically first answers a
        /// question nobody asked; saying WHERE the name lives turns a
        /// dead end into an edit.
        declared_in: List<Text>,
        /// Span of the import statement
        span: verum_ast::span::Span,
    },

    /// Module not found during import resolution (E402)
    ///
    /// The specified module path does not correspond to any known module.
    ///
    /// Example:
    /// ```verum
    /// import nonexistent.module.{Item}; // E402: module `nonexistent.module` not found
    /// ```
    #[error("module `{module_path}` not found")]
    ImportModuleNotFound {
        /// Path of the module that was not found
        module_path: Text,
        /// Candidate module paths, ranked only when rendering a diagnostic.
        available_modules: List<Text>,
        /// Resolution context, separate from module-name candidates.
        notes: List<Text>,
        /// Span of the import statement
        span: verum_ast::span::Span,
    },

    /// Undefined function call (E403)
    ///
    /// A function is called but not defined or imported in the current scope.
    /// This ensures all function calls can be resolved at compile time.
    ///
    /// Example:
    /// ```verum
    /// fn main() {
    ///  unknown_function(); // E403: undefined function `unknown_function`
    /// }
    /// ```
    #[error("undefined function `{func_name}`")]
    UndefinedFunction {
        /// Name of the undefined function
        func_name: Text,
        /// Similar function names (for suggestions)
        similar_functions: List<Text>,
        /// Span of the function call
        span: verum_ast::span::Span,
    },

    /// An opcode selector cannot be resolved by source-level VBC dispatch.
    #[error("{message}")]
    InvalidVbcOperation {
        /// Description of the offending selector.
        message: Text,
        /// Suggested spelling or migration guidance.
        help: Text,
        /// Exact selector expression.
        span: verum_ast::span::Span,
    },

    /// An explicitly unavailable operation selected by a call or function reference.
    #[error("function `{name}` requires operation `{operation}`, unavailable in this runtime")]
    UnavailableRuntimeOperation {
        /// Name from the selected declaration, independent of import aliases.
        name: Text,
        /// Availability label from the declaration.
        operation: Text,
        /// Client use site.
        span: verum_ast::span::Span,
    },

    /// Impure meta function (E501)
    ///
    /// Meta functions (`meta fn`) must be pure - they run at compile-time and
    /// cannot have side effects. This error is raised when a meta function's
    /// body contains impure operations.
    ///
    /// Meta function purity: meta functions are implicitly pure (no IO, no mutation of non-meta state) — Meta functions are implicitly pure
    ///
    /// Example:
    /// ```verum
    /// meta fn bad_meta() {
    ///  print("hello"); // E501: meta function cannot have IO
    /// }
    /// ```
    #[error("meta function `{func_name}` must be pure but has side effects: {properties}")]
    ImpureMetaFunction {
        /// Name of the meta function
        func_name: Text,
        /// The impure properties detected (e.g., "IO, Mutates")
        properties: Text,
        /// Span of the function declaration
        span: verum_ast::span::Span,
    },

    /// Invalid meta context usage error.
    ///
    /// Meta functions (`meta fn`) can only use compiler-provided meta contexts,
    /// not runtime contexts like Database, Logger, etc.
    ///
    /// Meta contexts: meta functions have restricted context access (only compile-time-safe contexts) — Meta contexts
    ///
    /// Example:
    /// ```verum
    /// // Invalid: Database is a runtime context
    /// meta fn bad() using Database { // E502
    ///  ...
    /// }
    ///
    /// // Valid: TypeInfo is a meta context
    /// meta fn good<T>() using TypeInfo {
    ///  TypeInfo.fields_of::<T>()
    /// }
    /// ```
    #[error(
        "E502: meta function `{func_name}` uses runtime context(s) {invalid_contexts} which is/are not available at compile-time"
    )]
    InvalidMetaContext {
        /// Name of the meta function
        func_name: Text,
        /// Invalid context names (comma-separated)
        invalid_contexts: Text,
        /// Span of the using clause
        span: verum_ast::span::Span,
    },

    /// Pure function purity violation (E503).
    ///
    /// A function declared with the `pure` modifier has side effects
    /// in its body that violate purity guarantees.
    ///
    /// Pure functions must not:
    /// - Perform IO operations
    /// - Mutate external state
    /// - Use async operations
    /// - Access external state (reads/writes)
    /// - Call FFI functions
    /// - Spawn concurrent tasks
    ///
    /// Example:
    /// ```verum
    /// pure fn bad(x: Int) -> Int {
    ///  print(f"Value: {x}"); // E503: IO side effect in pure function
    ///  x
    /// }
    /// ```
    #[error("pure function `{func_name}` has side effects: {properties}")]
    ImpurePureFunction {
        /// Name of the pure function
        func_name: Text,
        /// The impure properties detected (e.g., "IO, Mutates")
        properties: Text,
        /// Span of the function declaration
        span: verum_ast::span::Span,
    },

    /// Async property enforcement (E504).
    ///
    /// An async function's body uses `.await` or other async constructs
    /// but the function is not declared `async`, or vice versa:
    /// a function declared `async` has no async operations in its body (warning).
    ///
    /// Example:
    /// ```verum
    /// fn bad() -> Int {
    ///  some_async_call().await // E504: await in non-async function
    /// }
    /// ```
    #[error("{message}")]
    AsyncPropertyViolation {
        /// Description of the violation
        message: Text,
        /// Span of the function or expression
        span: verum_ast::span::Span,
    },

    /// A META ARGUMENT violates the refinement its parameter declares
    /// (E506).
    ///
    /// The point of a refinement on a compile-time parameter is that the
    /// check is compile-time, so a width that is not one of the widths
    /// the type admits is not a type:
    ///
    /// ```verum
    /// type Digest<N: meta USize {it == 32 || it == 64}> is
    ///     { bytes: [Byte; N] };
    ///
    /// let d: Digest<5> = …;   // E506
    /// ```
    ///
    /// Only arguments that evaluate at compile time are judged; a
    /// symbolic one is left alone, because a refusal has to be a fact
    /// about a value.
    #[error("meta argument {position} of `{type_name}` violates its refinement: `{argument}` does not satisfy `{predicate}`")]
    MetaRefinementViolation {
        /// The type whose parameter was violated.
        type_name: Text,
        /// 1-based position of the offending argument.
        position: usize,
        /// The argument, as written.
        argument: Text,
        /// The predicate it fails.
        predicate: Text,
        /// Span of the type reference.
        span: verum_ast::span::Span,
    },

    // =========================================================================
    // Coinductive / Productivity Errors (E505)
    // =========================================================================
    /// Non-productive corecursive function (E505).
    ///
    /// A function declared with the `cofix` modifier has at least one
    /// recursive self-call that is NOT guarded by a coinductive constructor.
    /// Unguarded corecursion diverges at runtime (the function never produces
    /// an observable output step), so it is rejected at compile time.
    ///
    /// Every self-recursive call in a `cofix` function must occur under at
    /// least one constructor of the coinductive return type (guard depth ≥ 1).
    ///
    /// Example:
    /// ```verum
    /// // WRONG: recursive call is unguarded — no constructor wraps it.
    /// cofix fn bad_stream() -> Stream<Int> {
    ///  bad_stream() // E505: unguarded corecursion
    /// }
    ///
    /// // Correct: recursive call is wrapped by the Stream constructor.
    /// cofix fn ones() -> Stream<Int> {
    ///  Stream.cons(1, ones())
    /// }
    /// ```
    #[error(
        "E505: cofix function `{func_name}` is non-productive: unguarded recursive calls: {unguarded_calls}"
    )]
    NonProductiveCorecursion {
        /// Name of the corecursive function
        func_name: Text,
        /// Comma-separated list of unguarded call sites
        unguarded_calls: Text,
        /// Span of the function declaration
        span: verum_ast::span::Span,
    },

    // =========================================================================
    // Quote Hygiene Errors (M400-M409)
    // Quote hygiene: macro-generated code uses hygienic naming to prevent variable capture and scope pollution — Quote Hygiene
    // =========================================================================
    /// Unbound splice variable (M400)
    ///
    /// A variable used in a splice (`$var` or `${expr}`) is not in scope
    /// at the point of quote evaluation.
    ///
    /// Example:
    /// ```verum
    /// meta fn bad() -> TokenStream {
    ///  quote {
    ///  let x = ${undefined_var}; // M400: 'undefined_var' not in scope
    ///  }
    /// }
    /// ```
    #[error("M400: unbound splice variable `{var_name}` - not in scope at quote evaluation")]
    UnboundSpliceVariable {
        /// Name of the unbound variable
        var_name: Text,
        /// Span of the splice expression
        span: verum_ast::span::Span,
    },

    /// Unquote outside quote (M401)
    ///
    /// A splice/unquote expression (`$` or `${...}`) appears outside of a quote block.
    ///
    /// Example:
    /// ```verum
    /// fn bad() {
    ///  let x = ${some_expr}; // M401: splice outside quote
    /// }
    /// ```
    #[error("M401: splice/unquote `${{{expr}}}` used outside of quote block")]
    UnquoteOutsideQuote {
        /// The expression that was spliced
        expr: Text,
        /// Span of the splice
        span: verum_ast::span::Span,
    },

    /// Accidental variable capture (M402)
    ///
    /// A quote block introduces a binding that shadows a variable from the
    /// surrounding scope, which could lead to unexpected behavior.
    ///
    /// Example:
    /// ```verum
    /// meta fn bad(x: Int) -> TokenStream {
    ///  quote {
    ///  let x = 10; // M402: shadows outer 'x'
    ///  $x // Which 'x' is used?
    ///  }
    /// }
    /// ```
    #[error("M402: accidental variable capture - `{var_name}` in quote shadows outer binding")]
    AccidentalCapture {
        /// Name of the captured variable
        var_name: Text,
        /// Span of the inner binding
        inner_span: verum_ast::span::Span,
        /// Span of the outer binding being shadowed
        outer_span: verum_ast::span::Span,
    },

    /// Gensym collision (M403)
    ///
    /// A generated symbol collides with a user-defined name.
    ///
    /// Example:
    /// ```verum
    /// meta fn bad() -> TokenStream {
    ///  let fresh = gensym("temp"); // generates __temp_42
    ///  quote {
    ///  let __temp_42 = 1; // M403: collides with gensym
    ///  }
    /// }
    /// ```
    #[error("M403: gensym collision - generated symbol `{symbol}` collides with user-defined name")]
    GensymCollision {
        /// The colliding symbol
        symbol: Text,
        /// Span of the collision
        span: verum_ast::span::Span,
    },

    /// Scope resolution failure (M404)
    ///
    /// A name in a quote block cannot be resolved to a unique binding.
    ///
    /// Example:
    /// ```verum
    /// meta fn bad() -> TokenStream {
    ///  quote {
    ///  let x = ambiguous_name; // M404: cannot resolve
    ///  }
    /// }
    /// ```
    #[error("M404: scope resolution failure - cannot resolve `{name}` in quote")]
    ScopeResolutionFailure {
        /// The unresolved name
        name: Text,
        /// Span of the reference
        span: verum_ast::span::Span,
    },

    /// Stage mismatch (M405)
    ///
    /// An expression is evaluated at the wrong compilation stage.
    ///
    /// Example:
    /// ```verum
    /// meta fn bad() -> TokenStream {
    ///  quote(1) {
    ///  $(stage 2) { runtime_value } // M405: stage 2 in stage 1 quote
    ///  }
    /// }
    /// ```
    #[error("M405: stage mismatch - expected stage {expected}, found stage {actual}")]
    StageMismatch {
        /// Expected stage level
        expected: u32,
        /// Actual stage level
        actual: u32,
        /// Span of the mismatched expression
        span: verum_ast::span::Span,
    },

    /// Lift type mismatch (M406)
    ///
    /// A value cannot be lifted because its type is not representable as code.
    /// Closures, mutable references, and opaque types cannot be lifted.
    ///
    /// Example:
    /// ```verum
    /// meta fn bad() -> TokenStream {
    ///  let f = |x: Int| x * 2; // Closure type
    ///  quote {
    ///  let func = lift(f); // M406: cannot lift closure
    ///  }
    /// }
    /// ```
    #[error("M406: cannot lift type `{ty}` - {reason}")]
    LiftTypeMismatch {
        /// The type that cannot be lifted
        ty: Text,
        /// Reason why it cannot be lifted
        reason: Text,
        /// Span of the lift expression
        span: verum_ast::span::Span,
    },

    /// Invalid stage escape (M407)
    ///
    /// An invalid stage escape attempt was detected, such as escaping
    /// to a stage that doesn't exist or escaping in an invalid context.
    ///
    /// # Example
    /// ```verum
    /// meta fn bad_escape() -> TokenStream {
    ///  quote {
    ///  $(stage 99) { x } // ERROR: Stage 99 doesn't exist
    ///  }
    /// }
    /// ```
    #[error("M407: invalid stage escape - {reason}")]
    InvalidStageEscape {
        /// Reason for the invalid escape
        reason: Text,
        /// Span of the stage escape
        span: verum_ast::span::Span,
    },

    /// Undeclared capture (M408)
    ///
    /// A bare identifier in a quote refers to a meta-level binding without
    /// using proper capture syntax (`$var` or `lift(var)`).
    ///
    /// # Example
    /// ```verum
    /// meta fn bad_capture() -> TokenStream {
    ///  let x = 42; // Meta-level binding
    ///  quote {
    ///  let y = x; // ERROR: Should use $x or lift(x)
    ///  }
    /// }
    /// ```
    #[error("M408: undeclared capture of meta-level binding `{var_name}` - use $var or lift(var)")]
    UndeclaredCapture {
        /// Name of the variable being captured
        var_name: Text,
        /// Span of the reference
        span: verum_ast::span::Span,
    },

    /// Repetition mismatch (M409)
    ///
    /// Repetition variables in a quote have mismatched lengths.
    ///
    /// # Example
    /// ```verum
    /// meta fn bad_repeat(xs: List<Int>, ys: List<Int>) -> TokenStream {
    ///  // If xs has 3 elements and ys has 5, this is a mismatch
    ///  quote {
    ///  $[for x in xs, y in ys { f($x, $y) }] // ERROR: Length mismatch
    ///  }
    /// }
    /// ```
    #[error("M409: repetition mismatch - {reason}")]
    RepetitionMismatch {
        /// Description of the mismatch
        reason: Text,
        /// Span of the repetition
        span: verum_ast::span::Span,
    },

    // Inline assembly errors
    // Low-level type operations: raw pointer casting, transmute, memory layout control
    /// Invalid type for const asm operand
    #[error("invalid type for inline assembly const operand: {found}")]
    InvalidAsmConstType {
        found: Type,
        span: verum_ast::span::Span,
    },

    /// Asm output is not an lvalue
    #[error("inline assembly output operand must be an lvalue (assignable location)")]
    AsmOutputNotLvalue { span: verum_ast::span::Span },

    #[error("recursion limit exceeded: {0}")]
    RecursionLimit(Text),

    #[error("{0}")]
    Other(Text),

    /// Invalid source universe binding or annotation. Import recovery must not
    /// replace this with a fresh ordinary type variable or nominal placeholder.
    #[error("invalid universe annotation: {message}")]
    UniverseBinding {
        message: Text,
        span: verum_ast::span::Span,
    },

    /// The observed module inputs no longer justify a source declaration.
    /// Import recovery must not reuse a partially registered declaration.
    #[error("{message}")]
    SourceRegistration {
        message: Text,
        span: verum_ast::Span,
    },

    /// Preserve failures in cubical declaration telescopes, including
    /// when a type is reached through a lazy import.
    #[error("{message}")]
    InvalidCubicalDeclaration {
        message: Text,
        span: verum_ast::Span,
    },

    #[error("cannot establish the original carrier of this reference")]
    UnknownRecordOrigin { span: verum_ast::Span },

    #[error("cannot write through a shared reference")]
    SharedReferenceWrite { span: verum_ast::Span },

    /// The checker retains the first projection that made this place a type index.
    #[error("cannot mutate a receiver used as a dependent type index (`{receiver}`)")]
    DependentReceiverMutation {
        receiver: Text,
        projection: verum_ast::Span,
        mutation: verum_ast::Span,
    },

    /// E370: Strict-positivity violation (K-Pos kernel rule).
    ///
    /// The named inductive type's constructor mentions itself in a
    /// negative position (e.g. `fn(Self) -> _` domain). Such a
    /// declaration would let the user encode Berardi-shaped paradoxes
    /// and break logical consistency. Non-recoverable: a subsequent
    /// retry pass cannot rescue this — the violation is structural.
    #[error(
        "E370: positivity violation in type '{type_name}' constructor '{constructor}': {position}"
    )]
    PositivityViolation {
        type_name: Text,
        constructor: Text,
        position: Text,
        span: verum_ast::span::Span,
    },

    /// T0545 (name-resolution §3.3 strict qualified access / §3.4
    /// totality): qualified EXPRESSION-position access `Q.m` where `Q`
    /// resolved to a sum type whose declared variant list does not
    /// contain `m`, and `m` is not an associated function/constant of
    /// `Q` either.
    ///
    /// Before this variant existed only the CALLED form `Q.m(args)`
    /// was diagnosed; the payload-less form fell through to the
    /// lenient fresh-var arms of `infer_expr_field` and VBC codegen
    /// then FABRICATED a variant tag (the interned-string id of
    /// `"Q.m"` — `Http2Error.ZzzNotAVariant` lowered to
    /// `MakeVariant { tag: 58770 }`, matching no arm at runtime).
    ///
    /// The message shape deliberately mirrors the pattern-side
    /// diagnostic (`infer/patterns.rs` "Unknown variant constructor
    /// '{}' … Available variants: […]") per
    /// docs/architecture/name-resolution.md §3.4 — grep-stable for
    /// `pipeline/audit.rs` classification and vtest @expected-error
    /// substring matching.
    #[error(
        "Unknown variant constructor '{variant}' on sum type '{ty}'. Available variants: [{available}]"
    )]
    UnknownVariantConstructor {
        ty: Text,
        variant: Text,
        available: Text,
        span: verum_ast::span::Span,
    },

    /// G1 (T0563, docs/architecture/diagnostic-totality.md §3): a
    /// `receiver.member` access where `member` is neither a declared field of
    /// the (KNOWN) receiver type, an associated fn, nor a protocol method in
    /// scope. The field twin of `UnknownVariantConstructor`. Only raised when
    /// the receiver's full field set is known — opaque / cross-module-unloaded
    /// receivers stay lenient (fresh var), so no regression. Message prefix is
    /// pinned ("field '…' not found on type") for the audit classifier and
    /// vtest @expected-error substring matching.
    #[error(
        "field '{field}' not found on type '{ty}'. Available members: [{available}]"
    )]
    UnknownField {
        suggestion: verum_common::Maybe<Text>,
        shorthand: bool,
        ty: Text,
        field: Text,
        available: Text,
        span: verum_ast::span::Span,
    },

    #[error("{msg}")]
    OtherWithCode { code: Text, msg: Text },

    #[error("{msg}")]
    OtherWithCodeSpanned {
        code: Text,
        msg: Text,
        span: verum_ast::span::Span,
    },
}

impl TypeError {
    /// Build a `WrongArgCount` and remember WHERE it was built.
    ///
    /// 24 sites in `infer/modules.rs` used to construct this variant
    /// inline, all with the same wording, so a fix at one of them could
    /// not be told apart from a fix at none of them — and one was
    /// measured inert exactly that way. `#[track_caller]` makes the
    /// origin a fact: `VERUM_TRACE_ARITY=1` names the file and line that
    /// rejected the call, which a release backtrace cannot (no symbols).
    #[track_caller]
    pub fn wrong_arg_count(
        method: Text,
        expected: usize,
        actual: usize,
        span: verum_ast::span::Span,
    ) -> TypeError {
        if crate::env_flag_set!("VERUM_TRACE_ARITY") {
            eprintln!(
                "[arity] method={method} expected={expected} actual={actual} built at {}",
                std::panic::Location::caller()
            );
        }
        TypeError::WrongArgCount {
            method,
            expected,
            actual,
            span,
        }
    }

    /// Get the span for this error
    pub fn span(&self) -> verum_ast::span::Span {
        use TypeError::*;
        match self {
            Mismatch { span, .. } => *span,
            TypeArgumentCount(application) => application.span,
            DependentValueArgArityMismatch { span, .. } => *span,
            CannotInferLambda { span } => *span,
            InfiniteType { span, .. } => *span,
            UnboundVariable { span, .. } => *span,
            NotAFunction { span, .. } => *span,
            BranchMismatch { span, .. } => *span,
            InvalidIndex { span, .. } => *span,
            ProtocolNotSatisfied { span, .. } => *span,
            RefinementFailed { span, .. } => *span,
            RefinementPredicateInvalid { span, .. } => *span,
            ContextNotAllowed { span, .. } => *span,
            ConstMismatch { span, .. } => *span,
            AmbiguousType { span } => *span,
            AffineViolation { first_use, .. } => *first_use,
            LinearViolation { span, .. } => *span,
            MovedValueUsed { moved_at, .. } => *moved_at,
            AffineValueInLoop { use_span, .. } => *use_span,
            PartiallyMovedValue { used_at, .. } => *used_at,
            LinearNotConsumed { binding_span, .. } => *binding_span,
            MissingContext { span, .. } => *span,
            UndefinedContext { span, .. } => *span,
            DuplicateProvide { span, .. } => *span,
            UndefinedContextMethod { span, .. } => *span,
            InvalidSubContext { span, .. } => *span,
            ContextMismatch { span, .. } => *span,
            ContextPropagationError { span, .. } => *span,
            ExcludedContextViolation { span, .. } => *span,
            TransitiveNegativeContextViolation { span, .. } => *span,
            DirectNegativeContextViolation { usage_span, .. } => *usage_span,
            ContextAliasConflict { second_span, .. } => *second_span,
            InvalidCast { span, .. } => *span,
            MethodNotFound { span, .. } | UnresolvedMethodReceiver { span, .. } => *span,
            CapabilityViolation { span, .. } => *span,
            ProtocolNotImplemented { span, .. } => *span,
            WrongArgCount { span, .. } => *span,
            AmbiguousMethod { span, .. } => *span,
            TypeNotFound { span, .. } => *span,
            NotAType { span, .. } => *span,
            TryOperatorOutsideFunction { span } => *span,
            TryOnNonResult { span, .. } => *span,
            TryOperatorMismatch { span, .. } => *span,
            ResultTypeMismatch { span, .. } => *span,
            MultipleConversionPaths { span, .. } => *span,
            TryInNonResultContext { span, .. } => *span,
            NotResultOrMaybe { span, .. } => *span,
            TypeCycle { span, .. } => *span,
            ImportCycle { span, .. } => *span,
            UnresolvedPlaceholder { span, .. } => *span,
            IncompleteTypeReference { span, .. } => *span,
            NonContextProtocolInUsing { span, .. } => *span,
            // Advanced type system error spans (HKTs, associated types, existential types)
            ExistentialEscape { escape_span, .. } => *escape_span,
            ExistentialBoundNotSatisfied { span, .. } => *span,
            KindMismatch { span, .. } => *span,
            TypeConstructorArityMismatch { span, .. } => *span,
            CannotResolveAssociatedType { span, .. } => *span,
            AmbiguousAssociatedType { span, .. } => *span,
            NegativeBoundViolated { span, .. } => *span,
            SpecializationOverlap { span, .. } => *span,
            HKTBoundNotSatisfied { span, .. } => *span,
            // Definite assignment analysis error spans
            UseOfUninitializedVariable { span, .. } => *span,
            PartiallyInitializedVariable { span, .. } => *span,
            UninitializedField { span, .. } => *span,
            UninitializedArrayElement { span, .. } => *span,
            UninitializedTupleElement { span, .. } => *span,
            IterationOverPartialArray { span, .. } => *span,
            VisibilityError { span, .. } => *span,
            AmbiguousName { span, .. } => *span,
            CircularConstantDependency { span, .. } => *span,
            // Reference aliasing error spans
            BorrowConflict {
                new_borrow_span, ..
            } => *new_borrow_span,
            FieldBorrowConflict { new_span, .. } => *new_span,
            DanglingReference { ref_span, .. } => *ref_span,
            UnverifiedPayloadLoan { read_span, .. } => *read_span,
            CheckedRefEscape { span, .. } => *span,
            MoveWhileBorrowed { move_span, .. } => *move_span,
            AssignWhileBorrowed { assign_span, .. } => *assign_span,
            StackAllocationExceedsLimit { span, .. } => *span,
            UnboundedRecursionDetected { span, .. } => *span,
            // Import resolution error spans
            LanguageLaw { span, .. } => *span,
            ImportItemNotFound { span, .. } => *span,
            ImportModuleNotFound { span, .. } => *span,
            UndefinedFunction { span, .. } | InvalidVbcOperation { span, .. } => *span,
            UnavailableRuntimeOperation { span, .. } => *span,
            // Meta function purity error
            ImpureMetaFunction { span, .. } => *span,
            // Meta function context error
            InvalidMetaContext { span, .. } => *span,
            // Pure function purity error
            ImpurePureFunction { span, .. } => *span,
            MetaRefinementViolation { span, .. } => *span,
            // Async property violation
            AsyncPropertyViolation { span, .. } => *span,
            // Coinductive / productivity error (E505)
            NonProductiveCorecursion { span, .. } => *span,
            // Quote hygiene errors (M400-M409)
            UnboundSpliceVariable { span, .. } => *span,
            UnquoteOutsideQuote { span, .. } => *span,
            AccidentalCapture { inner_span, .. } => *inner_span,
            GensymCollision { span, .. } => *span,
            ScopeResolutionFailure { span, .. } => *span,
            StageMismatch { span, .. } => *span,
            LiftTypeMismatch { span, .. } => *span,
            InvalidStageEscape { span, .. } => *span,
            UndeclaredCapture { span, .. } => *span,
            RepetitionMismatch { span, .. } => *span,
            // Inline assembly errors
            InvalidAsmConstType { span, .. } => *span,
            AsmOutputNotLvalue { span } => *span,
            AnalysisCancelled | RecursionLimit(_) | Other(_) | OtherWithCode { .. } => verum_ast::span::Span::dummy(),
            OtherWithCodeSpanned { span, .. } => *span,
            SourceRegistration { span, .. } | UniverseBinding { span, .. } | InvalidCubicalDeclaration { span, .. }
            | UnknownRecordOrigin { span } | SharedReferenceWrite { span } => *span,
            DependentReceiverMutation { mutation, .. } => *mutation,
            PositivityViolation { span, .. } => *span,
            UnknownVariantConstructor { span, .. } => *span,
            UnknownField { span, .. } => *span,
        }
    }

    /// Returns true for errors whose violation is structural and
    /// non-recoverable: subsequent retry passes / fallback paths
    /// must NOT silently swallow them. Used by the type-checker's
    /// item-registration phase to ensure soundness errors abort
    /// the build rather than getting masked by `tracing::debug!`.
    pub fn is_soundness_critical(&self) -> bool {
        matches!(self, TypeError::PositivityViolation { .. } | TypeError::UniverseBinding { .. }
            | TypeError::SourceRegistration { .. }
            | TypeError::InvalidCubicalDeclaration { .. }
            | TypeError::DependentReceiverMutation { .. } | TypeError::SharedReferenceWrite { .. } | TypeError::UnknownRecordOrigin { .. })
    }

    /// Convert to diagnostic for error reporting with span information
    ///
    /// The converter-less form now still carries a position: it falls back
    /// to the GLOBAL source registry (`source_files::span_to_line_col`),
    /// which needs no session.
    ///
    /// It used to pass `None` and drop every position, and the callers who
    /// cannot supply a converter are not being careless — the phase API
    /// they run inside (`PhaseContext`) carries no session at all, so five
    /// call sites in `phases/semantic_analysis.rs` had no way to give one.
    /// Every type error raised from those paths therefore rendered with no
    /// file, line or column, which for a 461-line file leaves the reader
    /// searching by hand.
    ///
    /// A dummy or unregistered span still degrades — the registry answers
    /// `<generated>:0:0` — but that is a stated, visible fallback rather
    /// than a silently absent location.
    pub fn to_diagnostic(&self) -> Diagnostic {
        self.to_diagnostic_with_span(Some(|ast_span: verum_ast::span::Span| {
            crate::source_files::span_to_line_col(ast_span)
        }))
    }

    /// Convert to diagnostic with optional span converter
    ///
    /// When span_converter is provided, it will be used to add proper source
    /// location information to the diagnostic.
    pub fn to_diagnostic_with_span<F>(&self, span_converter: Option<F>) -> Diagnostic
    where
        F: Fn(verum_ast::span::Span) -> verum_diagnostics::Span,
    {
        use TypeError::*;

        // Helper to optionally convert span
        let convert_span = |ast_span: verum_ast::span::Span| -> Option<verum_diagnostics::Span> {
            span_converter.as_ref().map(|f| f(ast_span))
        };
        let related_span = |span: verum_ast::Span| {
            if span.is_dummy() { None } else { convert_span(span) }
        };

        match self {
            Mismatch {
                expected,
                actual,
                span,
            } => {
                // E400: Type mismatch - type system incompatibility error
                // Format matches spec expectation: "Type mismatch: expected 'X', found 'Y'"
                // Note: E310 is for borrow/aliasing errors, E400 is for type mismatches
                //
                // LITERAL-SIZED-ALIAS-COERCE-1 oracle: E400s from deep
                // resolution stacks are hard to attribute — surface the
                // construction stack on demand.
                if crate::env_flag_set!("VERUM_TRACE_E400") {
                    eprintln!(
                        "[e400] expected='{}' actual='{}'\n{}",
                        expected,
                        actual,
                        std::backtrace::Backtrace::force_capture()
                    );
                }
                let mut builder = DiagnosticBuilder::error().code("E400").message(format!(
                    "Type mismatch: expected '{}', found '{}'",
                    expected, actual
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                // T1142: `verum_diagnostics::recovery` knows how to turn
                // this exact pair into a concrete Verum fix and had ZERO
                // production callers — the advice was written, tested,
                // and never offered to anyone. Both types are in hand
                // here, which is why this is the site.
                //
                // ONLY actions carrying a `code_change` are surfaced.
                // The module also returns a generic hint keyed on the
                // context word alone ("Consider changing the variable's
                // type annotation", recovery.rs:388) which fires for
                // every mismatch regardless of the types; appending that
                // to every E400 would add a content-free line to every
                // type error in the language. It stays available to an
                // IDE reading the module directly. Pinned by
                // verum_diagnostics/tests/type_mismatch_advice_tests.rs.
                for action in verum_diagnostics::recovery::ErrorRecovery::new()
                    .suggest_type_specific_fixes(&expected.to_string(), &actual.to_string())
                {
                    builder = builder.help(action.description.clone());
                }
                builder.build()
            }

            CannotInferLambda { span } => {
                let mut builder = DiagnosticBuilder::error().code("E406").message("cannot infer lambda type");
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            InfiniteType { var, ty, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E403")
                    .message(format!("Infinite type: {} = {}", var, ty));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            TypeArgumentCount(application) => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E407")
                    .message(application.to_string());
                if let Some(diag_span) = convert_span(application.span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            DependentValueArgArityMismatch {
                family,
                declared,
                supplied,
                span,
            } => {
                // E408: dependent value-argument arity mismatch (T0266) —
                // registered in verum_error::registry.
                let mut builder = DiagnosticBuilder::error().code("E408").message(format!(
                    "dependent type family '{}' declares {} value parameter(s) \
                     but this application supplies {}",
                    family, declared, supplied
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            UnboundVariable { name, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E100")
                    .message(format!("unbound variable: {}", name));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            NotAFunction { ty, span } => {
                let mut builder =
                    DiagnosticBuilder::error().code("E412").message(format!("not a function: {}", ty));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            BranchMismatch {
                then_ty,
                else_ty,
                span,
            } => {
                // E400: Type mismatch in branch expressions
                let mut builder = DiagnosticBuilder::error()
                    .code("E400")
                    .message(format!(
                        "Type mismatch: if-expression branches have incompatible types: then has '{}', else has '{}'",
                        then_ty, else_ty
                    ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            InvalidIndex { message, span } => {
                // E310: Array index / bounds error (memory safety)
                let mut builder = DiagnosticBuilder::error()
                    .code("E310")
                    .message(message.to_string());
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            ProtocolNotSatisfied { ty, protocol, span } => {
                // Determine error code based on protocol type
                // E402: Type does not implement Send
                // E403: Type does not implement Sync
                // E312: Generic protocol constraint not satisfied
                let (code, msg) = match protocol.as_str() {
                    "Send" => (
                        "E402",
                        format!(
                            "Type does not implement Send: '{}' cannot be sent between threads",
                            ty
                        ),
                    ),
                    "Sync" => (
                        "E403",
                        format!(
                            "Type does not implement Sync: '{}' cannot be shared between threads",
                            ty
                        ),
                    ),
                    _ => (
                        "E312",
                        format!(
                            "Protocol constraint not satisfied: '{}' does not implement '{}'",
                            ty, protocol
                        ),
                    ),
                };
                let mut builder = DiagnosticBuilder::error().code(code).message(msg);
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            RefinementFailed { predicate, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E500")
                    .message(format!("refinement constraint failed: {}", predicate));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            RefinementPredicateInvalid { message, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E501")
                    .message(format!("invalid refinement predicate: {}", message));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            ContextNotAllowed { context, span } => {
                let mut builder = DiagnosticBuilder::error().code("E604")
                    .message(format!("context {} not allowed in this context", context));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            ConstMismatch {
                expected,
                actual,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E413").message(format!(
                    "const generic parameter mismatch: expected {}, found {}",
                    expected, actual
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            AmbiguousType { span } => {
                let mut builder = DiagnosticBuilder::error().code("E414")
                    .message("ambiguous type: cannot infer type without more context");
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            AffineViolation {
                ty,
                first_use,
                second_use,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E304").message(format!(
                    "affine type `{}` used more than once\n  \
                         first use at: {}\n  \
                         second use at: {}\n  \
                         help: affine types can only be used once to prevent resource leaks",
                    ty, first_use.start, second_use.start
                ));
                if let Some(diag_span) = convert_span(*first_use) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            LinearViolation {
                ty,
                usage_count,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E303").message(format!(
                    "linear type `{}` not used exactly once (used {} times)\n  \
                         help: linear types must be consumed exactly once",
                    ty, usage_count
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            MovedValueUsed {
                name,
                moved_at,
                used_at,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E310").message(format!(
                    "value `{}` used after move\n  \
                         moved at: {}\n  \
                         used at: {}\n  \
                         help: affine values cannot be used after being moved",
                    name, moved_at.start, used_at.start
                ));
                if let Some(diag_span) = convert_span(*moved_at) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            AffineValueInLoop {
                name,
                binding_span,
                use_span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E302").message(format!(
                    "affine value `{}` cannot be used in loop\n  \
                         defined at: {}\n  \
                         used in loop at: {}\n  \
                         help: affine values from outer scope cannot be moved in a loop \
                         because the loop may execute multiple times\n  \
                         help: consider cloning the value or restructuring the code",
                    name, binding_span.start, use_span.start
                ));
                if let Some(diag_span) = convert_span(*use_span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            PartiallyMovedValue {
                name,
                moved_field,
                moved_at,
                used_at,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E302").message(format!(
                    "value `{}` used after partial move\n  \
                         field `{}` was moved at: {}\n  \
                         whole struct used at: {}\n  \
                         help: after moving a field out of a struct, the whole struct \
                         cannot be used as a value\n  \
                         help: individual non-moved fields can still be accessed",
                    name, moved_field, moved_at.start, used_at.start
                ));
                if let Some(diag_span) = convert_span(*used_at) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            LinearNotConsumed {
                name,
                binding_span,
                scope_end,
            } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E303")
                    .message(format!(
                        "linear value `{}` must be consumed exactly once\n  \
                         defined at: {}\n  \
                         scope ends at: {}\n  \
                         help: linear values must be used before going out of scope\n  \
                         help: call a function that consumes this value or pass it to another function",
                        name, binding_span.start, scope_end.start
                    ));
                if let Some(diag_span) = convert_span(*binding_span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            MissingContext { context, span } => {
                // E613, in the CONTEXT band. This printed `E801` for a
                // long time, which the registry assigns to an FFI ABI
                // mismatch — so `verum explain E801` answered about
                // something else entirely, and confidently. A wrong
                // explanation is worse than a missing one: it sends the
                // reader looking for a foreign declaration that does not
                // exist (T0992).
                let mut builder = DiagnosticBuilder::error().code("E613").message(format!(
                    "context `{}` used but not declared in function signature\n  \
                         help: add `using [{}]` to function signature\n  \
                         help: or provide it with `provide {} = ...`",
                    context, context, context
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            UndefinedContext { name, span } => {
                let mut builder = DiagnosticBuilder::error().code("E605")
                    .message(format!(
                        "undefined context: {}\n  \
                         help: check if context or protocol is imported\n  \
                         help: context declarations use `context Name {{ ... }}`\n  \
                         help: declare an injectable protocol with `context protocol Name {{ ... }}`",
                        name
                    ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            DuplicateProvide { context, span } => {
                let mut builder = DiagnosticBuilder::error().code("E808").message(format!(
                    "Duplicate provide for same context\n  \
                         context `{}` already provided in this scope\n  \
                         help: use different scopes with `provide {} = ... in {{ ... }}`",
                    context, context
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            UndefinedContextMethod {
                context,
                method,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E606").message(format!(
                    "context `{}` has no method `{}`\n  \
                         help: check the context declaration for available methods",
                    context, method
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            InvalidSubContext {
                context,
                sub_context,
                available,
                span,
            } => {
                let mut msg = format!(
                    "sub-context `{}` does not exist in context `{}`",
                    sub_context, context
                );

                if !available.is_empty() {
                    msg.push_str(&format!(
                        "\n  note: context `{}` defines these sub-contexts:\n",
                        context
                    ));
                    for sub in available {
                        msg.push_str(&format!("           - {}\n", sub));
                    }
                    msg.push_str("  help: check the context definition or use a valid sub-context");
                } else {
                    msg.push_str(&format!(
                        "\n  note: context `{}` has no sub-contexts defined\n  \
                         help: sub-contexts are defined with nested `context` blocks inside the parent context",
                        context
                    ));
                }

                let mut builder = DiagnosticBuilder::error().code("E607").message(msg);
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            ContextMismatch {
                expected,
                actual,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E603").message(format!(
                    "context mismatch: expected `{}`, found `{}`",
                    expected, actual
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            ContextPropagationError {
                context,
                callee,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E600").message(format!(
                    "function `{}` requires context `{}` but caller doesn't provide it\n  \
                         help: add `using [{}]` to caller's signature\n  \
                         help: or provide it locally with `provide {} = ...`",
                    callee, context, context, context
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            ExcludedContextViolation { context, span } => {
                let mut builder = DiagnosticBuilder::error().code("E608").message(format!(
                    "cannot use context `{}` which is explicitly excluded (`!{}`)\n  \
                         help: remove the context usage\n  \
                         help: or remove `!{}` from the function's `using` clause if context is needed",
                    context, context, context
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            TransitiveNegativeContextViolation {
                excluded_context,
                callee,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E609").message(format!(
                    "calling `{}` violates negative context constraint\n  \
                         note: context `{}` is excluded (`!{}`), but `{}` requires it\n  \
                         help: remove the call to `{}`\n  \
                         help: or remove `!{}` from the function's `using` clause",
                    callee, excluded_context, excluded_context, callee, callee, excluded_context
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            DirectNegativeContextViolation {
                context,
                function_name,
                usage_span,
                declaration_span,
            } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E611")
                    .message(format!(
                        "negative context violation in function `{}`\n   |\n{} | Cannot use '{}' context - explicitly excluded via `using [!{}]`\n   |\n   = help: Remove the !{} from the using clause if you need {} access\n   = note: Function '{}' excludes {} for testing purity",
                        function_name,
                        usage_span.start,
                        context, context,
                        context, context,
                        function_name, context
                    ));
                if let Some(diag_span) = convert_span(*usage_span) {
                    builder = builder.span(diag_span);
                }
                // Add secondary label for declaration location
                let _ = declaration_span; // Used for secondary location in full diagnostic
                builder.build()
            }

            ContextAliasConflict {
                alias,
                first_context,
                first_function,
                first_span,
                second_context,
                second_function,
                second_span,
            } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E612")
                    .message(format!(
                        "context alias conflict in module\n   |\n{} |     fn {}() using [{} as {}] {{ ... }}\n   |                         ^^^^^^^^^^^^^^^^^\n   = note: Alias '{}' conflicts with usage in same module\n   |\n{} |     fn {}() using [{} as {}] {{ ... }}\n   |                        ^^^^^^^^^^^^^^^\n   |                        Also uses alias '{}' for different context\n   |\n   = help: Use distinct aliases for different contexts",
                        first_span.start,
                        first_function, first_context, alias,
                        alias,
                        second_span.start,
                        second_function, second_context, alias,
                        alias
                    ));
                if let Some(diag_span) = convert_span(*second_span) {
                    builder = builder.span(diag_span);
                }
                // Add secondary label for first usage
                let _ = first_span; // Used for secondary location in full diagnostic
                builder.build()
            }

            InvalidCast {
                from,
                to,
                reason,
                span,
            } => {
                // E401: Invalid assignment/cast - type conversion error
                // E402 for specific protocol constraints (Send/Sync), E401 for general casts
                let mut builder = DiagnosticBuilder::error().code("E401").message(format!(
                    "Cannot assign value of type '{}' to variable of type '{}'\n  \
                             reason: {}\n  \
                             help: use explicit conversion method if available\n  \
                             help: or ensure types are compatible for casting",
                    from, to, reason
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            UnresolvedMethodReceiver { span, .. } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E400")
                    .message(self.to_string())
                    .help("check for an earlier error where the receiver is defined, or add a type annotation there");
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            MethodNotFound {
                ty,
                method,
                span,
                did_you_mean,
                field_fn,
            } => {
                let mut msg = format!("no method named `{}` found for type `{}`", method, ty);
                if let Some(field_ty) = field_fn {
                    // The receiver does have this name — as a FIELD holding a
                    // function.  Say so and show the spelling that works,
                    // instead of the three generic helps below, all of which
                    // point away from the answer (T1037).
                    msg.push_str(&format!(
                        "\n  help: `{}` has a field `{}` of type `{}` — a field \
                         holding a function is called as `(receiver.{})(…)`\n  \
                         help: bare `receiver.{}(…)` is a method call; the \
                         parentheses select the field's value first",
                        ty, method, field_ty, method, method
                    ));
                } else if let Some(suggestion) = did_you_mean {
                    msg.push_str(&format!("\n  help: did you mean `{}`?", suggestion));
                } else {
                    msg.push_str(
                        "\n  help: check method name spelling\n  \
                         help: ensure type implements a protocol with this method\n  \
                         help: check available methods in protocol documentation",
                    );
                }
                // E400 covers semantic method/type resolution mismatches;
                // VCS tests rely on the code to select the expected-error
                // bucket (see `readonly_write_fail.vr` @expected-error: E400).
                let mut builder = DiagnosticBuilder::error().code("E400").message(msg);
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            UnknownVariantConstructor {
                ty,
                variant,
                available,
                span,
            } => {
                // T0545: same E400 family as MethodNotFound — a
                // qualified member the receiver type does not declare.
                // Message prefix is pinned ("Unknown variant
                // constructor") — the audit classifier and the
                // pattern-side twin diagnostic both key on it.
                let mut builder = DiagnosticBuilder::error().code("E400").message(format!(
                    "Unknown variant constructor '{}' on sum type '{}'. Available variants: [{}]\n  \
                     help: `{}.{}` does not name a declared variant or associated item of `{}`\n  \
                     help: check the variant name against the type declaration",
                    variant, ty, available, ty, variant, ty
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            UnknownField { ty, field, available, span, suggestion, shorthand } => {
                let mut builder = DiagnosticBuilder::error().code("E404").message(format!(
                    "field '{}' not found on type '{}'. Available members: [{}]",
                    field, ty, available
                ));
                let location = related_span(*span);
                if let Some(label) = &location {
                    builder = builder.span(label.clone());
                }
                if let Some(name) = suggestion {
                    builder = builder.help(format!("did you mean `{name}`?"));
                    if let Some(label) = location {
                        // A shorthand label also names a local. Preserve its value.
                        let replacement = if *shorthand {
                            Text::from(format!("{name}: {field}"))
                        } else {
                            name.clone()
                        };
                        builder = builder.suggested_fix(verum_diagnostics::SuggestedFix::maybe_applicable(
                            format!("Use field `{name}`"), label, replacement,
                        ));
                    }
                }
                builder.build()
            }

            CapabilityViolation {
                method,
                type_name,
                required_capability,
                available_capabilities,
                span,
            } => {
                let available_list: Vec<&str> =
                    available_capabilities.iter().map(|c| c.as_str()).collect();
                let mut builder = DiagnosticBuilder::error()
                    .code("E306")
                    .message(format!(
                        "capability violation: method `{}` on `{}` requires `{}` capability\n  \
                         note: available capabilities: [{}]\n  \
                         help: to call this method, the value needs `{}` capability\n  \
                         help: consider using a value with more capabilities, or choose a different method",
                        method, type_name, required_capability,
                        available_list.join(", "),
                        required_capability
                    ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            ProtocolNotImplemented {
                ty,
                protocol,
                method,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E404").message(format!(
                    "method `{}` requires protocol `{}` but type `{}` does not implement it\n  \
                         help: implement `{}` for type `{}`\n  \
                         help: or use a different method that doesn't require this protocol",
                    method, protocol, ty, protocol, ty
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            WrongArgCount {
                method,
                expected,
                actual,
                span,
            } => {
                // E102 is the arity code, and it has to be the SAME code the
                // free-function path already uses (`infer/expr.rs`, both the
                // under- and over-arity arms). A caller cannot tell whether
                // the callee it named resolved as a method or as a free
                // function, so a diagnostic that carries the code down one
                // route and drops it down the other is not a smaller
                // diagnostic — it is an uncatchable one. Anything that keys
                // off the code (a spec's `@expected-error`, an editor's
                // quick-fix, a `^error<` filter) sees the coded route only,
                // and the uncoded half reads as "no such check exists".
                let mut builder = DiagnosticBuilder::error()
                    .code("E102")
                    .message(format!(
                        "method `{}` expects {} argument(s), but {} were provided\n  \
                         help: check the method signature",
                        method, expected, actual
                    ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            AmbiguousMethod {
                method,
                candidates,
                span,
            } => {
                let mut msg = format!(
                    "ambiguous method call: `{}` could refer to multiple protocols:\n",
                    method
                );
                for candidate in candidates {
                    msg.push_str(&format!("  - {}\n", candidate));
                }
                msg.push_str("  help: specify the protocol explicitly or add type annotations");

                let mut builder = DiagnosticBuilder::error().code("E105").message(msg);
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            TypeNotFound { name, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E101")
                    .message(format!("type not found: {}", name));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            NotAType {
                name,
                actual_kind,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E415").message(format!(
                    "`{}` is not a type (it is a {})",
                    name, actual_kind
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            TryOperatorOutsideFunction { span } => {
                let mut builder = DiagnosticBuilder::error().code("E416")
                    .message("cannot use '?' operator outside of function context");
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            TryOnNonResult { ty, span } => {
                // E0205, not E0203: this is the same defect `NotResultOrMaybe`
                // reports below — `?` applied to a type that cannot carry
                // failure — and the two were filing it under two codes, while
                // E0203 ALSO covered the unrelated error-type conversion
                // mismatch. One concept, one code; E0203 keeps the mismatch.
                let mut builder = DiagnosticBuilder::error()
                    .code("E0205")
                    .message(format!("cannot use '?' on non-Result/Maybe type: {}", ty));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            TryOperatorMismatch {
                expr_type,
                return_type,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E0203").message(format!(
                    "type mismatch in '?' operator: cannot convert {} to {}",
                    expr_type, return_type
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            ResultTypeMismatch {
                inner_error,
                outer_error,
                span: _,
                diagnostic,
            } => diagnostic.as_ref().clone(),

            MultipleConversionPaths {
                from_type,
                to_type,
                paths: _,
                span: _,
                diagnostic,
            } => diagnostic.as_ref().clone(),

            TryInNonResultContext {
                expr_type,
                function_return_type,
                span: _,
                diagnostic,
            } => diagnostic.as_ref().clone(),

            NotResultOrMaybe { ty, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E0205")
                    .message(format!("cannot use `?` on a value of type `{}`", ty))
                    .add_note(
                        "the `?` operator requires a type that implements the \
                         `Try` protocol (e.g. `Result<T, E>`, `Maybe<T>`)"
                            .to_string(),
                    )
                    .help(
                        "pattern-match instead: `match expr { Some(v) => v, None => ... }` \
                         (or `Ok`/`Err` for Result)"
                            .to_string(),
                    )
                    .help(
                        "for `Map`/`Set`/`List` lookups, use the `_optional` \
                         variants (e.g. `map.get_optional(key)`) which return `Maybe<V>`"
                            .to_string(),
                    );
                if let Some(diag_span) = convert_span(*span) {
                    builder =
                        builder.span_label(diag_span, format!("`{}` does not implement `Try`", ty));
                }
                builder.build()
            }

            TypeCycle {
                cycle_path,
                types_in_cycle,
                span,
            } => {
                let mut msg = format!(
                    "cyclic type definition detected: {}\n  \
                     The following types form a cycle:\n",
                    cycle_path
                );
                for ty in types_in_cycle {
                    msg.push_str(&format!("    - {}\n", ty));
                }
                msg.push_str(
                    "  help: break the cycle by using a reference type, Box<T>, or indirect reference\n  \
                     help: recursive types must use indirection (e.g., Box<Self>) to have finite size"
                );
                let mut builder = DiagnosticBuilder::error().code("E417").message(msg);
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            ImportCycle {
                cycle_path,
                modules_in_cycle,
                span,
            } => {
                let mut msg = format!(
                    "import cycle detected: mount expansion re-entered '{}'\n  \
                     The following modules form a cycle:\n",
                    cycle_path
                );
                for m in modules_in_cycle {
                    msg.push_str(&format!("    - {}\n", m));
                }
                msg.push_str(
                    "  help: a module cannot glob-import (`mount core.*`) a path that transitively \
                     re-exports that same module via `public mount`.\n  \
                     help: import specific items (`mount core.base.{Int, Text}`) instead of a glob, \
                     or remove the re-export that closes the cycle."
                );
                // E201 is the registry's "circular import" — this IS that, and it
                // was reaching users under a four-digit code from a second
                // numbering while E201 sat unemitted.
                let mut builder = DiagnosticBuilder::error().code("E201").message(msg);
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            UnresolvedPlaceholder { name, span } => {
                let mut builder = DiagnosticBuilder::error().code("E106").message(format!(
                    "unresolved type `{}`\n  \
                         This type was referenced but never defined.\n  \
                         help: check the spelling of the type name\n  \
                         help: ensure the type is defined or imported",
                    name
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            IncompleteTypeReference { name, span } => {
                let mut builder = DiagnosticBuilder::error().code("E407")
                    .message(format!(
                        "type `{}` cannot reference itself in its own definition without indirection\n  \
                         help: use Box<{}> or a reference to break the direct self-reference\n  \
                         help: for recursive types, wrap self-references in Box, List, or similar container",
                        name, name
                    ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            NonContextProtocolInUsing { name, span } => {
                let mut builder = DiagnosticBuilder::error().code("E610").message(format!(
                    "protocol '{}' cannot be used as a context\n  \
                         note: '{}' is a constraint protocol, use `where T: {}` instead\n  \
                         help: to make it injectable, declare as `context protocol {} {{ ... }}`",
                    name, name, name, name
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            // ========== Advanced type syntax errors: malformed HKTs, invalid associated type projections, existential type misuse ==========
            ExistentialEscape {
                skolem_name,
                unpacking_span,
                escape_span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E418").message(format!(
                    "existential type escapes its scope\n  \
                         the opaque type '{}' cannot be used outside its unpacking scope\n  \
                         note: existential types hide their implementation details",
                    skolem_name
                ));
                if let Some(diag_span) = convert_span(*escape_span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            ExistentialBoundNotSatisfied {
                witness_type,
                protocol,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E419").message(format!(
                    "existential bound not satisfied\n  \
                         type '{}' does not implement '{}'\n  \
                         help: ensure the witness type implements all required protocols",
                    witness_type, protocol
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            KindMismatch {
                expected_kind,
                actual_kind,
                type_name,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E420").message(format!(
                    "kind mismatch for '{}'\n  \
                         expected kind: {}\n  \
                         found kind: {}\n  \
                         note: higher-kinded types must have compatible kinds",
                    type_name, expected_kind, actual_kind
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            TypeConstructorArityMismatch {
                name,
                expected_arity,
                actual_arity,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E421").message(format!(
                    "type constructor '{}' has wrong arity\n  \
                         expected {} type argument(s), found {}\n  \
                         note: F<_> has arity 1, F<_, _> has arity 2",
                    name, expected_arity, actual_arity
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            CannotResolveAssociatedType {
                base_type,
                assoc_name,
                reason,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E422").message(format!(
                    "cannot resolve associated type '{}.{}'\n  \
                         {}\n  \
                         help: ensure '{}' implements a protocol that defines '{}'",
                    base_type, assoc_name, reason, base_type, assoc_name
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            AmbiguousAssociatedType {
                base_type,
                assoc_name,
                candidates,
                span,
            } => {
                let candidates_str = candidates
                    .iter()
                    .map(|c| c.as_str())
                    .collect::<Vec<_>>()
                    .join(", ");
                let mut builder = DiagnosticBuilder::error().code("E423").message(format!(
                    "ambiguous associated type '{}.{}'\n  \
                         multiple implementations define '{}': {}\n  \
                         help: qualify with the specific protocol: Protocol.{}",
                    base_type, assoc_name, assoc_name, candidates_str, assoc_name
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            NegativeBoundViolated { ty, protocol, span } => {
                let mut builder = DiagnosticBuilder::error().code("E424").message(format!(
                    "negative bound violated\n  \
                         type '{}' implements '{}', but '!{}' was required\n  \
                         note: negative bounds exclude types that implement the protocol",
                    ty, protocol, protocol
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            SpecializationOverlap {
                ty,
                impl1,
                impl2,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E425").message(format!(
                    "specialization overlap for type '{}'\n  \
                         conflicting implementations:\n  \
                         - {}\n  \
                         - {}\n  \
                         help: use negative bounds or @specialize to disambiguate",
                    ty, impl1, impl2
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            HKTBoundNotSatisfied {
                type_constructor,
                protocol,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E426").message(format!(
                    "higher-kinded bound not satisfied\n  \
                         type constructor '{}' does not implement '{}'\n  \
                         help: implement '{}' for '{}' or use a different type constructor",
                    type_constructor, protocol, protocol, type_constructor
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            // Inline assembly errors
            InvalidAsmConstType { found, span } => {
                let mut builder = DiagnosticBuilder::error().code("E803").message(format!(
                    "invalid type for inline assembly const operand: {}\n  \
                         help: const operands must be integer or pointer types",
                    found
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            AsmOutputNotLvalue { span } => {
                let mut builder = DiagnosticBuilder::error().code("E804").message(
                    "inline assembly output operand must be an lvalue\n  \
                         help: use a variable or field access, not a literal or expression",
                );
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            RecursionLimit(msg) => DiagnosticBuilder::error().code("E321")
                .message(format!("recursion limit exceeded: {}", msg))
                .build(),

            PositivityViolation {
                type_name,
                constructor,
                position,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E370").message(format!(
                    "positivity violation in type '{}' constructor '{}': {}",
                    type_name, constructor, position
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            AnalysisCancelled => DiagnosticBuilder::warning()
                .message("Analysis cancelled or deadline exceeded; no verdict is available")
                .build(),
            Other(msg) => DiagnosticBuilder::error().message(msg.as_str()).build(),

            SharedReferenceWrite { span } | UnknownRecordOrigin { span } => {
                let mut builder = DiagnosticBuilder::error().message(self.to_string());
                if let Some(span) = convert_span(*span) {
                    builder = builder.span(span);
                }
                builder.build()
            }

            DependentReceiverMutation { receiver, projection, mutation } => {
                let mut builder = DiagnosticBuilder::error().message(self.to_string());
                if let Some(span) = convert_span(*mutation) {
                    builder = builder.span(span);
                }
                if let Some(span) = convert_span(*projection) {
                    builder = builder.secondary_span(span, format!("this field projection uses `{receiver}` as a type index"));
                }
                builder.build()
            }

            InvalidCubicalDeclaration { message, span } => {
                let mut builder = DiagnosticBuilder::error().code("E405").message(message.as_str());
                if let Some(position) = convert_span(*span) {
                    builder = builder.span(position);
                }
                builder.build()
            }
            SourceRegistration { message, span } => {
                let mut builder = DiagnosticBuilder::error().message(message.as_str());
                if let Some(diag_span) = related_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }
            UniverseBinding { message, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .message(format!("invalid universe annotation: {message}"));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            OtherWithCode { code, msg } => DiagnosticBuilder::error()
                .code(code.as_str())
                .message(msg.as_str())
                .build(),

            InvalidVbcOperation { message, help, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E433").message(message.as_str()).help(help.as_str());
                if let Some(primary) = convert_span(*span) {
                    builder = builder.span(primary);
                }
                builder.build()
            }
            UnavailableRuntimeOperation { name, operation, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E434")
                    .message(format!("function `{name}` requires operation `{operation}`, unavailable in this runtime"))
                    .help("Use an implemented alternative or a runtime that provides this operation.");
                if let Some(primary) = convert_span(*span) {
                    builder = builder.span(primary);
                }
                builder.build()
            }
            OtherWithCodeSpanned { code, msg, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code(code.as_str())
                    .message(msg.as_str());
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            // Definite Assignment Analysis Errors (E201)
            UseOfUninitializedVariable { name, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E305").message(format!("use of uninitialized variable '{}'", name));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            PartiallyInitializedVariable {
                name,
                missing,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E305")
                .message(format!(
                    "use of partially initialized variable '{}' (missing: {})",
                    name, missing
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            UninitializedField { var, field, span } => {
                let mut builder = DiagnosticBuilder::error().code("E305")
                .message(format!(
                    "field '{}' of variable '{}' is not initialized",
                    field, var
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            UninitializedArrayElement { var, index, span } => {
                let mut builder = DiagnosticBuilder::error().code("E305")
                .message(format!(
                    "array element at index {} of '{}' is not initialized",
                    index, var
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            UninitializedTupleElement { var, index, span } => {
                let mut builder = DiagnosticBuilder::error().code("E305")
                .message(format!(
                    "tuple element {} of '{}' is not initialized",
                    index, var
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            IterationOverPartialArray { var, span, .. } => {
                let mut builder = DiagnosticBuilder::error().code("E305")
                .message(format!(
                    "cannot iterate over partially initialized array '{}'",
                    var
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            VisibilityError {
                name,
                visibility,
                module_path,
                span,
                declaration_span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E202")
                .message(format!(
                    "visibility error: '{}' is {} in module '{}'",
                    name, visibility, module_path
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                if let Some(declared) = declaration_span
                    .filter(|declared| declared != span && declared.start < declared.end)
                    .and_then(related_span)
                {
                    builder = builder.secondary_span(declared, "visibility declared here");
                }
                builder.build()
            }

            AmbiguousName {
                name,
                sources,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E105")
                .message(format!(
                    "ambiguous name: '{}' is imported from multiple modules: {}",
                    name, sources
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            CircularConstantDependency {
                cycle_path,
                constants_in_cycle,
                span,
            } => {
                // The renderer prints this diagnostic's own code, which is
                // E204.  The text used to open with a SECOND one — `E600:`,
                // a number this error stopped carrying — so a user saw
                // `error<E204>: E600: circular constant dependency …` and
                // `verum explain E600` answered about the context system.
                // `check-error-code-namespaces` now holds that class at zero.
                let mut msg = format!(
                    "circular constant dependency detected: {}\n  \
                     The following constants form a cycle:\n",
                    cycle_path
                );
                for constant in constants_in_cycle {
                    msg.push_str(&format!("    - {}\n", constant));
                }
                msg.push_str(
                    "  help: break the cycle by removing one of the dependencies\n  \
                     help: constants must have a well-defined evaluation order",
                );
                let mut builder = DiagnosticBuilder::error().code("E204").message(msg);
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder.build()
            }

            // Reference Aliasing Errors
            BorrowConflict {
                var,
                existing_borrow_span,
                existing_is_mut,
                new_borrow_span,
                new_is_mut,
            } => {
                let new_kind = if *new_is_mut { "mutable" } else { "immutable" };
                let existing_kind = if *existing_is_mut {
                    "mutable"
                } else {
                    "immutable"
                };
                let mut builder = DiagnosticBuilder::error().code("E310")
                .message(format!(
                    "cannot borrow `{}` as {} because it is already borrowed as {}",
                    var, new_kind, existing_kind
                ));
                if let Some(diag_span) = convert_span(*new_borrow_span) {
                    builder = builder.span(diag_span);
                }
                if let Some(origin) = related_span(*existing_borrow_span) {
                    builder = builder.secondary_span(
                        origin,
                        format!("previous {existing_kind} borrow occurs here"),
                    );
                }
                builder.build()
            }

            FieldBorrowConflict {
                var,
                field,
                existing_span,
                new_span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E311")
                .message(format!(
                    "cannot borrow `{}` because field `{}` is already borrowed",
                    var, field
                ));
                if let Some(diag_span) = convert_span(*new_span) {
                    builder = builder.span(diag_span);
                }
                if let Some(origin) = related_span(*existing_span) {
                    builder = builder.secondary_span(origin, "previous borrow of field occurs here");
                }
                builder.build()
            }

            DanglingReference {
                var,
                ref_span,
                drop_span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E312")
                .message(format!(
                    "`{}` does not live long enough - reference outlives referent",
                    var
                ));
                if let Some(diag_span) = convert_span(*ref_span) {
                    builder = builder.span(diag_span);
                }
                if let Some(drop) = drop_span.and_then(related_span) {
                    builder = builder.secondary_span(drop, "value goes out of scope here");
                }
                builder.build()
            }

            UnverifiedPayloadLoan { read_span, write_span, .. } => {
                let mut builder = DiagnosticBuilder::error().code("E312").message(self.to_string());
                if let Some(read) = convert_span(*read_span) {
                    builder = builder.span(read);
                }
                if read_span != write_span && let Some(write) = related_span(*write_span) {
                    builder = builder.secondary_span(write, "this write could replace the stored reference");
                }
                builder = builder.help(
                    "ensure the write does not alias or overwrite references stored in this value, or mark non-escaping borrow parameters with `@noescape`",
                );
                builder.build()
            }

            CheckedRefEscape { var, span } => {
                let mut builder = DiagnosticBuilder::error().code("E310")
                .message(format!(
                    "`&checked` reference to `{}` may escape through function call",
                    var
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note(
                    "&checked references have zero runtime overhead and cannot escape their scope",
                );
                builder = builder.add_note(
                    "help: use a managed reference (&T) instead, which has CBGR runtime checks",
                );
                builder.build()
            }

            MoveWhileBorrowed {
                var,
                move_span,
                borrow_span,
            } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E313").message(format!("cannot move `{}` while it is borrowed", var));
                if let Some(diag_span) = convert_span(*move_span) {
                    builder = builder.span(diag_span);
                }
                if let Some(origin) = related_span(*borrow_span) {
                    builder = builder.secondary_span(origin, "borrow occurs here");
                }
                builder.build()
            }

            AssignWhileBorrowed {
                var,
                assign_span,
                borrow_span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E314")
                .message(format!(
                    "cannot assign to `{}` while it is borrowed",
                    var
                ));
                if let Some(diag_span) = convert_span(*assign_span) {
                    builder = builder.span(diag_span);
                }
                if let Some(origin) = related_span(*borrow_span) {
                    builder = builder.secondary_span(origin, "borrow occurs here");
                }
                builder.build()
            }

            StackAllocationExceedsLimit { size, limit, span } => {
                let mut builder = DiagnosticBuilder::error().code("E320").message(format!(
                    "stack allocation exceeds safe limit ({} bytes exceeds {} byte limit)",
                    size, limit
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note("use Heap<T> or List<T> for large allocations");
                builder.build()
            }

            UnboundedRecursionDetected {
                func_name,
                span,
                cycle,
                detail,
            } => {
                let msg = match detail {
                    Some(d) => d.as_str().to_string(),
                    None => format!(
                        "potential stack overflow: unbounded recursion detected in function `{}`",
                        func_name
                    ),
                };
                let mut builder = DiagnosticBuilder::error().code("E321").message(msg);
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                if !cycle.is_empty() {
                    builder = builder.add_note(format!(
                        "recursion cycle: {}",
                        cycle
                            .iter()
                            .map(|s| s.as_str())
                            .collect::<Vec<_>>()
                            .join(" -> ")
                    ));
                }
                builder = builder.add_note(
                    "add @allow(unbounded_recursion) to suppress this warning if intentional",
                );
                builder.build()
            }

            LanguageLaw {
                code,
                message,
                help,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error()
                    .code(*code)
                    .message(message.clone());
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.help(help.clone());
                builder.build()
            }

            // ========== Import Resolution Errors ==========
            ImportItemNotFound {
                item_name,
                module_path,
                available_items,
                declared_in,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("E401").message(format!(
                    "cannot find `{}` in module `{}`",
                    item_name, module_path
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                // Add suggestions for similar items
                if !available_items.is_empty() {
                    let similar = find_similar_names(item_name.as_str(), available_items);
                    if !similar.is_empty() {
                        builder = builder.help(format!(
                            "did you mean one of these? {}",
                            similar
                                .iter()
                                .map(|s| format!("`{}`", s))
                                .collect::<Vec<_>>()
                                .join(", ")
                        ));
                    }
                    // Show a DETERMINISTIC and USEFUL sample of the surface.
                    //
                    // The previous form took the first 10 in iteration order.
                    // `ExportTable` is HashMap-backed, so that ten differed
                    // between runs — a diagnostic nobody can quote or compare.
                    // The surface also mixes three shapes: bare names, fully
                    // qualified ones (`core.term.layout.InfOperad`) and
                    // inherent methods (`Rect.split_horizontal`). Someone who
                    // mounted a bare name wants bare names, so those sort
                    // first, alphabetically within each group.
                    //
                    // The TOTAL leads the note. Without it a truncated list
                    // reads as the whole surface, and "my name is not in the
                    // ten shown" gets mistaken for "the module does not export
                    // it" — that misreading cost a full investigation once.
                    // WHERE THE NAME ACTUALLY LIVES, first, because it is
                    // the only line that can be acted on directly.
                    if !declared_in.is_empty() {
                        let shown: Vec<&str> =
                            declared_in.iter().take(3).map(|s| s.as_str()).collect();
                        builder = builder.help(format!(
                            "`{}` is declared in {}{}",
                            item_name,
                            shown
                                .iter()
                                .map(|m| format!("`{}`", m))
                                .collect::<Vec<_>>()
                                .join(", "),
                            if declared_in.len() > 3 {
                                format!(" (and {} more)", declared_in.len() - 3)
                            } else {
                                String::new()
                            }
                        ));
                    }
                    let mut sorted: Vec<&str> =
                        available_items.iter().map(|s| s.as_str()).collect();
                    sorted.sort_unstable_by(|a, b| {
                        (a.contains('.'), *a).cmp(&(b.contains('.'), *b))
                    });
                    let shown = sorted.len().min(10);
                    builder = builder.add_note(format!(
                        "module `{}` exports {} item(s); showing {}: {}",
                        module_path,
                        sorted.len(),
                        shown,
                        sorted[..shown].join(", ")
                    ));
                }
                builder.build()
            }

            ImportModuleNotFound {
                module_path,
                available_modules,
                notes,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E402")
                    .message(format!("module `{}` not found", module_path));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                // Resolution may try several source and archive routes. A
                // failed attempt needs its error, not an eagerly ranked list
                // of spelling suggestions that is discarded on later success.
                let names = find_similar_names(module_path.as_str(), available_modules);
                if !names.is_empty() {
                    builder = builder.help(format!(
                        "did you mean one of these modules? {}",
                        names
                            .iter()
                            .map(|s| format!("`{}`", s))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ));
                }
                for note in notes {
                    builder = builder.add_note(note.as_str());
                }
                builder = builder
                    .add_note("check that the module path is correct and the module is available");
                builder.build()
            }

            UndefinedFunction {
                func_name,
                similar_functions,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("E403")
                    .message(format!("undefined function `{}`", func_name));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                // Add suggestions for similar functions
                if !similar_functions.is_empty() {
                    builder = builder.help(format!(
                        "did you mean one of these? {}",
                        similar_functions
                            .iter()
                            .map(|s| format!("`{}`", s))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ));
                }
                builder = builder.add_note("ensure the function is defined or imported");
                builder.build()
            }

            ImpureMetaFunction {
                func_name,
                properties,
                span,
            } => {
                // E501: Meta function purity violation
                // Meta function purity: meta functions are implicitly pure (no IO, no mutation of non-meta state) — Meta functions are implicitly pure
                let mut builder = DiagnosticBuilder::error().code("E501").message(format!(
                    "meta function `{}` must be pure but has side effects: {}",
                    func_name, properties
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder
                    .add_note("meta functions run at compile-time and cannot have side effects");
                builder = builder
                    .help("remove IO, external state access, or mutation from the function body");
                builder.build()
            }

            InvalidMetaContext {
                func_name,
                invalid_contexts,
                span,
            } => {
                // E502: Invalid meta context usage
                // Meta contexts: meta functions have restricted context access (only compile-time-safe contexts) — Meta contexts
                let mut builder = DiagnosticBuilder::error()
                    .code("E502")
                    .message(format!(
                        "meta function `{}` uses runtime context(s) `{}` which are not available at compile-time",
                        func_name, invalid_contexts
                    ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder =
                    builder.add_note("meta functions can only use compiler-provided contexts");
                builder = builder.help("valid meta contexts: BuildAssets, TypeInfo, AstAccess, CompileDiag, MetaRuntime, MacroState");
                builder.build()
            }

            MetaRefinementViolation {
                type_name,
                position,
                argument,
                predicate,
                span,
            } => {
                // E506: a meta argument violates its parameter's refinement
                let mut builder = DiagnosticBuilder::error().code("E506").message(format!(
                    "meta argument {} of `{}` violates its refinement: `{}` does not satisfy `{}`",
                    position, type_name, argument, predicate
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder
                    .help("a refinement on a compile-time parameter is checked at compile time");
                builder.build()
            }

            ImpurePureFunction {
                func_name,
                properties,
                span,
            } => {
                // E503: Pure function purity violation
                let mut builder = DiagnosticBuilder::error().code("E503").message(format!(
                    "pure function `{}` has side effects: {}",
                    func_name, properties
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note(
                    "pure functions must not have IO, mutation, async, or external state access",
                );
                builder = builder.help(
                    "remove the `pure` modifier or eliminate side effects from the function body",
                );
                builder.build()
            }

            AsyncPropertyViolation { message, span } => {
                // E504: Async property enforcement
                let mut builder = DiagnosticBuilder::error()
                    .code("E504")
                    .message(message.to_string());
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note("async operations require async function context");
                builder.build()
            }

            NonProductiveCorecursion {
                func_name,
                unguarded_calls,
                span,
            } => {
                // E505: Non-productive corecursive function
                let mut builder = DiagnosticBuilder::error().code("E505").message(format!(
                    "cofix function `{}` is non-productive: unguarded recursive calls: {}",
                    func_name, unguarded_calls
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note(
                    "every recursive call in a cofix function must be wrapped by at least one \
                     coinductive constructor (guard depth ≥ 1)",
                );
                builder = builder.help(
                    "wrap the recursive call inside a constructor of the coinductive return type, \
                     e.g. `Stream.cons(head, recursive_call())`",
                );
                builder.build()
            }

            // Quote hygiene errors (M400-M409)
            // Quote hygiene: macro-generated code uses hygienic naming to prevent variable capture and scope pollution — Quote Hygiene
            UnboundSpliceVariable { var_name, span } => {
                let mut builder = DiagnosticBuilder::error().code("M400").message(format!(
                    "unbound splice variable `{}` - not in scope at quote evaluation",
                    var_name
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note("splice variables must be bound in the enclosing scope");
                builder = builder.help("ensure the variable is defined before the quote block");
                builder.build()
            }

            UnquoteOutsideQuote { expr, span } => {
                let mut builder = DiagnosticBuilder::error().code("M401").message(format!(
                    "splice/unquote `${{{}}}` used outside of quote block",
                    expr
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note("splice expressions are only valid inside quote blocks");
                builder =
                    builder.help("wrap the code in a quote block or use a regular expression");
                builder.build()
            }

            AccidentalCapture {
                var_name,
                inner_span,
                outer_span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("M402").message(format!(
                    "accidental variable capture - `{}` in quote shadows outer binding",
                    var_name
                ));
                if let Some(diag_span) = convert_span(*inner_span) {
                    builder = builder.span(diag_span);
                }
                builder =
                    builder.add_note(format!("outer binding at position {}", outer_span.start));
                builder = builder.help("use a different name or explicitly capture with gensym");
                builder.build()
            }

            GensymCollision { symbol, span } => {
                let mut builder = DiagnosticBuilder::error().code("M403").message(format!(
                    "gensym collision - generated symbol `{}` collides with user-defined name",
                    symbol
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note("generated symbols should be unique");
                builder = builder.help("avoid using names that look like gensyms (e.g., __name_N)");
                builder.build()
            }

            ScopeResolutionFailure { name, span } => {
                let mut builder = DiagnosticBuilder::error().code("M404").message(format!(
                    "scope resolution failure - cannot resolve `{}` in quote",
                    name
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note("name resolution in quotes follows hygiene rules");
                builder = builder.help("check that the name is properly bound and visible");
                builder.build()
            }

            StageMismatch {
                expected,
                actual,
                span,
            } => {
                let mut builder = DiagnosticBuilder::error().code("M405").message(format!(
                    "stage mismatch - expected stage {}, found stage {}",
                    expected, actual
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note("stage escapes must match the quote's target stage");
                builder = builder.help(format!(
                    "use $(stage {}){{...}} to escape to stage {}",
                    expected, expected
                ));
                builder.build()
            }

            LiftTypeMismatch { ty, reason, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("M406")
                    .message(format!("cannot lift type `{}` - {}", ty, reason));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note(
                    "lift() can only convert values whose types can be represented as code",
                );
                builder = builder.help("use splice ($) for values that are already code, or restructure to avoid lifting unliftable types");
                builder.build()
            }

            InvalidStageEscape { reason, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("M407")
                    .message(format!("invalid stage escape - {}", reason));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note("stage escapes must reference valid compilation stages");
                builder = builder.help(
                    "check that the stage number is valid and the escape is in a valid context",
                );
                builder.build()
            }

            UndeclaredCapture { var_name, span } => {
                let mut builder = DiagnosticBuilder::error().code("M408").message(format!(
                    "undeclared capture of meta-level binding `{}` - use $var or lift(var)",
                    var_name
                ));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note(
                    "bare identifiers in quotes cannot directly reference meta-level bindings",
                );
                builder = builder.help(format!(
                    "use ${} to splice the value, or lift({}) to convert it to syntax",
                    var_name, var_name
                ));
                builder.build()
            }

            RepetitionMismatch { reason, span } => {
                let mut builder = DiagnosticBuilder::error()
                    .code("M409")
                    .message(format!("repetition mismatch - {}", reason));
                if let Some(diag_span) = convert_span(*span) {
                    builder = builder.span(diag_span);
                }
                builder = builder.add_note("all repetition variables must have the same length");
                builder = builder
                    .help("ensure all lists/iterables in the repetition have matching lengths");
                builder.build()
            }
        }
    }
}

/// Find similar names with exact bounded distances and stable candidate order.
fn find_similar_names<'a>(target: &str, candidates: &'a [Text]) -> List<&'a str> {
    let target_lower = target.to_lowercase();
    let target_len = target_lower.chars().count();
    let mut query = verum_diagnostics::name_distance::EditDistance::new(&target_lower);
    let mut similar: List<(&'a str, usize)> = candidates.iter().filter_map(|candidate| {
        let lower = candidate.to_lowercase();
        // For a prefix, inserting the suffix attains the character-count lower
        // bound exactly, even when it exceeds the ordinary suggestion threshold.
        let distance = if lower.starts_with(target_lower.as_str()) || target_lower.starts_with(lower.as_str()) {
            Some(target_len.abs_diff(lower.chars().count()))
        } else {
            query.within(&lower, 2)
        }?;
        Some((candidate.as_str(), distance))
    }).collect();
    similar.sort_by_key(|(_, distance)| *distance);
    similar.into_iter().take(3).map(|(name, _)| name).collect()
}

pub type Result<T> = std::result::Result<T, TypeError>;

/// Performance metrics for type checking
#[derive(Debug, Clone, Default)]
pub struct TypeCheckMetrics {
    /// Number of synthesis operations
    pub synth_count: usize,
    /// Number of checking operations
    pub check_count: usize,
    /// Number of unifications
    pub unify_count: usize,
    /// Time spent in type checking (microseconds)
    pub time_us: u64,
    /// Number of refinement checks
    pub refinement_checks: usize,
    /// Number of protocol checks
    pub protocol_checks: usize,
    /// Metadata implementations examined while building lazy owner indexes.
    pub metadata_impl_index_entries: usize,
    /// Metadata implementations examined by target-specific lazy registration.
    pub metadata_impl_candidates: usize,
}

impl TypeCheckMetrics {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn report(&self) -> Text {
        format!(
            "Type checking metrics:\n\
             - Synthesis ops: {}\n\
             - Checking ops: {}\n\
             - Unifications: {}\n\
             - Refinement checks: {}\n\
             - Protocol checks: {}\n\
             - Metadata impl index entries: {}\n\
             - Metadata impl candidates: {}\n\
             - Time: {} μs ({:.2} ms)",
            self.synth_count,
            self.check_count,
            self.unify_count,
            self.refinement_checks,
            self.protocol_checks,
            self.metadata_impl_index_entries,
            self.metadata_impl_candidates,
            self.time_us,
            self.time_us as f64 / 1000.0
        )
        .into()
    }
}
