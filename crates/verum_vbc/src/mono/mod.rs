//! VBC Monomorphization
//!
//! This module implements generic function specialization for VBC bytecode.
//! It is used by the compilation phase to specialize generic functions with
//! concrete type arguments.
//!
//! # Architecture
//!
//! ```text
//! VBC Module (with generics)
//!  │
//!  ▼
//! ┌─────────────────────────────────────────┐
//! │ VBC MONOMORPHIZATION │
//! │ │
//! │ 1. Build InstantiationGraph │
//! │ 2. Apply TypeSubstitution │
//! │ 3. Specialize bytecode │
//! │ 4. Run optimization passes │
//! │ 5. Cache results │
//! └─────────────────────────────────────────┘
//!  │
//!  ▼
//! VBC Module (fully monomorphized)
//! ```
//!
//! # Modules
//!
//! - [`graph`]: Instantiation tracking and dependency graph
//! - [`substitution`]: Type parameter substitution
//! - [`specializer`]: Bytecode specialization
//! - [`optimizer`]: Post-specialization optimization
//! - [`cache`]: Persistent specialization cache
//!
//! Monomorphization pipeline: (1) Resolution phase checks stdlib precompiled cache, then
//! persistent cache, scheduling misses for specialization. (2) Specialization phase loads
//! generic VBC, applies type substitution (replacing TypeRef::Param with concrete types),
//! and optimizes. (3) Merge phase combines user module VBC with stdlib precompiled and
//! newly monomorphized functions into a final fully-specialized VBC module. This enables
//! zero-overhead generics in AOT and optimized interpreter execution.

mod cache;
mod discovery;
mod ranked_closures;
pub use ranked_closures::{RankedClosureSites, RankedFormation};
mod resource_branches;
mod graph;
mod merger;
mod method_calls;
mod optimizer;
mod phase;
mod resolver;
mod specializer;
mod substitution;

pub use cache::MonomorphizationCache;
pub(crate) use discovery::{
    canonical_argument_view,
    check_callable_signature, closed_method_bodies_with_defer, closed_signature, closed_storage,
    concrete as is_concrete_type, concrete_call, witnessed_signature,
};
pub(crate) use graph::MAX_TYPE_REF_DEPTH;
pub use discovery::{canonical_type_args, discover_call_instantiations, module_instantiations, program_instantiations, record_concrete_instantiation};
pub use graph::{
    CallSite, InstantiationGraph, InstantiationKey, InstantiationRequest, SourceLocation,
};
pub use merger::{FunctionMapping, MergeError, MergeStats, ModuleMerger};
#[cfg(feature = "codegen")]
pub(crate) use method_calls::infer_operand_bindings;
pub(crate) use method_calls::{match_declared_types, match_declared_types_in_scope, unify as unify_declared_types};
pub use optimizer::{OptimizationStats, SpecializationOptimizer};
pub use phase::{
    MonoPhaseConfig, MonoPhaseError, MonoPhaseResult, MonomorphizationPhase, monomorphize,
    monomorphize_minimal, monomorphize_with_core,
};
pub use resolver::{
    CacheMetadata, MonomorphizationResolver, ResolvedSpecialization, ResolverError, ResolverStats,
    Version,
};
pub use specializer::{
    BytecodeSpecializer, SpecializationError, SpecializedFunction, SpecializerStats, TypeLayout,
};
pub(crate) use substitution::checked_witness_count;
pub use substitution::{SubstitutionError, TypeSubstitution, lift_free_parameters};

/// Metrics for monomorphization.
#[derive(Debug, Clone, Default)]
pub struct MonoMetrics {
    /// Total instantiations processed.
    pub total_instantiations: usize,
    /// Cache hits (stdlib precompiled or persistent cache).
    pub cache_hits: usize,
    /// New specializations generated.
    pub new_specializations: usize,
    /// Stdlib precompiled hits.
    pub stdlib_hits: usize,
    /// Total bytecode generated (bytes).
    pub bytecode_generated: usize,
    /// Time spent in monomorphization.
    pub duration_ms: u64,
}
