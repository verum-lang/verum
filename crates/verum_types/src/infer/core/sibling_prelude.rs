//! Local to a single interpreted project check. Share only the archive
//! registration and implicit import, before any user declaration or proof.

use super::{
    Map, ModuleRegistry, PreludeSeed, Set, Text, TypeChecker, collect_named_types_from_module,
};
use crate::{
    protocol::{CoherenceMode, ProtocolBound},
    ty::{Type, TypeVar},
};
use std::sync::Arc;
use verum_ast::{ItemKind, Module, decl::TypeDeclBody};
use verum_common::List;

/// A successful embedded prelude, captured before preparing the first user item.
/// The caller keeps one fixed session policy and discards it at the end of the pass.
pub struct SiblingPrelude {
    seed: Arc<PreludeSeed>,
    // Pin the data behind generation() until the last possible comparison.
    registry: ModuleRegistry,
    metadata: Arc<crate::core_metadata_index::CoreMetadataIndex>,
    owner: Text,
    roots: Set<Text>,
    impl_receipts: Map<usize, Set<Text>>,
    inherent_receipts: Set<(Text, usize)>,
    tail: Set<Text>,
    type_registry: crate::type_registry::TypeRegistry,
    // Existential and higher-rank schemes can refer to bounds not carried
    // inline in their Type. Keep the evidence under the very same variables.
    type_var_bounds: Map<TypeVar, List<ProtocolBound>>,
    type_var_type_bounds: Map<TypeVar, List<Type>>,
    hkt_type_var_by_name: Map<Text, TypeVar>,
}

impl SiblingPrelude {
    /// A source glob, alias, extra import or nested module always follows the
    /// ordinary import path, including its visibility checks and diagnostics.
    pub fn eligible(path: &str, module: &Module) -> bool {
        let Some((first, rest)) = module.items.split_first() else {
            return false;
        };
        path.contains('.')
            && !matches!(path.split('.').next(), Some("core" | "std"))
            && module.attributes.is_empty()
            && verum_ast::prelude::is_injected_prelude_mount(first, module.file_id)
            && rest.iter().all(|item| {
                // Verification policy is applied to the actual declaration.
                // Other attributes (including cfg) can change its surface.
                let verification_only = item.attributes.iter().all(|a| a.is_named("verify"));
                match &item.kind {
                    ItemKind::Function(function) => {
                        verification_only
                            && function.attributes.iter().all(|a| a.is_named("verify"))
                            && function.std_attr.is_none()
                            && function.params.iter().all(|p| p.attributes.is_empty())
                    }
                    ItemKind::Theorem(proof)
                    | ItemKind::Lemma(proof)
                    | ItemKind::Corollary(proof) => {
                        verification_only
                            && proof.attributes.iter().all(|a| a.is_named("verify"))
                            && proof.params.iter().all(|p| p.attributes.is_empty())
                    }
                    // Constant types participate in the root comparison. Unit
                    // carriers can shadow an archive name, but introduce no
                    // fields, constructors with payloads or implementations.
                    ItemKind::Const(c) => item.attributes.is_empty() && c.generics.is_empty(),
                    ItemKind::Type(ty) => {
                        item.attributes.is_empty()
                            && ty.attributes.is_empty()
                            && matches!(ty.body, TypeDeclBody::Unit)
                            && ty.generics.is_empty()
                            && ty.value_params.is_empty()
                            && ty.resource_modifier.is_none()
                            && ty.generic_where_clause.is_none()
                            && ty.meta_where_clause.is_none()
                    }
                    _ => false,
                }
            })
    }

    /// Call only after successful registration and import with a stable registry.
    pub fn capture(
        checker: &TypeChecker,
        module: &Module,
        before: &ModuleRegistry,
    ) -> Option<Self> {
        let metadata = Arc::clone(checker.core_metadata.as_ref()?);
        let registry = checker.module_registry.read().clone();
        let registration = &checker.source_type_registration;
        if !Self::eligible(checker.current_module_path.as_str(), module)
            || before.has_observations()
            || registry.generation() != before.generation()
            // A context without an archive owner binds to the consumer.
            || metadata.context_decl_nodes().keys().any(|name| {
                !metadata.context_declaring_modules().contains_key(name)
            })
            || registry.has_observations()
            || checker.analysis_control.is_some()
            // clone_fresh_identity intentionally clears coherence warnings.
            || checker.protocol_checker.read().coherence_mode() != CoherenceMode::Strict
            || registration.metadata_members.is_some()
            || !registration.pending_dyn_checks.is_empty()
            || !registration.pending_generic_glue_transfers.is_empty()
            || !registration.pending_contextual_results.is_empty()
            || !registration.pending_scalar_calls.is_empty()
            || !registration.mounted_types.is_empty()
            || !checker.metadata_inherent_loading.is_empty()
            || !checker.metadata_source_impl_loading.is_empty()
            || !checker.explicit_imports.is_empty()
            || !checker.classification_map.is_empty()
            || !checker.resolved_call_targets.is_empty()
            || !checker.deref_adjustments.is_empty()
            || !checker.pending_ambiguity.is_empty()
            || !checker.pending_protocol_static_calls.is_empty()
            || !checker.pending_method_overloads.is_empty()
            || checker.pending_arity_mismatch.is_some()
            || !checker.pending_value_obligations.is_empty()
            || !checker.deferred_verification_goals.is_empty()
            || !checker.deferred_constraints.is_empty()
            || !checker.unifier.save_substitution().is_empty()
        {
            if std::env::var_os("VERUM_TRACE_PHASES").is_some() {
                eprintln!(
                    "[sibling prelude] capture declined, changed_registry={} explicit={} mounted={} classified={} substitution={} coherence={:?}",
                    registry.generation() != before.generation(),
                    checker.explicit_imports.len(),
                    registration.mounted_types.len(),
                    checker.classification_map.len(),
                    !checker.unifier.save_substitution().is_empty(),
                    checker.protocol_checker.read().coherence_mode()
                );
            }
            return None;
        }
        let seed = checker.capture_prelude_state(&registry, Set::new())?;
        let mut roots = Set::new();
        collect_named_types_from_module(module, &mut roots);
        Some(Self {
            seed,
            registry,
            metadata,
            owner: checker.current_module_path.clone(),
            roots,
            impl_receipts: checker.metadata_impl_receipts.clone(),
            inherent_receipts: checker.metadata_inherent_receipts.clone(),
            tail: checker.stdlib_tail_registered.clone(),
            type_registry: checker.type_registry.clone(),
            type_var_bounds: checker.type_var_bounds.clone(),
            type_var_type_bounds: checker.type_var_type_bounds.clone(),
            hkt_type_var_by_name: checker.hkt_type_var_by_name.clone(),
        })
    }

    /// A miss leaves the freshly configured checker untouched. Registration
    /// sorts its input set, so equal sets give the same registration order.
    pub fn fork(&self, configured: &TypeChecker, module: &Module) -> Option<Box<TypeChecker>> {
        let path = configured.current_module_path.as_str();
        let registry = configured.module_registry.read();
        let methods_equal = {
            let guard = configured.inherent_methods.read();
            (self.seed.inherent_methods.is_empty() && guard.is_empty())
                || self.seed.inherent_methods == *guard
        };
        if !Self::eligible(path, module)
            || self.owner.as_str().rsplit_once('.').map(|p| p.0)
                != path.rsplit_once('.').map(|p| p.0)
            || !Arc::ptr_eq(&self.metadata, configured.core_metadata.as_ref()?)
            || registry.has_observations()
            || registry.generation() != self.registry.generation()
            || configured.cfg_evaluator.config() != &self.seed.target_config
            || configured.current_cog_name != self.seed.current_cog_name
            || configured.higher_kinded_protocols_enabled
                != self.seed.higher_kinded_protocols_enabled
            || configured.generic_associated_types_enabled
                != self.seed.generic_associated_types_enabled
            || configured.protocol_checker.read().coherence_mode() != CoherenceMode::Strict
            || configured.analysis_control.is_some()
            // A fork creates fresh refinement state. The caller must install
            // its module-local dependent checker after choosing the fork.
            || configured.has_dependent_types()
            || !configured.diagnostics.is_empty()
            || !configured.deferred_soundness_errors.is_empty()
            || !configured.deferred_refinement_names.is_empty()
            || !configured.diagnostic_sources().is_empty()
            || !methods_equal
        {
            if std::env::var_os("VERUM_TRACE_PHASES").is_some() {
                eprintln!(
                    "[sibling prelude] fork declined, changed_registry={} changed_methods={}",
                    registry.generation() != self.registry.generation(),
                    !methods_equal
                );
            }
            return None;
        }
        let mut roots = Set::new();
        collect_named_types_from_module(module, &mut roots);
        if roots != self.roots {
            if std::env::var_os("VERUM_TRACE_PHASES").is_some() {
                eprintln!("[sibling prelude] different registration roots");
            }
            return None;
        }
        // Like with_shared_methods, keep the session's single method table
        // and do not opt into the frozen source checker's projection resolver.
        let mut fork = TypeChecker::fork_seed(&self.seed, configured.inherent_methods.clone());
        fork.prelude_seed = None;
        fork.prelude_seed_applied = false;
        fork.set_module_registry(configured.module_registry.clone());
        fork.lazy_resolver = configured.lazy_resolver.clone();
        fork.current_module_path = configured.current_module_path.clone();
        fork.core_metadata = configured.core_metadata.clone();
        fork.metadata_names = configured.metadata_names.clone();
        fork.metadata_source_owners = configured.metadata_source_owners.clone();
        fork.metadata_impls_by_owner = configured.metadata_impls_by_owner.clone();
        fork.metadata_impl_receipts = self.impl_receipts.clone();
        fork.metadata_inherent_receipts = self.inherent_receipts.clone();
        fork.stdlib_tail_registered = self.tail.clone();
        fork.type_registry = self.type_registry.clone();
        fork.type_var_bounds = self.type_var_bounds.clone();
        fork.type_var_type_bounds = self.type_var_type_bounds.clone();
        fork.hkt_type_var_by_name = self.hkt_type_var_by_name.clone();
        Some(fork)
    }

    /// Fork directly from session-level inputs without constructing and
    /// discarding a throwaway `TypeChecker` on every sibling hit.
    ///
    /// Preserves every guard from [`Self::fork`]: a miss returns `None` so the
    /// caller runs the full configuration + declaration registration path.
    #[allow(clippy::too_many_arguments)]
    pub fn fork_direct(
        &self,
        module_path: &str,
        module: &Module,
        module_registry: &verum_common::Shared<parking_lot::RwLock<ModuleRegistry>>,
        lazy_resolver: Option<&verum_modules::SharedModuleResolver>,
        inherent_methods: &verum_common::Shared<
            parking_lot::RwLock<Map<Text, Map<Text, crate::context::TypeScheme>>>,
        >,
        library: &crate::CoreMetadataSnapshot,
        target_config: &verum_ast::cfg::TargetConfig,
        higher_kinded_protocols_enabled: bool,
        generic_associated_types_enabled: bool,
        coherence_mode: CoherenceMode,
    ) -> Option<Box<TypeChecker>> {
        if !Self::eligible(module_path, module)
            || self.owner.as_str().rsplit_once('.').map(|p| p.0)
                != module_path.rsplit_once('.').map(|p| p.0)
            || !Arc::ptr_eq(&self.metadata, library.index())
            || target_config != &self.seed.target_config
            || !self.seed.current_cog_name.is_empty()
            || higher_kinded_protocols_enabled != self.seed.higher_kinded_protocols_enabled
            || generic_associated_types_enabled != self.seed.generic_associated_types_enabled
            || coherence_mode != CoherenceMode::Strict
        {
            return None;
        }
        {
            let registry = module_registry.read();
            if registry.has_observations() || registry.generation() != self.registry.generation() {
                if std::env::var_os("VERUM_TRACE_PHASES").is_some() {
                    eprintln!("[sibling prelude] fork_direct declined, changed_registry=true");
                }
                return None;
            }
        }
        {
            let guard = inherent_methods.read();
            let methods_equal = (self.seed.inherent_methods.is_empty() && guard.is_empty())
                || self.seed.inherent_methods == *guard;
            if !methods_equal {
                if std::env::var_os("VERUM_TRACE_PHASES").is_some() {
                    eprintln!("[sibling prelude] fork_direct declined, changed_methods=true");
                }
                return None;
            }
        }
        let mut roots = Set::new();
        collect_named_types_from_module(module, &mut roots);
        if roots != self.roots {
            if std::env::var_os("VERUM_TRACE_PHASES").is_some() {
                eprintln!("[sibling prelude] different registration roots");
            }
            return None;
        }
        let mut fork = TypeChecker::fork_seed(&self.seed, inherent_methods.clone());
        fork.prelude_seed = None;
        fork.prelude_seed_applied = false;
        fork.set_module_registry(module_registry.clone());
        fork.lazy_resolver = lazy_resolver.cloned();
        fork.current_module_path = Text::from(module_path);
        fork.core_metadata = Some(Arc::clone(library.index()));
        fork.metadata_names = std::cell::OnceCell::from(Arc::clone(&library.names));
        fork.metadata_source_owners = Arc::clone(&library.source_owners);
        fork.metadata_impls_by_owner = library.implementations.clone();
        fork.metadata_impl_receipts = self.impl_receipts.clone();
        fork.metadata_inherent_receipts = self.inherent_receipts.clone();
        fork.stdlib_tail_registered = self.tail.clone();
        fork.type_registry = self.type_registry.clone();
        fork.type_var_bounds = self.type_var_bounds.clone();
        fork.type_var_type_bounds = self.type_var_type_bounds.clone();
        fork.hkt_type_var_by_name = self.hkt_type_var_by_name.clone();
        Some(fork)
    }
}
