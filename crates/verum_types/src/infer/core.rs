//! TypeChecker construction and stdlib bootstrap methods.
//!
//! Contains the primary constructor (`new`), stdlib-loading entry points,
//! metadata-driven inherent-method registration, and the core factory methods
//! (`with_minimal_context`, `new_with_core`, `new_with_core_eager`).

#[allow(unused_imports)]
use crate::const_eval::ConstEvaluator;
#[allow(unused_imports)]
use crate::context::{TypeContext, TypeScheme};
#[allow(unused_imports)]
use crate::context_check::{ContextChecker, ContextRequirement, ContextSet};
#[allow(unused_imports)]
use crate::integer_hierarchy::IntegerHierarchy;
#[allow(unused_imports)]
use crate::meta_context::{MetaContextValidation, MetaContextValidator};
#[allow(unused_imports)]
use crate::operator_protocols::{OperatorProtocols, OutputStrategy};
#[allow(unused_imports)]
use crate::protocol::ProtocolChecker;
#[allow(unused_imports)]
use crate::refinement::RefinementChecker;
#[allow(unused_imports)]
use crate::stage_checker::{StageChecker, StageConfig};
#[allow(unused_imports)]
use crate::subtype::Subtyping;
#[allow(unused_imports)]
use crate::ty::{Type, TypeVar};
#[allow(unused_imports)]
use crate::unify::Unifier;
#[allow(unused_imports)]
use crate::{Result, TypeError, TypeCheckMetrics};
use super::helpers::parse_descriptor_type_string;
use crate::core_metadata_index::TypeDescriptorRef;
#[allow(unused_imports)]
use super::{
    TypeChecker, FunctionContract, DeferredConstraint, DeferredVerificationGoal,
    GeneratorContext, InferenceDepthGuard, InferMode, InferResult, InferWork,
    GlobalDepthGuard, ThreadLocalDepthGuard, TypeResolutionCycleGuard, NormalizeTypeCycleGuard,
    WKT_HEAP, WKT_RESULT, WKT_SHARED,
    DEREF_COERCION_DEPTH, GLOBAL_CALL_DEPTH, NORMALIZE_DEPTH,
    AST_TO_TYPE_DEPTH, TYPE_RESOLUTION_STACK, NORMALIZE_TYPE_STACK,
    MAX_INFERENCE_DEPTH,
    read_param_classification,
    collect_inline_mount_reexports_recursive, has_declassify_attr_on_function,
    collect_named_types_from_module,
    register_variant_signature_for_lazy,
};
#[allow(unused_imports)]
use std::cell::Cell;
#[allow(unused_imports)]
use std::time::Instant;
#[allow(unused_imports)]
use verum_ast::{BinOp, Block, Expr, ExprKind, LiteralKind, Stmt, StmtKind, TokenTree, UnOp, Item};
#[allow(unused_imports)]
use verum_ast::decl::{
    FunctionBody, FunctionDecl, FunctionParamKind, ImplDecl, RecordField, TypeDecl, TypeDeclBody,
    ContextDecl, ProtocolDecl, Visibility, MountDecl, MountTree, MountTreeKind, ResourceModifier,
};
#[allow(unused_imports)]
use verum_ast::pattern::Pattern;
#[allow(unused_imports)]
use verum_ast::span::{Span, Spanned};
#[allow(unused_imports)]
use verum_ast::ty::{Ident, Path};
#[allow(unused_imports)]
use verum_diagnostics::{Diagnostic, DiagnosticBuilder};
#[allow(unused_imports)]
use verum_common::well_known_types::WellKnownType as WKT;
#[allow(unused_imports)]
use verum_common::well_known_types::type_names as wkt_names;
#[allow(unused_imports)]
use verum_common::{Heap, List, Map, Maybe, Set, Shared, Text, ToText};
#[allow(unused_imports)]
use verum_modules::{ModulePath, ModuleRegistry, NameResolver, resolve_import, resolver::NameKind};

impl TypeChecker {
    /// Seed computational properties for a whole module BEFORE any item
    /// is checked: which names are mutable global state, and every
    /// function's properties to a fixpoint.
    ///
    /// Every driver that walks a module's items has to call this, and
    /// the reason is measurable in three lines: without it a `pure fn`
    /// calling an impure function DECLARED LATER is accepted, because
    /// the `Call` arm looks the callee up, finds nothing, and adds
    /// nothing (T0985). A read or write of a `static mut` is likewise
    /// invisible until the static's NAME is known (T0982).
    pub fn seed_module_properties(&mut self, items: &[verum_ast::Item]) {
        self.property_inferrer.seed_from_items(items);
    }

    // ========================================================================
    // #91 Phase 3 — pre-resolved-static-call side-table API.
    //
    // The typechecker writes to the side-table during inference at every
    // method-call resolution success point.  After type checking
    // completes, `commit_resolved_call_targets` drains the table into
    // the AST so the VBC codegen's fast path picks up the resolutions.
    //
    // Architectural rationale lives on the field's docstring at
    // `TypeChecker::resolved_call_targets` (infer/mod.rs).
    // ========================================================================

    /// Concrete receiver calls select an inherent declaration first. Protocol-only
    /// collisions leave the single-slot cache empty for ordinary protocol dispatch.
    pub(crate) fn register_inherent_method_guarded(
        &mut self,
        type_name: verum_common::Text,
        method_name: verum_common::Text,
        mut scheme: crate::context::TypeScheme,
        from_protocol_impl: bool,
    ) {
        scheme.declared_inherent = !from_protocol_impl;
        self.record_method_publication(&type_name, &method_name, &scheme);
        let overload_key = (type_name.clone(), method_name.clone());
        // The receiver alone cannot instantiate an implementation parameter
        // bound by an associated equality. Protocol selection proves the
        // equality before instantiating the selected method.
        if from_protocol_impl
            && scheme
                .receiver_kind
                .is_some_and(|kind| kind != crate::core_metadata::ReceiverKind::None)
            && let Some(receiver) = &scheme.impl_self_type
        {
            let receiver_vars = receiver.free_vars();
            let needs_selection = scheme
                .where_clauses
                .iter()
                .flat_map(|clause| &clause.bounds)
                .flat_map(|bound| bound.associated_types.values())
                .any(|value| {
                    value
                        .free_vars()
                        .iter()
                        .any(|var| scheme.vars.contains(var) && !receiver_vars.contains(var))
                });
            if needs_selection {
                let mut cache = self.inherent_methods.write();
                if let Some(methods) = cache.get_mut(&type_name) {
                    if methods
                        .get(&method_name)
                        .is_some_and(|method| method.declared_inherent)
                    {
                        return;
                    }
                    methods.remove(&method_name);
                }
                drop(cache);
                self.inherent_overloaded_methods.insert(overload_key);
                return;
            }
        }
        if self.inherent_overloaded_methods.contains(&overload_key) {
            if from_protocol_impl {
                // Another protocol instantiation cannot resurrect a
                // poisoned slot.
                return;
            }
            // An INHERENT `implement T { fn m }` is more specific than
            // the whole colliding protocol family — it un-poisons the
            // name and claims the slot.
            self.inherent_overloaded_methods.remove(&overload_key);
        }
        let mut methods_guard = self.inherent_methods.write();
        let methods = methods_guard.entry(type_name).or_default();
        let Some(existing) = methods.get(&method_name) else {
            methods.insert(method_name, scheme);
            return;
        };
        if scheme.declared_inherent {
            // The source declaration owns the contract even when a cached
            // protocol method happens to have the same callable type.
            methods.insert(method_name, scheme);
        } else if !existing.declared_inherent {
            let same_callable_source = match (&scheme.callable_source, &existing.callable_source) {
                (Some((o1, s1)), Some((o2, s2))) => {
                    o1 == o2 && (std::ptr::eq(&**s1, &**s2) || s1 == s2)
                }
                (None, None) => true,
                _ => false,
            };
            // Re-entering the same import can freshen every quantifier of a
            // single implementation. Its lexical identity survives freshening.
            let same_protocol_member = scheme.protocol_implementation.is_some()
                && scheme.protocol_implementation == existing.protocol_implementation
                && scheme.callable_source.is_some()
                && same_callable_source;
            if !same_protocol_member
                && (existing.ty != scheme.ty
                    || existing.impl_self_type != scheme.impl_self_type
                    || !same_callable_source)
            {
                methods.remove(&method_name);
                drop(methods_guard);
                self.inherent_overloaded_methods.insert(overload_key);
            }
        }
    }

    /// Publish the qualified value and the method slot from the same selection.
    /// A protocol implementation cannot overwrite an inherent associated function.
    pub(super) fn register_static_method(
        &mut self,
        owner: &Text,
        name: &Text,
        scheme: TypeScheme,
        from_protocol_impl: bool,
    ) {
        let key = Text::from(format!("$static${name}"));
        self.register_inherent_method_guarded(owner.clone(), key.clone(), scheme, from_protocol_impl);
        let qualified = format!("{owner}.{name}");
        match self.inherent_methods.read().get(owner).and_then(|methods| methods.get(&key)) {
            Some(selected) => self.ctx.env.insert(qualified, selected.clone()),
            None => { self.ctx.env.remove(&qualified); }
        }
    }

    /// A default applies to the implementation's own receiver. Include that
    /// receiver in specialization gating even when a sibling overrides it.
    pub(super) fn register_inherited_method(
        &mut self,
        owner: &Text,
        name: &Text,
        scheme: crate::context::TypeScheme,
        checks_consumed_result: bool,
    ) {
        // A cached inherent entry does not identify the declaring protocol.
        // A consuming default that may transfer a loan must select that
        // declaration and discharge its borrowed-member conditions.
        let needs_consumed_origin = scheme.receiver_kind == Some(crate::core_metadata::ReceiverKind::SelfValue)
            && matches!(&scheme.ty, Type::Function { params, return_type, .. }
                if checks_consumed_result || (params.is_empty() && self.carries_stored_loan(return_type)));
        if needs_consumed_origin || self.has_associated_projection(&scheme.ty) || scheme.var_type_bounds.values()
            .flatten().any(|bound| self.has_associated_projection(bound))
        {
            return;
        }
        let same_receiver = self.inherent_methods.read().get(owner)
            .and_then(|methods| methods.get(name))
            .is_some_and(|existing| existing.impl_self_type == scheme.impl_self_type);
        if !same_receiver {
            self.register_inherent_method_guarded(owner.clone(), name.clone(), scheme, true);
        }
    }

    /// Record that the receiver at `span` needed `hops` deref steps.
    ///
    /// Keeps the LARGEST count seen: the same receiver may be typed more
    /// than once (recovery paths re-enter inference), and under-derefing
    /// silently reads the wrapper while over-derefing fails loudly.
    pub(crate) fn record_deref_adjustment(
        &mut self,
        span: verum_ast::span::Span,
        hops: usize,
    ) {
        if hops == 0 {
            return;
        }
        let adjustment = self.deref_adjustments.entry(span).or_default();
        adjustment.hops = adjustment.hops.max(hops);
    }

    /// Take ownership of the deref side-table, leaving an empty one.
    /// Sibling of `take_resolved_call_targets`.
    pub fn take_deref_adjustments(
        &mut self,
    ) -> std::collections::HashMap<verum_ast::span::Span, super::DerefAdjustment> {
        std::mem::take(&mut self.deref_adjustments)
    }

    pub(crate) fn record_resolved_static_call(
        &mut self,
        span: verum_ast::span::Span,
        qualified_name: impl Into<verum_common::Text>,
        scheme: &TypeScheme,
    ) {
        self.resolved_call_targets.insert(
            span,
            verum_ast::expr::ResolvedCallTarget::StaticCall {
                qualified_name: qualified_name.into(),
                source_method: scheme.callable_source.as_ref()
                    .filter(|(_, declaration)| scheme.declared_inherent && declaration.is_method()
                        && !declaration.span.is_empty())
                    .map(|(owner, declaration)| (owner.clone(), declaration.span)),
                type_prefix_receiver: false,
                resolver_pinned: false,
            },
        );
    }

    /// Record that the method-call expression at `span` resolves to
    /// a variant constructor with the given tag and (optionally)
    /// parent-type canonical name.
    pub(crate) fn record_resolved_variant_ctor(
        &mut self,
        span: verum_ast::span::Span,
        tag: u32,
        parent_type_name: Option<verum_common::Text>,
    ) {
        self.resolved_call_targets.insert(
            span,
            verum_ast::expr::ResolvedCallTarget::VariantCtor {
                tag,
                parent_type_name,
            },
        );
    }

    /// Walk `module` mutably and stamp selected method calls and function paths'
    /// `resolved_call_target` from the typechecker's side-table.
    /// Idempotent — running twice produces the same AST.
    ///
    /// Call this AFTER `phase_type_check` but BEFORE the codegen
    /// phase so the codegen's `compile_method_call` fast path sees
    /// the resolutions.
    pub fn commit_resolved_call_targets(&self, module: &mut verum_ast::Module) {
        let table = CommitTables {
            calls: &self.resolved_call_targets,
            derefs: &self.deref_adjustments,
            inferred: Some((&self.type_registry, Some(&self.unifier))),
        };
        commit_resolved_in_items(&mut module.items, &table);
    }

    /// Take ownership of the resolved-call-target side-table,
    /// leaving an empty table behind.  Used by the pipeline to
    /// transfer the table from the dropped typechecker to the
    /// pipeline state, where it can be applied to the AST via
    /// `apply_resolved_call_targets` (the call site has `&mut Module`
    /// access; the typechecker phase has only `&Module`).
    pub fn take_resolved_call_targets(
        &mut self,
    ) -> std::collections::HashMap<
        verum_ast::span::Span,
        verum_ast::expr::ResolvedCallTarget,
    > {
        std::mem::take(&mut self.resolved_call_targets)
    }

    /// Take the mount-binding side-table: bare name -> the qualified key a
    /// `mount` actually resolved to (MOUNT-BINDING-CARRY-1, T0148).
    ///
    /// Sibling of `take_resolved_call_targets` and the same idea one step
    /// coarser: that one stamps a resolution per CALL SITE (method calls,
    /// keyed by span), this one carries a resolution per MOUNTED NAME,
    /// because a mount is file-scoped rather than expression-scoped and
    /// the consumer — `verum_vbc::codegen`'s mount authority — is already
    /// a name map.
    ///
    /// Why it must be carried at all: VBC codegen has no CoreMetadata
    /// handle and the VBC archive holds no re-export table, so its mount
    /// ladder guesses the callee by manipulating the mount PATH. That
    /// cannot reach a name arriving through a re-export, which is why
    /// `mount core.prelude.{sqrt}` bound nothing and 14 of the 20 prelude
    /// math functions ran SQLite's SQL builtins instead.
    pub fn take_resolved_mount_bindings(&mut self) -> Map<Text, Text> {
        std::mem::take(&mut self.resolved_mount_bindings)
    }

    /// Extract the minimal commit state needed to stamp resolved call targets,
    /// deref adjustments, and inferred local facts onto the AST after dropping
    /// the heavy `TypeChecker` (M2C-4 / T5591 — prevents worker magazine page-pinning).
    pub fn take_commit_state(&mut self) -> ResolvedCommitState {
        ResolvedCommitState {
            calls: std::mem::take(&mut self.resolved_call_targets),
            derefs: std::mem::take(&mut self.deref_adjustments),
            type_registry: std::mem::take(&mut self.type_registry),
            unifier: std::mem::replace(&mut self.unifier, Unifier::new()),
        }
    }

    /// True when this checker was forked from a `PreludeSeed` and already
    /// carries the implicit `mount core.prelude.*;` bindings.
    #[inline]
    pub fn prelude_seed_applied(&self) -> bool {
        self.prelude_seed_applied
    }

    /// Attach an immutable `PreludeSeed` so nested `prepare_callable_evidence`
    /// sub-checkers can fork from it without re-elaborating `core.prelude.*`.
    pub fn set_prelude_seed(&mut self, seed: Option<std::sync::Arc<PreludeSeed>>) {
        self.prelude_seed = seed;
    }

    /// Capture an immutable, thread-safe snapshot of a freshly configured
    /// `TypeChecker` that has elaborated `mount core.prelude.*;` under a neutral
    /// non-`core` owner (M2C-4 / T5591). Returns `None` if any diagnostic,
    /// deferred error, or incomplete transaction state is present.
    #[inline(never)]
    pub fn capture_prelude_seed(
        &self,
        frozen_registry: &ModuleRegistry,
        prelude_owners: Set<Text>,
    ) -> Option<std::sync::Arc<PreludeSeed>> {
        if self.core_metadata.is_some() {
            return None;
        }
        self.capture_prelude_state(frozen_registry, prelude_owners)
    }

    fn capture_prelude_state(
        &self,
        registry: &ModuleRegistry,
        prelude_owners: Set<Text>,
    ) -> Option<std::sync::Arc<PreludeSeed>> {
        if !self.diagnostics.is_empty()
            || !self.deferred_soundness_errors.is_empty()
            || !self.deferred_refinement_names.is_empty()
            || !self.diagnostic_sources().is_empty()
        {
            return None;
        }
        // Only the frozen source library can share a single receipt. A live
        // project registry retains each declaration's observed dependencies.
        let frozen_deps = if self.core_metadata.is_none() {
            // Only an unobserved frozen snapshot issues an exact backing
            // receipt. The checker itself may still be observing that backing.
            if !registry.is_frozen() || registry.has_observations() {
                return None;
            }
            let (_, obs) = registry.observe_snapshot();
            let receipt = Shared::new(obs.finish());
            if !receipt.unchanged(&self.module_registry.read()) {
                return None;
            }
            Some((registry, receipt))
        } else {
            None
        };
        let source_type_registration = self.source_type_registration.capture_seed(frozen_deps)?;
        Some(std::sync::Arc::new(PreludeSeed {
            registry_generation: registry.generation(),
            prelude_owners,
            ctx: self.ctx.clone(),
            unifier: self.unifier.clone_seed_state(),
            protocol_checker: self.protocol_checker.read().clone_fresh_identity(),
            kind_inferer: self.kind_inferer.clone(),
            source_type_registration,
            inherent_methods: self.inherent_methods.read().clone(),
            inherent_overloaded_methods: self.inherent_overloaded_methods.clone(),
            protocols_with_known_defaults: self.protocols_with_known_defaults.clone(),
            glob_import_provenance: self.glob_import_provenance.clone(),
            current_cog_name: self.current_cog_name.clone(),
            dependent_enabled: self.dependent_enabled,
            higher_kinded_enabled: self.higher_kinded_enabled,
            universe_poly_enabled: self.universe_poly_enabled,
            coinductive_enabled: self.coinductive_enabled,
            quotient_enabled: self.quotient_enabled,
            instance_search_enabled: self.instance_search_enabled,
            coherence_check_depth: self.coherence_check_depth,
            higher_kinded_protocols_enabled: self.higher_kinded_protocols_enabled,
            generic_associated_types_enabled: self.generic_associated_types_enabled,
            loaded_source_receiver_methods: self.loaded_source_receiver_methods.clone(),
            source_record_field_visibility: self.source_record_field_visibility.clone(),
            inline_modules: self.inline_modules.clone(),
            module_aliases: self.module_aliases.clone(),
            resolved_mount_bindings: self.resolved_mount_bindings.clone(),
            meta_builtin_names: self.meta_builtin_names.clone(),
            registered_protocol_modules: self.registered_protocol_modules.clone(),
            blanket_impls_registered_modules: self.blanket_impls_registered_modules.clone(),
            primitive_impls_registered_modules: self.primitive_impls_registered_modules.clone(),
            context_resolver: self.context_resolver.clone(),
            context_declarations: self.context_declarations.clone(),
            context_method_signatures: self.context_method_signatures.clone(),
            method_capability_mapper: self.method_capability_mapper.clone(),
            variance_checker: self.variance_checker.clone(),
            variant_type_names: self.variant_type_names.clone(),
            variant_collision_log: self.variant_collision_log.clone(),
            variant_record_fields: self.variant_record_fields.clone(),
            variant_constructor_parents: self.variant_constructor_parents.clone(),
            context_checker: self.context_checker.clone(),
            affine_tracker: self.affine_tracker.clone(),
            self_by_value_methods: self.self_by_value_methods.clone(),
            imported_names: self.imported_names.clone(),
            imported_constant_paths: self.imported_constant_paths.clone(),
            function_required_params: self.function_required_params.clone(),
            function_contracts: self.function_contracts.clone(),
            function_param_names: self.function_param_names.clone(),
            function_param_classifications: self.function_param_classifications.clone(),
            type_generics_count: self.type_generics_count.clone(),
            pattern_declarations: self.pattern_declarations.clone(),
            hit_path_constructors: self.hit_path_constructors.clone(),
            meta_param_refinements: self.meta_param_refinements.clone(),
            builtin_ambient_names: self.builtin_ambient_names.clone(),
            declared_meta_macros: self.declared_meta_macros.clone(),
            target_config: self.cfg_evaluator.config().clone(),
        }))
    }

    /// Fork an isolated `TypeChecker` directly from an immutable `PreludeSeed`
    /// with a fresh `ProtocolChecker` cache identity, fresh `Unifier` state, and
    /// rebound projection resolver (M2C-4 / T5591). Heap-allocated (`Box`) so
    /// debug call frames stay tiny on ordinary thread stacks.
    #[inline(never)]
    pub fn fork_from_prelude_seed(seed: &std::sync::Arc<PreludeSeed>) -> Box<Self> {
        let methods = Shared::new(parking_lot::RwLock::new(seed.inherent_methods.clone()));
        let mut checker = Self::fork_seed(seed, methods);
        checker.install_projection_resolver();
        checker
    }

    fn fork_seed(
        seed: &std::sync::Arc<PreludeSeed>,
        inherent_methods: Shared<parking_lot::RwLock<Map<Text, Map<Text, crate::context::TypeScheme>>>>,
    ) -> Box<Self> {
        let mut property_inferrer = crate::computational_properties::PropertyInferrer::new();
        property_inferrer.set_cfg_target(seed.target_config.clone());
        Box::new(Self {
            analysis_control: None,
            evaluated_value_origins: Map::new(),
            payload_loops: List::new(),
            closure_return_scope: Maybe::None,
            place_operands: List::new(),
            ctx: seed.ctx.clone(),
            unifier: seed.unifier.clone_seed_state(),
            refinement: RefinementChecker::new(Default::default()),
            subtyping: Subtyping::new(),
            const_eval: ConstEvaluator::new(),
            protocol_checker: Shared::new(parking_lot::RwLock::new(
                seed.protocol_checker.clone_fresh_identity(),
            )),
            integer_hierarchy: IntegerHierarchy::new(),
            kind_inferer: seed.kind_inferer.clone(),
            metrics: TypeCheckMetrics::new(),
            generator_context: Maybe::None,
            declared_meta_macros: seed.declared_meta_macros.clone(),
            diagnostics: List::new(),
            diagnostic_sources: Default::default(),
            deferred_soundness_errors: Vec::new(),
            metadata_source_owners: Default::default(),
            source_type_registration: super::source_type_registration::SourceTypeRegistration::from_seed(
                &seed.source_type_registration,
            ),
            deferred_refinement_names: Vec::new(),
            in_type_declaration: false,
            pending_ambiguity: Vec::new(),
            protocols_with_known_defaults: seed.protocols_with_known_defaults.clone(),
            pending_protocol_static_calls: Vec::new(),
            pending_method_overloads: Vec::new(),
            inherent_overloaded_methods: seed.inherent_overloaded_methods.clone(),
            glob_import_provenance: seed.glob_import_provenance.clone(),
            current_cog_name: seed.current_cog_name.clone(),
            dependent_enabled: seed.dependent_enabled,
            higher_kinded_enabled: seed.higher_kinded_enabled,
            universe_poly_enabled: seed.universe_poly_enabled,
            universe_parameters: Default::default(),
            coinductive_enabled: seed.coinductive_enabled,
            quotient_enabled: seed.quotient_enabled,
            instance_search_enabled: seed.instance_search_enabled,
            coherence_check_depth: seed.coherence_check_depth,
            higher_kinded_protocols_enabled: seed.higher_kinded_protocols_enabled,
            generic_associated_types_enabled: seed.generic_associated_types_enabled,
            classification_map: std::collections::HashMap::new(),
            module_resolver: NameResolver::new(),
            module_registry: Shared::new(parking_lot::RwLock::new(ModuleRegistry::new())),
            current_module_path: verum_common::Text::from("cog"),
            resolving_source_signature: false,
            loaded_source_receiver_methods: seed.loaded_source_receiver_methods.clone(),
            source_record_field_visibility: seed.source_record_field_visibility.clone(),
            inline_modules: seed.inline_modules.clone(),
            module_aliases: seed.module_aliases.clone(),
            resolved_mount_bindings: seed.resolved_mount_bindings.clone(),
            meta_builtin_names: seed.meta_builtin_names.clone(),
            registered_protocol_modules: seed.registered_protocol_modules.clone(),
            blanket_impls_registered_modules: seed.blanket_impls_registered_modules.clone(),
            primitive_impls_registered_modules: seed.primitive_impls_registered_modules.clone(),
            module_context: Maybe::None,
            current_function_return_type: Maybe::None,
            current_function_name: Maybe::None,
            current_function_return_span: Maybe::None,
            current_function_params: Set::new(),
            type_registry: crate::type_registry::TypeRegistry::new(),
            context_resolver: seed.context_resolver.clone(),
            current_self_type: Maybe::None,
            decl_param_frames: Vec::new(),
            context_declarations: seed.context_declarations.clone(),
            context_method_signatures: seed.context_method_signatures.clone(),
            current_source_contexts: List::new(),
            method_capability_mapper: seed.method_capability_mapper.clone(),
            inherent_methods,
            variance_checker: seed.variance_checker.clone(),
            variant_type_names: seed.variant_type_names.clone(),
            variant_collision_log: seed.variant_collision_log.clone(),
            variant_record_fields: seed.variant_record_fields.clone(),
            variant_constructor_parents: seed.variant_constructor_parents.clone(),
            type_var_bounds: Map::new(),
            hkt_type_var_by_name: Map::new(),
            type_var_type_bounds: Map::new(),
            pending_value_obligations: List::new(),
            value_obligation_scope_depth: 0,
            deferred_constraints: List::new(),
            property_inferrer,
            in_async_context: false,
            try_recover_depth: 0,
            residual_loan_target: None,
            current_function_throws: Maybe::None,
            context_checker: seed.context_checker.clone(),
            stage_checker: StageChecker::with_defaults(),
            current_function_stage: 0,
            current_function_is_transparent: false,
            current_function_contexts: Maybe::None,
            current_function_call_sites: Map::new(),
            current_function_being_checked: Maybe::None,
            init_tracker: crate::context::InitTracker::new(),
            affine_tracker: seed.affine_tracker.clone(),
            borrow_tracker: crate::aliasing::BorrowTracker::new(),
            in_call_arg_context: false,
            self_by_value_methods: seed.self_by_value_methods.clone(),
            in_unsafe_context: false,
            in_impl_block: false,
            in_inherent_impl: false,
            types_being_registered: std::collections::HashSet::new(),
            imports_in_progress: std::collections::HashSet::new(),
            glob_imports_in_progress: std::collections::HashSet::new(),
            glob_imports_stack: Vec::new(),
            metadata_own_surface: std::cell::RefCell::new(None),
            metadata_declaring_modules: std::cell::OnceCell::new(),
            reexport_resolution_in_progress: std::collections::HashSet::new(),
            imported_names: seed.imported_names.clone(),
            constants_being_evaluated: std::collections::HashSet::new(),
            constant_dependencies: Map::new(),
            current_constant_path: Maybe::None,
            imported_constant_paths: seed.imported_constant_paths.clone(),
            termination_checker: crate::termination::TerminationChecker::new(),
            function_required_params: seed.function_required_params.clone(),
            function_contracts: seed.function_contracts.clone(),
            function_param_names: seed.function_param_names.clone(),
            function_param_classifications: seed.function_param_classifications.clone(),
            core_metadata: Maybe::None,
            metadata_names: std::cell::OnceCell::new(),
            metadata_impls_by_owner: Maybe::None,
            metadata_impl_receipts: Map::new(),
            metadata_inherent_receipts: Set::new(),
            metadata_inherent_loading: Set::new(),
            metadata_source_impl_loading: Set::new(),
            stdlib_tail_registered: Set::new(),
            lazy_resolver: None,
            session_registry: None,
            operator_protocols: OperatorProtocols::standard(),
            type_generics_count: seed.type_generics_count.clone(),
            refinement_evidence: crate::refinement_evidence::RefinementEvidence::new(),
            prototype_mode: false,
            implicit_context: crate::implicit::ImplicitContext::new(),
            mutable_bindings: std::collections::HashSet::new(),
            pattern_declarations: seed.pattern_declarations.clone(),
            hit_path_constructors: seed.hit_path_constructors.clone(),
            pending_arity_mismatch: None,
            deferred_verification_goals: List::new(),
            user_code_phase: false,
            explicit_imports: std::collections::HashSet::new(),
            current_module_declared_types: std::collections::HashSet::new(),
            meta_param_refinements: seed.meta_param_refinements.clone(),
            builtin_ambient_names: seed.builtin_ambient_names.clone(),
            alias_scope: None,
            in_explicit_import_registration: false,
            skolem_tracker: crate::existential::SkolemTracker::new(),
            cfg_evaluator: verum_ast::cfg::CfgEvaluator::with_config(seed.target_config.clone()),
            inference_depth: Cell::new(0),
            resolved_call_targets: std::collections::HashMap::new(),
            deref_adjustments: std::collections::HashMap::new(),
            prelude_seed: Some(std::sync::Arc::clone(seed)),
            prelude_seed_applied: true,
            seen_eq_type: Cell::new(false),
        })
    }
}

mod sibling_prelude;
pub use sibling_prelude::SiblingPrelude;

/// Owned commit payload extracted from a `TypeChecker` before dropping it so
/// AST mutations can be committed on the main thread without pinning worker
/// allocator magazines (M2C-4 / T5591).
pub struct ResolvedCommitState {
    calls: std::collections::HashMap<
        verum_ast::span::Span,
        verum_ast::expr::ResolvedCallTarget,
    >,
    derefs: std::collections::HashMap<verum_ast::span::Span, super::DerefAdjustment>,
    type_registry: crate::type_registry::TypeRegistry,
    unifier: Unifier,
}

impl ResolvedCommitState {
    /// Apply the extracted call targets, deref adjustments, and inferred local
    /// facts to `module`. Idempotent.
    pub fn commit(&self, module: &mut verum_ast::Module) {
        let table = CommitTables {
            calls: &self.calls,
            derefs: &self.derefs,
            inferred: Some((&self.type_registry, Some(&self.unifier))),
        };
        commit_resolved_in_items(&mut module.items, &table);
    }
}

/// Immutable, thread-safe snapshot of a freshly configured `TypeChecker` after
/// elaborating `mount core.prelude.*;` under a neutral public-only scope
/// (M2C-4 / T5591).
pub struct PreludeSeed {
    registry_generation: (usize, u64),
    prelude_owners: Set<Text>,
    ctx: TypeContext,
    unifier: Unifier,
    protocol_checker: ProtocolChecker,
    kind_inferer: crate::kind_inference::KindInferer,
    source_type_registration: super::source_type_registration::SourceTypeRegistrationSeed,
    inherent_methods: Map<Text, Map<Text, crate::context::TypeScheme>>,
    inherent_overloaded_methods: Set<(Text, Text)>,
    protocols_with_known_defaults: Map<Text, (Set<Text>, Set<Text>)>,
    glob_import_provenance:
        std::collections::HashMap<verum_common::Text, crate::import_origin::ImportProvenance>,
    current_cog_name: verum_common::Text,
    dependent_enabled: bool,
    higher_kinded_enabled: bool,
    universe_poly_enabled: bool,
    coinductive_enabled: bool,
    quotient_enabled: bool,
    instance_search_enabled: bool,
    coherence_check_depth: u32,
    higher_kinded_protocols_enabled: bool,
    generic_associated_types_enabled: bool,
    loaded_source_receiver_methods: Set<Text>,
    source_record_field_visibility: Map<(Text, Maybe<Text>), super::field_visibility::RecordVisibility>,
    inline_modules: Map<Text, verum_ast::decl::ModuleDecl>,
    module_aliases: Map<Text, Text>,
    resolved_mount_bindings: Map<Text, Text>,
    meta_builtin_names: std::collections::HashSet<Text>,
    registered_protocol_modules: std::collections::HashSet<String>,
    blanket_impls_registered_modules: std::collections::HashSet<String>,
    primitive_impls_registered_modules: std::collections::HashSet<String>,
    context_resolver: crate::context_resolution::ContextResolver,
    context_declarations: Map<Text, verum_ast::decl::ContextDecl>,
    context_method_signatures: Map<Text, super::context_methods::ContextMethodSignatures>,
    method_capability_mapper: crate::capability::MethodCapabilityMapper,
    variance_checker: crate::variance::VarianceChecker,
    variant_type_names: Map<Text, Text>,
    variant_collision_log: List<(Text, Text, Text)>,
    variant_record_fields: Map<Text, indexmap::IndexMap<Text, Type>>,
    variant_constructor_parents: Map<Text, List<Text>>,
    context_checker: ContextChecker,
    affine_tracker: crate::affine::AffineTracker,
    self_by_value_methods: std::collections::HashSet<(Text, Text)>,
    imported_names: Map<Text, List<Text>>,
    imported_constant_paths: Map<Text, Text>,
    function_required_params: Map<Text, usize>,
    function_contracts: Map<Text, FunctionContract>,
    function_param_names: Map<Text, List<Text>>,
    function_param_classifications: Map<Text, List<verum_common::mls::MlsLevel>>,
    type_generics_count: Map<Text, usize>,
    pattern_declarations: Map<Text, (List<Type>, Type)>,
    hit_path_constructors: Map<Text, List<crate::ty::PathConstructor>>,
    meta_param_refinements: std::collections::HashMap<String, Vec<(usize, verum_ast::expr::Expr)>>,
    builtin_ambient_names: std::collections::HashSet<Text>,
    declared_meta_macros: std::collections::HashSet<Text>,
    target_config: verum_ast::cfg::TargetConfig,
}

impl PreludeSeed {
    /// True iff `registry` is the exact immutable snapshot this seed was captured against.
    #[inline]
    pub fn matches_registry(&self, registry: &ModuleRegistry) -> bool {
        registry.generation() == self.registry_generation
    }

    /// True if `owner` is one of the modules read while elaborating `core.prelude.*`
    /// (such modules must run cold to preserve visibility & self-declaration semantics).
    #[inline]
    pub fn is_prelude_owner(&self, owner: &str) -> bool {
        self.prelude_owners.contains(&Text::from(owner))
    }

    /// Number of modules observed while building this prelude seed.
    #[inline]
    pub fn prelude_owner_count(&self) -> usize {
        self.prelude_owners.len()
    }
}

/// Walk `module` mutably and stamp selected method calls and function paths'
/// `resolved_call_target` from the supplied side-table.  Same shape
/// as `TypeChecker::commit_resolved_call_targets`, exposed as a
/// free function so the pipeline can apply the table without
/// holding a TypeChecker.
///
/// Idempotent — running twice produces the same AST.
/// No-op when `table` is empty.
/// The two side-tables the typechecker hands to the AST-commit walk.
///
/// One walk, two answers.  A second traversal for the second table is
/// how a walker starts disagreeing with its sibling about which nodes
/// exist.
pub struct CommitTables<'a> {
    pub calls: &'a std::collections::HashMap<
        verum_ast::span::Span,
        verum_ast::expr::ResolvedCallTarget,
    >,
    pub derefs: &'a std::collections::HashMap<verum_ast::span::Span, super::DerefAdjustment>,
    inferred: Option<(&'a crate::TypeRegistry, Option<&'a Unifier>)>,
}

pub fn apply_resolved_call_targets(
    module: &mut verum_ast::Module,
    calls: &std::collections::HashMap<
        verum_ast::span::Span,
        verum_ast::expr::ResolvedCallTarget,
    >,
    derefs: &std::collections::HashMap<verum_ast::span::Span, super::DerefAdjustment>,
) {
    if calls.is_empty() && derefs.is_empty() {
        return;
    }
    let table = CommitTables { calls, derefs, inferred: None };
    commit_resolved_in_items(&mut module.items, &table);
}

impl crate::TypeRegistry {
    /// Publish the inferred declarations alongside call selections from this checked module.
    /// The pipeline already applied its final unifier when it took this registry.
    pub fn apply_checked_source_facts(
        &self,
        module: &mut verum_ast::Module,
        calls: &std::collections::HashMap<Span, verum_ast::expr::ResolvedCallTarget>,
        derefs: &std::collections::HashMap<Span, super::DerefAdjustment>,
    ) {
        let table = CommitTables { calls, derefs, inferred: Some((self, None)) };
        commit_resolved_in_items(&mut module.items, &table);
    }
}

#[derive(Clone, Copy)]
enum InferredSite {
    CheckedMap,
    FactoryResult,
    LocalInput,
}

impl Type {
    /// Publish only a closed, checker-selected map application. A missing
    /// type or a partially inferred argument has no representation witness.
    pub fn checked_map_literal_application(&self, span: Span) -> Option<verum_ast::Type> {
        use verum_common::well_known_types::WellKnownType;

        let Type::Named { path, args } = self else { return None };
        let name = crate::ty::nominal_path_name(path)?;
        let (module, leaf) = name.rsplit_once('.')?;
        if args.len() != 2 || WellKnownType::from_declaration(leaf, module) != Some(WellKnownType::Map) {
            return None;
        }
        CommitTables::closed_source_type(self, span, InferredSite::CheckedMap)
    }
}

impl CommitTables<'_> {
    fn stamp_context_provider(&self, site: Span, value: &mut verum_ast::stmt::ProvidedValue) {
        let Some((registry, unifier)) = self.inferred else { return; };
        value.selected = registry.structural_context_provider(site).map(|selection| {
            let receiver = unifier.map(|unifier| unifier.apply(&selection.receiver));
            let receiver = crate::dependent_helpers::convert_internal_to_ast(
                receiver.as_ref().unwrap_or(&selection.receiver),
            );
            verum_common::Heap::new(verum_ast::stmt::ContextProviderSelection {
                context: selection.context.clone(), receiver, methods: selection.methods.clone(),
            })
        });
    }

    /// A generic factory can acquire its type arguments from later uses of a
    /// local. Only carry a closed, source-representable nominal application.
    fn inferred_application(&self, value: &verum_ast::Expr) -> Option<verum_ast::Type> {
        use verum_ast::ExprKind;
        if !matches!(value.kind, ExprKind::Call { .. } | ExprKind::MethodCall { .. }) {
            return None;
        }
        let (registry, unifier) = self.inferred?;
        let initial = registry.lookup_expr(value.span)?;
        let applied = unifier.map(|unifier| unifier.apply(initial));
        let ty = applied.as_ref().unwrap_or(initial);
        let Type::Named { path, args } = ty else { return None; };
        if args.is_empty() || path.segments.len() < 2 { return None; }

        Self::closed_source_type(ty, value.span, InferredSite::FactoryResult)
    }

    fn closed_source_type(ty: &Type, span: Span, site: InferredSite) -> Maybe<verum_ast::Type> {
        // The general AST bridge uses an inferred placeholder for unsupported
        // forms. Do not turn such a placeholder into evidence in another phase.
        let mut pending = vec![(ty, 0)];
        while let Some((part, depth)) = pending.pop() {
            if depth >= 32 { return None; }
            let children = match part {
                // A named input may carry affine fields, linear values or
                // loans. Knowing its name after inference does not prove
                // that its uses were checked under those obligations. Only
                // the already checked factory result can carry that owner.
                // The checker represents a canonical owner as a single dotted
                // identifier. Only the checked map site can authorize that form.
                Type::Named { path, args } if matches!(site, InferredSite::CheckedMap) => {
                    let name = crate::ty::nominal_path_name(path)?;
                    if !(name.contains('.') && name.split('.').all(|part| !part.is_empty()))
                        && !verum_common::well_known_types::type_names::is_primitive_value_type(name.as_ref())
                    {
                        return None;
                    }
                    args
                }
                Type::Named { path, args } if matches!(site, InferredSite::FactoryResult) => {
                    if path.segments.len() < 2
                        && !verum_common::well_known_types::type_names::is_primitive_value_type(path.last_segment_name()) {
                        return None;
                    }
                    args
                }
                Type::Tuple(elements) => elements,
                Type::Bool | Type::Int | Type::Float | Type::Char | Type::Text | Type::Unit => continue,
                _ => return None,
            };
            pending.extend(children.iter().map(|child| (child, depth + 1)));
        }
        let mut declaration = crate::dependent_helpers::convert_internal_to_ast(ty);
        declaration.span = span;
        Some(declaration)
    }

    /// A local initialized by an unannotated closure has no selected callback
    /// signature in VBC. Publish its checked inputs together, preserving the
    /// original body's return type and computational properties.
    fn inferred_local_inputs(&self, mut value: &mut verum_ast::Expr) {
        use verum_ast::ExprKind;
        let Some((registry, unifier)) = self.inferred else { return; };
        let (span, params) = loop {
            match &mut value.kind {
                ExprKind::Paren(inner) => value = inner,
                ExprKind::Closure { params, .. } => break (value.span, params),
                _ => return,
            }
        };
        if span.start >= span.end || params.iter().all(|p| p.ty.is_some()) {
            return;
        }
        let Some(Type::Function { params: inputs, type_params, .. }) = registry.lookup_expr(span)
            else { return; };
        if !type_params.is_empty() || inputs.len() != params.len() {
            return;
        }
        let mut pending = List::new();
        for (param, input) in params.iter_mut().zip(inputs) {
            if param.ty.is_some() {
                continue;
            }
            let resolved = unifier.map(|unifier| unifier.apply(input));
            let Some(ty) = Self::closed_source_type(resolved.as_ref().unwrap_or(input), param.span, InferredSite::LocalInput)
                else { return; };
            pending.push((param, ty));
        }
        for (param, ty) in pending {
            param.ty = Some(ty);
        }
    }
}

fn commit_checked_pure_writes(func: &mut verum_ast::FunctionDecl, table: &CommitTables<'_>) {
    if let Some((registry, _)) = table.inferred && registry.has_checked_pure_writes(func.span) {
        let evidence = verum_ast::source_signature::PureWriteEvidence::supplied(func);
        verum_ast::source_signature::set_pure_write_evidence(func, evidence);
    }
}

fn commit_resolved_in_items(items: &mut [verum_ast::decl::Item], table: &CommitTables<'_>) {
    use verum_ast::decl::{ItemKind, TypeDeclBody};
    use verum_common::{List, Maybe};
    // Each pending reference names a distinct existing item. Namespace depth
    // consumes worklist storage bounded by the admitted AST, not Rust frames.
    let mut pending: List<_> = items.iter_mut().rev().collect();
    while let Some(item) = pending.pop() {
        match &mut item.kind {
            ItemKind::Module(module) => {
                if let Some(items) = &mut module.items {
                    pending.extend(items.iter_mut().rev());
                }
            }
            ItemKind::Function(func) => {
                commit_checked_pure_writes(func, table);
                if let Some((registry,_)) = table.inferred && let Some(contract) = registry.receiver_write_contract(&func.name) {
                    verum_ast::source_signature::set_checked_receiver_writes(func,contract.clone());
                }
                if let Some((registry, _)) = table.inferred
                    && let Some(conditions) = registry.checked_borrowed_callback_results(func.span)
                    && verum_ast::source_signature::can_publish_borrowed_callback_results(func, conditions)
                {
                    verum_ast::source_signature::set_checked_borrowed_callback_results(func, conditions);
                    verum_ast::source_signature::set_checked_captured_callback_results(func, registry.captured_callback_results(func.span));
                }
                if let Some((registry, _)) = table.inferred
                    && let Some(conditions) = registry.checked_consumed_applications(func.span)
                {
                    verum_ast::source_signature::set_checked_consumed_applications(func, conditions);
                    if registry.consumed_result_conditions(func.span).is_some() {
                        verum_ast::source_signature::set_checked_borrowed_parameter_results(
                            func, registry.inferred_borrowed_parameter_results(func.span),
                        );
                    }
                }
                if func.body.is_some() && let Some((registry, _)) = table.inferred
                    && let Some(conditions) = registry.checked_awaited_parameter_results(func.span)
                {
                    verum_ast::source_signature::set_checked_awaited_parameter_results(func, conditions, registry.awaited_applications(func.span));
                }
                if let Some((registry, _)) = table.inferred
                    && let Some(conditions) = registry.consumed_result_conditions(func.span)
                {
                    verum_ast::source_signature::set_checked_consumed_results(func, conditions);
                }
                if let Some((registry, _)) = table.inferred
                    && let Some(conditions) = registry.checked_callable_results(func.span)
                {
                    verum_ast::source_signature::set_checked_callable_results(func, conditions);
                }
                if let Some((registry, _)) = table.inferred
                    && let Some(conditions) = registry.checked_receiver_results(func.span)
                {
                    verum_ast::source_signature::set_checked_receiver_results(func, conditions);
                }
                if let Some((registry, _)) = table.inferred
                    && let Some(inputs) = registry.payload_only_inputs(func.span)
                    && verum_ast::source_signature::can_publish_payload_only_inputs(func)
                {
                    verum_ast::source_signature::set_checked_payload_only_inputs(func, inputs);
                }
                if let Maybe::Some(body) = &mut func.body {
                    commit_resolved_in_function_body(body, table);
                }
            }
            ItemKind::Impl(impl_decl) => {
                if verum_ast::source_signature::needs_checked_delegated_results(impl_decl)
                    && let Some((registry, _)) = table.inferred
                    && let Some(results) = registry.delegated_receiver_results(impl_decl) {
                    verum_ast::source_signature::set_checked_delegated_results(impl_decl, results);
                }
                if let Some((registry, _)) = table.inferred
                    && let Some(conditions) = registry.implementation_applications(impl_decl.span) {
                    verum_ast::source_signature::set_checked_implementation_applications(impl_decl, List::from(conditions));
                }
                for impl_item in impl_decl.items.iter_mut() {
                    if let verum_ast::decl::ImplItemKind::Function(func) = &mut impl_item.kind {
                        commit_checked_pure_writes(func, table);
                        if verum_ast::source_signature::needs_pure_callable_results(func)
                            && let Some((registry, _)) = table.inferred
                            && let Some(conditions) = registry.checked_callable_results(func.span)
                        {
                            verum_ast::source_signature::set_checked_callable_results(func, conditions);
                        }
                        if let Some((registry, _)) = table.inferred
                            && let Some(mappers) = registry.shared_receiver_mappers(func.span)
                            && !impl_decl.is_unsafe
                            && verum_ast::source_signature::can_publish_shared_receiver_mappers(func)
                        {
                            verum_ast::source_signature::set_checked_shared_receiver_mappers(func, mappers);
                        }
                        if matches!(impl_decl.kind, verum_ast::decl::ImplKind::Protocol { .. })
                            && let Some((registry, _)) = table.inferred
                            && let Some(origin) = registry.shared_receiver_origin(func.span)
                        {
                            verum_ast::source_signature::set_checked_shared_receiver_origin(func, origin.clone());
                        }
                        if matches!(impl_decl.kind, verum_ast::decl::ImplKind::Protocol { .. })
                            && let Some((registry, _)) = table.inferred
                            && let Some((forwarder, receiver)) = registry.forwarded_borrowed_call(func.span)
                        {
                            verum_ast::source_signature::set_checked_forwarded_borrowed_call(
                                func,
                                forwarder.clone(),
                                *receiver,
                            );
                        }
                        if matches!(impl_decl.kind, verum_ast::decl::ImplKind::Protocol { .. })
                            && func.params.len() == 1
                            && verum_ast::source_signature::needs_checked_consumed_default(func)
                            && let Some((registry, _)) = table.inferred
                            && registry.consumed_result_conditions(func.span).is_some_and(<[_]>::is_empty)
                            && registry.checked_consumed_applications(func.span).is_some_and(<[_]>::is_empty)
                            && registry.inferred_borrowed_parameter_results(func.span).is_empty()
                        {
                            verum_ast::source_signature::set_checked_consumed_results(func, &[]);
                        }
                        if (verum_ast::source_signature::needs_checked_consumed_results(func)
                            || verum_ast::source_signature::needs_checked_parameter_writes(func))
                            && let Some((registry, _)) = table.inferred
                            && registry.checked_consumed_applications(func.span).is_some()
                        {
                            let conditions = registry.inferred_borrowed_parameter_results(func.span);
                            match &impl_decl.kind {
                                verum_ast::decl::ImplKind::Inherent(_) if !func.is_method() =>
                                    verum_ast::source_signature::set_checked_static_borrowed_parameter_results(func, conditions),
                                _ =>
                                    verum_ast::source_signature::set_checked_implementation_parameter_results(func, conditions),
                            }
                        }
                        if let Some((registry,_)) = table.inferred && let Some(contract) = registry.receiver_write_contract(&func.name) {
                            verum_ast::source_signature::set_checked_receiver_writes(func,contract.clone());
                        }
                        if matches!(impl_decl.kind, verum_ast::decl::ImplKind::Inherent(_)) && func.is_method() && func.body.is_some()
                            && let Some((registry, _)) = table.inferred
                            && let Some(conditions) = registry.checked_awaited_parameter_results(func.span)
                        {
                            verum_ast::source_signature::set_checked_awaited_parameter_results(func, conditions, registry.awaited_applications(func.span));
                        }
                        if let Some((registry, _)) = table.inferred
                            && let Some(conditions) = registry.checked_borrowed_callback_results(func.span)
                            && verum_ast::source_signature::can_publish_borrowed_callback_results(func, conditions)
                        {
                            verum_ast::source_signature::set_checked_borrowed_callback_results(func, conditions);
                        }
                        if let Some(body) = &mut func.body {
                            commit_resolved_in_function_body(body, table);
                        }
                    }
                }
            }
            ItemKind::Type(decl) => {
                if let TypeDeclBody::Protocol(body) = &mut decl.body {
                    commit_resolved_in_protocol_items(&mut body.items, table);
                }
            }
            ItemKind::Protocol(decl) => {
                commit_resolved_in_protocol_items(&mut decl.items, table);
            }
            ItemKind::Const(decl) => commit_resolved_in_expr(&mut decl.value, table, false),
            ItemKind::Static(decl) => commit_resolved_in_expr(&mut decl.value, table, false),
            _ => {}
        }
    }
}

fn commit_resolved_in_protocol_items(
    items: &mut [verum_ast::decl::ProtocolItem],
    table: &CommitTables<'_>,
) {
    for item in items {
        if let verum_ast::decl::ProtocolItemKind::Function { decl, default_impl } = &mut item.kind {
            if table.inferred.is_some() {
                if decl.body.is_none() && default_impl.is_none() {
                    if verum_ast::source_signature::needs_pure_write_evidence(decl) {
                        verum_ast::source_signature::set_pure_write_evidence(decl, verum_ast::source_signature::PureWriteEvidence::Protocol);
                    }
                } else {
                    commit_checked_pure_writes(decl, table);
                }
                verum_ast::source_signature::mark_protocol_pure_callable_results(decl);
            }
            if let Some((registry,_)) = table.inferred && let Some(contract) = registry.receiver_write_contract(&decl.name) {
                verum_ast::source_signature::set_checked_receiver_writes(decl,contract.clone());
            }
            if let Some((registry, _)) = table.inferred
                && let Some(fact) = registry.result_factory(decl.span)
            {
                verum_ast::source_signature::set_checked_result_factory(decl, fact.clone());
            }
            if let Some((registry, _)) = table.inferred
                && let Some(conditions) = registry.checked_borrowed_callback_results(decl.span)
                && verum_ast::source_signature::can_publish_borrowed_callback_results(decl, conditions)
            {
                verum_ast::source_signature::set_checked_borrowed_callback_results(decl, conditions);
            }
            if let Some((registry, _)) = table.inferred
                && let Some(conditions) = registry.consumed_result_conditions(decl.span)
            {
                verum_ast::source_signature::set_checked_consumed_results(decl, conditions);
                if verum_ast::source_signature::needs_checked_consumed_default(decl) {
                    verum_ast::source_signature::set_checked_consumed_applications(decl, &[]);
                }
            }
            for body in decl.body.iter_mut().chain(default_impl.iter_mut()) {
                commit_resolved_in_function_body(body, table);
            }
        }
    }
}

fn commit_resolved_in_function_body(
    body: &mut verum_ast::decl::FunctionBody,
    table: &CommitTables<'_>,
) {
    use verum_ast::decl::FunctionBody;
    match body {
        FunctionBody::Block(block) => commit_resolved_in_block(block, table),
        FunctionBody::Expr(expr) => commit_resolved_in_expr(expr, table, false),
    }
}

fn commit_resolved_in_block(
    block: &mut verum_ast::expr::Block,
    table: &CommitTables<'_>,
) {
    use verum_common::Maybe;
    for stmt in block.stmts.iter_mut() {
        commit_resolved_in_stmt(stmt, table);
    }
    if let Maybe::Some(tail) = &mut block.expr {
        commit_resolved_in_expr(tail, table, false);
    }
}

fn commit_resolved_in_stmt(
    stmt: &mut verum_ast::Stmt,
    table: &CommitTables<'_>,
) {
    use verum_ast::stmt::StmtKind;
    use verum_common::Maybe;
    match &mut stmt.kind {
        StmtKind::Let { pattern, ty, value } => {
            if let Maybe::Some(v) = value {
                if ty.is_none() && matches!(pattern.kind,
                    verum_ast::PatternKind::Ident { by_ref: false, subpattern: None, .. })
                {
                    *ty = table.inferred_application(v);
                    table.inferred_local_inputs(v);
                } else if let Some(annotation) = ty.as_ref()
                    && let Some((registry, _)) = table.inferred
                {
                    // Reduction checks the body, but the closure exposes the
                    // original dependent result at its caller's ABI. Publishing
                    // only the reduced concrete result would change its type on
                    // the first copy. Never infer this from an unchecked let.
                    use verum_ast::{ExprKind, TypeKind};
                    let signature = match &annotation.kind {
                        TypeKind::PureCallable(inner) => inner.as_ref(),
                        _ => annotation,
                    };
                    let mut init = &mut *v;
                    loop {
                        match &mut init.kind {
                            ExprKind::Paren(inner) => init = inner,
                            ExprKind::Closure { return_type, .. } => {
                                if return_type.is_none()
                                    && registry.has_reduced_closure_output(init.span)
                                    && let TypeKind::Function { return_type: output, .. } = &signature.kind
                                {
                                    *return_type = Some((**output).clone());
                                }
                                break;
                            }
                            _ => break,
                        }
                    }
                }
                commit_resolved_in_expr(v, table, false);
            }
        }
        StmtKind::LetElse {
            value, else_block, ..
        } => {
            commit_resolved_in_expr(value, table, false);
            commit_resolved_in_block(else_block, table);
        }
        StmtKind::Expr { expr, .. } => commit_resolved_in_expr(expr, table, false),
        StmtKind::Item(item) => commit_resolved_in_items(std::slice::from_mut(item), table),
        StmtKind::Defer(e) | StmtKind::Errdefer(e) => commit_resolved_in_expr(e, table, false),
        StmtKind::Provide { value, .. } => {
            commit_resolved_in_expr(value, table, false);
            table.stamp_context_provider(stmt.span, value);
        }
        StmtKind::ProvideScope { value, block, .. } => {
            commit_resolved_in_expr(value, table, false);
            table.stamp_context_provider(stmt.span, value);
            commit_resolved_in_expr(block, table, false);
        }
        _ => {}
    }
}

fn commit_resolved_in_expr(
    expr: &mut verum_ast::Expr,
    table: &CommitTables<'_>,
    // True while walking the LEFT side of an assignment.  A place
    // expression must not be wrapped: `guard[i] = v` has to write
    // through the guard, and `guard.deref()[i] = v` would write into a
    // temporary and drop the store on the floor.
    place: bool,
) {
    use verum_ast::expr::ExprKind;
    use verum_common::Maybe;
    // Synthetic calls reuse the receiver's span. Their children have already
    // been committed, including any explicit dereferences in the source.
    if matches!(&expr.kind, ExprKind::MethodCall { method, receiver, .. }
        if receiver.span == expr.span && matches!(method.name.as_str(), "deref" | "deref_mut"))
    {
        return;
    }
    // Stamp THIS node first if the table has a resolution for its span.
    if let Some(target) = table.calls.get(&expr.span)
        && match target {
            verum_ast::expr::ResolvedCallTarget::TensorBinary => matches!(
                expr.kind, ExprKind::Binary { op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div, .. }
            ),
            _ => matches!(expr.kind, ExprKind::MethodCall { .. } | ExprKind::Path(_)),
        }
    {
        expr.resolved_call_target = Some(target.clone());
    }
    // Then recurse into children so nested calls and function paths are stamped.
    commit_children(expr, table, place);

    // Finally, materialise any deref the typechecker needed to accept
    // this receiver.  Children are already done, so the freshly built
    // wrapper is never revisited; the "already a deref call" guard keeps
    // a second `apply` idempotent.
    if place {
        return;
    }
    let Some(adjustment) = table.derefs.get(&expr.span) else { return };
    let method = if adjustment.mutable { "deref_mut" } else { "deref" };
    let span = expr.span;
    for _ in 0..adjustment.hops {
        let inner = expr.clone();
        *expr = verum_ast::Expr::new(
            ExprKind::MethodCall {
                receiver: verum_common::Heap::new(inner),
                method: verum_ast::ty::Ident::new(method, span),
                type_args: Default::default(),
                args: Default::default(),
            },
            span,
        );
    }
}

fn commit_children(
    expr: &mut verum_ast::Expr,
    table: &CommitTables<'_>,
    place: bool,
) {
    use verum_ast::expr::ExprKind;
    use verum_common::Maybe;
    match &mut expr.kind {
        ExprKind::MethodCall {
            receiver, args, ..
        } => {
            commit_resolved_in_expr(receiver, table, false);
            for a in args.iter_mut() {
                commit_resolved_in_expr(a, table, false);
            }
        }
        ExprKind::Call { func, args, .. } => {
            commit_resolved_in_expr(func, table, false);
            for a in args.iter_mut() {
                commit_resolved_in_expr(a, table, false);
            }
        }
        ExprKind::Binary { left, op, right } => {
            commit_resolved_in_expr(left, table, op.is_assignment());
            commit_resolved_in_expr(right, table, false);
        }
        ExprKind::Unary { expr, .. } => commit_resolved_in_expr(expr, table, false),
        ExprKind::Field { expr, .. }
        | ExprKind::OptionalChain { expr, .. }
        | ExprKind::TupleIndex { expr, .. } => {
            // The receiver chain of a place expression is itself a place.
            commit_resolved_in_expr(expr, table, place)
        }
        ExprKind::Index { expr, index } => {
            commit_resolved_in_expr(expr, table, place);
            commit_resolved_in_expr(index, table, false);
        }
        ExprKind::Pipeline { left, right }
        | ExprKind::NullCoalesce { left, right } => {
            commit_resolved_in_expr(left, table, false);
            commit_resolved_in_expr(right, table, false);
        }
        // An `f"…{expr}…"` interpolation is ordinary expression territory,
        // and this walk never entered it — so neither the deref
        // coercions (T0770) nor the resolved-call stamps reached inside a
        // format string.  Measured: `print(b[1])` yields 20 while
        // `print(f"{b[1]}")` indexed the WRAPPER and panicked, for the
        // same `b`.
        ExprKind::InterpolatedString { exprs, .. } => {
            for e in exprs.iter_mut() {
                commit_resolved_in_expr(e, table, false);
            }
        }
        ExprKind::Cast { expr, .. } => commit_resolved_in_expr(expr, table, false),
        ExprKind::Try(e) | ExprKind::TryBlock(e) => commit_resolved_in_expr(e, table, false),
        ExprKind::Block(block) => commit_resolved_in_block(block, table),
        ExprKind::If {
            then_branch,
            else_branch,
            condition,
            ..
        } => {
            // IfCondition is a SmallVec<ConditionKind> where each
            // ConditionKind is either a bare Expr or a let-binding
            // (`let pattern = value`). Recurse into each contained
            // expression so nested method calls inside `if let`
            // chains and bool conditions get stamped too.
            for ck in condition.conditions.iter_mut() {
                match ck {
                    verum_ast::expr::ConditionKind::Expr(e) => {
                        commit_resolved_in_expr(e, table, false)
                    }
                    verum_ast::expr::ConditionKind::Let { value, .. } => {
                        commit_resolved_in_expr(value, table, false)
                    }
                }
            }
            commit_resolved_in_block(then_branch, table);
            if let Maybe::Some(eb) = else_branch {
                commit_resolved_in_expr(eb, table, false);
            }
        }
        ExprKind::Match { expr, arms } => {
            commit_resolved_in_expr(expr, table, false);
            for arm in arms.iter_mut() {
                if let Maybe::Some(g) = &mut arm.guard {
                    commit_resolved_in_expr(g, table, false);
                }
                commit_resolved_in_expr(&mut arm.body, table, false);
            }
        }
        ExprKind::Loop { body, .. } => commit_resolved_in_block(body, table),
        ExprKind::While { condition, body, .. } => {
            commit_resolved_in_expr(condition, table, false);
            commit_resolved_in_block(body, table);
        }
        ExprKind::For { iter, body, .. } => {
            commit_resolved_in_expr(iter, table, false);
            commit_resolved_in_block(body, table);
        }
        ExprKind::Closure { body, .. } => commit_resolved_in_expr(body, table, false),
        ExprKind::Return(e) => {
            if let Maybe::Some(e) = e {
                commit_resolved_in_expr(e, table, false);
            }
        }
        ExprKind::Async(block) => commit_resolved_in_block(block, table),
        ExprKind::Await(inner) => commit_resolved_in_expr(inner, table, false),
        ExprKind::Paren(inner) => commit_resolved_in_expr(inner, table, false),
        ExprKind::Throw(error) => commit_resolved_in_expr(error, table, false),
        ExprKind::Range { start, end, .. } => {
            if let Maybe::Some(s) = start {
                commit_resolved_in_expr(s, table, false);
            }
            if let Maybe::Some(e) = end {
                commit_resolved_in_expr(e, table, false);
            }
        }
        // ---------------------------------------------------------------
        // Everything below used to fall into a `_ => {}`, and that
        // catch-all is why 32 of the 60 sub-expression-bearing nodes were
        // never walked: a side-table committed here simply did not reach
        // them.  Measured on `Record` — `Holder { got: b[1] }` indexed the
        // WRAPPER while the same `b[1]` on its own line was correct.
        //
        // The catch-all is deliberately gone.  A new `ExprKind` variant
        // now fails to compile until someone decides what this walk owes
        // it, which is the only mechanism that keeps coverage from
        // drifting again.
        // ---------------------------------------------------------------
        ExprKind::Record { fields, base, .. } => {
            for f in fields.iter_mut() {
                if let Maybe::Some(v) = &mut f.value {
                    commit_resolved_in_expr(v, table, false);
                }
            }
            if let Maybe::Some(b) = base {
                commit_resolved_in_expr(b, table, false);
            }
        }
        ExprKind::MapLiteral { entries } => {
            for (k, v) in entries.iter_mut() {
                commit_resolved_in_expr(k, table, false);
                commit_resolved_in_expr(v, table, false);
            }
        }
        ExprKind::SetLiteral { elements } => {
            for e in elements.iter_mut() {
                commit_resolved_in_expr(e, table, false);
            }
        }
        ExprKind::NamedArg { value, .. } => commit_resolved_in_expr(value, table, false),
        ExprKind::Yield(e)
        | ExprKind::Typeof(e)
        | ExprKind::Lift { expr: e }
        | ExprKind::StageEscape { expr: e, .. }
        | ExprKind::Spawn { expr: e, .. }
        | ExprKind::Attenuate { context: e, .. }
        | ExprKind::Is { expr: e, .. }
        | ExprKind::DestructuringAssign { value: e, .. } => {
            commit_resolved_in_expr(e, table, false)
        }
        ExprKind::Unsafe(block) | ExprKind::Meta(block) => {
            commit_resolved_in_block(block, table)
        }
        ExprKind::Break { value, .. } => {
            if let Maybe::Some(v) = value {
                commit_resolved_in_expr(v, table, false);
            }
        }
        ExprKind::Continue { .. } => {}
        ExprKind::MetaFunction { args, .. } => {
            for a in args.iter_mut() {
                commit_resolved_in_expr(a, table, false);
            }
        }
        ExprKind::TensorLiteral { data, .. } => commit_resolved_in_expr(data, table, false),
        ExprKind::UseContext { handler, body, .. } => {
            commit_resolved_in_expr(handler, table, false);
            commit_resolved_in_expr(body, table, false);
        }
        ExprKind::Forall { bindings, body } | ExprKind::Exists { bindings, body } => {
            for b in bindings.iter_mut() {
                if let Maybe::Some(d) = &mut b.domain {
                    commit_resolved_in_expr(d, table, false);
                }
                if let Maybe::Some(g) = &mut b.guard {
                    commit_resolved_in_expr(g, table, false);
                }
            }
            commit_resolved_in_expr(body, table, false);
        }
        ExprKind::Comprehension { expr, clauses }
        | ExprKind::SetComprehension { expr, clauses }
        | ExprKind::StreamComprehension { expr, clauses }
        | ExprKind::GeneratorComprehension { expr, clauses } => {
            commit_resolved_in_expr(expr, table, false);
            commit_in_comprehension_clauses(clauses, table);
        }
        ExprKind::MapComprehension {
            key_expr,
            value_expr,
            clauses,
        } => {
            commit_resolved_in_expr(key_expr, table, false);
            commit_resolved_in_expr(value_expr, table, false);
            commit_in_comprehension_clauses(clauses, table);
        }
        ExprKind::ForAwait {
            async_iterable,
            body,
            invariants,
            decreases,
            ..
        } => {
            commit_resolved_in_expr(async_iterable, table, false);
            commit_resolved_in_block(body, table);
            for e in invariants.iter_mut().chain(decreases.iter_mut()) {
                commit_resolved_in_expr(e, table, false);
            }
        }
        ExprKind::TryFinally {
            try_block,
            finally_block,
        } => {
            commit_resolved_in_expr(try_block, table, false);
            commit_resolved_in_expr(finally_block, table, false);
        }
        ExprKind::TryRecover { try_block, recover } => {
            commit_resolved_in_expr(try_block, table, false);
            commit_in_recover_body(recover, table);
        }
        ExprKind::TryRecoverFinally {
            try_block,
            recover,
            finally_block,
        } => {
            commit_resolved_in_expr(try_block, table, false);
            commit_in_recover_body(recover, table);
            commit_resolved_in_expr(finally_block, table, false);
        }
        ExprKind::Nursery {
            body,
            on_cancel,
            recover,
            ..
        } => {
            commit_resolved_in_block(body, table);
            if let Maybe::Some(b) = on_cancel {
                commit_resolved_in_block(b, table);
            }
            if let Maybe::Some(r) = recover {
                commit_in_recover_body(r, table);
            }
        }
        // A calculation chain carries proof steps rather than ordinary
        // expressions; it has its own walk in the verification phase and
        // no side-table of this walk's applies to it.  Stated as an arm
        // rather than left to a catch-all so the decision is visible.
        ExprKind::CalcBlock(_) => {}
        // Leaves: literals, paths, `self`, and friends carry no
        // sub-expression.  Listed explicitly for the same reason.
        ExprKind::Tuple(elements) => {
            for e in elements.iter_mut() {
                commit_resolved_in_expr(e, table, false);
            }
        }
        ExprKind::Array(array) => match array {
            verum_ast::expr::ArrayExpr::List(elements) => {
                for e in elements.iter_mut() {
                    commit_resolved_in_expr(e, table, false);
                }
            }
            verum_ast::expr::ArrayExpr::Repeat { value, count } => {
                commit_resolved_in_expr(value, table, false);
                commit_resolved_in_expr(count, table, false);
            }
        },
        ExprKind::StreamLiteral(stream) => match &mut stream.kind {
            verum_ast::expr::StreamLiteralKind::Elements { elements, .. } => {
                for e in elements.iter_mut() {
                    commit_resolved_in_expr(e, table, false);
                }
            }
            verum_ast::expr::StreamLiteralKind::Range { start, end, .. } => {
                commit_resolved_in_expr(start, table, false);
                if let Maybe::Some(e) = end {
                    commit_resolved_in_expr(e, table, false);
                }
            }
        },
        ExprKind::Select { arms, .. } => {
            for arm in arms.iter_mut() {
                if let Maybe::Some(f) = &mut arm.future {
                    commit_resolved_in_expr(f, table, false);
                }
                if let Maybe::Some(g) = &mut arm.guard {
                    commit_resolved_in_expr(g, table, false);
                }
                commit_resolved_in_expr(&mut arm.body, table, false);
            }
        }
        // `@inject(Type)` names a type to resolve from the context, and
        // carries no expression of its own.
        ExprKind::Inject { .. } => {}
        // Carry TOKENS or TYPES rather than typed expressions, so this
        // walk owes them nothing.  `MacroCall` is expanded in phase 3,
        // long before any side-table exists.  Each is an arm rather than
        // a silent default so the judgement is on the record.
        ExprKind::Quote { .. }
        | ExprKind::MacroCall { .. }
        | ExprKind::TypeBound { .. }
        | ExprKind::TypeProperty { .. }
        | ExprKind::TypeExpr(_) => {}
        ExprKind::InlineAsm { operands, .. } => {
            use verum_ast::expr::AsmOperandKind;
            for op in operands.iter_mut() {
                match &mut op.kind {
                    // An `out`/`inout` operand is a PLACE, so it takes the
                    // same treatment as an assignment target: no coercion
                    // is materialised into it.
                    AsmOperandKind::In { expr, .. } => {
                        commit_resolved_in_expr(expr, table, false)
                    }
                    AsmOperandKind::Out { place, .. }
                    | AsmOperandKind::InOut { place, .. } => {
                        commit_resolved_in_expr(place, table, true)
                    }
                    AsmOperandKind::InLateOut {
                        in_expr, out_place, ..
                    } => {
                        commit_resolved_in_expr(in_expr, table, false);
                        commit_resolved_in_expr(out_place, table, true);
                    }
                    AsmOperandKind::Const { expr } => {
                        commit_resolved_in_expr(expr, table, false)
                    }
                    // A symbol operand names a path and a clobber names a
                    // register; neither carries an expression.
                    AsmOperandKind::Sym { .. } | AsmOperandKind::Clobber { .. } => {}
                }
            }
        }
        ExprKind::CopatternBody { arms, .. } => {
            for arm in arms.iter_mut() {
                commit_resolved_in_expr(&mut arm.body, table, false);
            }
        }
        ExprKind::Literal(_) | ExprKind::Path(_) => {}
    }
}

fn commit_in_comprehension_clauses(
    clauses: &mut verum_common::List<verum_ast::expr::ComprehensionClause>,
    table: &CommitTables<'_>,
) {
    use verum_ast::expr::ComprehensionClauseKind;
    for clause in clauses.iter_mut() {
        match &mut clause.kind {
            ComprehensionClauseKind::For { iter, .. } => {
                commit_resolved_in_expr(iter, table, false)
            }
            ComprehensionClauseKind::If(cond) => commit_resolved_in_expr(cond, table, false),
            ComprehensionClauseKind::Let { value, .. } => {
                commit_resolved_in_expr(value, table, false)
            }
        }
    }
}

fn commit_in_recover_body(
    recover: &mut verum_ast::expr::RecoverBody,
    table: &CommitTables<'_>,
) {
    use verum_ast::expr::RecoverBody;
    use verum_common::Maybe;
    match recover {
        RecoverBody::MatchArms { arms, .. } => {
            for arm in arms.iter_mut() {
                if let Maybe::Some(g) = &mut arm.guard {
                    commit_resolved_in_expr(g, table, false);
                }
                commit_resolved_in_expr(&mut arm.body, table, false);
            }
        }
        RecoverBody::Closure { body, .. } => commit_resolved_in_expr(body, table, false),
    }
}

impl TypeChecker {
    /// QTT validation: walk a function body and confirm every
    /// declared binding's runtime usage matches its declared
    /// quantity. Returns `Ok(usage_map)` on success or the first
    /// `QttViolation` encountered (alphabetically first, for
    /// deterministic diagnostics).
    ///
    /// This is the integration entry point: callers (codegen,
    /// LSP, `@verify(formal)` boundary) supply the per-binding
    /// declared quantities (most often derived from explicit
    /// `meta` / `&checked` annotations or function-signature
    /// `Quantity` fields) plus the body, and the checker validates
    /// them against the QTT calculus.
    pub fn check_function_qtt(
        &self,
        declarations: &std::collections::HashMap<Text, crate::ty::Quantity>,
        body: &verum_ast::expr::Expr,
    ) -> std::result::Result<crate::qtt_usage::UsageMap, crate::qtt_usage::QttViolation> {
        let tracked: std::collections::HashSet<Text> = declarations.keys().cloned().collect();
        let usage = crate::qtt_walker::walk_expr(&tracked, body);
        crate::qtt_usage::check_usage(declarations, &usage)?;
        Ok(usage)
    }

    /// Increment the unified inference depth counter and return an RAII guard.
    /// The guard decrements the counter on drop, preventing stuck counters
    /// after panics or early returns.
    #[inline]
    pub(super) fn inc_inference_depth(&self, context: &str) -> Result<InferenceDepthGuard> {
        self.check_analysis_control()?;
        let depth = self.inference_depth.get() + 1;
        self.inference_depth.set(depth);
        if depth > MAX_INFERENCE_DEPTH {
            self.inference_depth.set(depth - 1);
            return Err(TypeError::Other(Text::from(format!(
                "type inference recursion limit exceeded in {} (depth {})",
                context, depth
            ))));
        }
        Ok(InferenceDepthGuard {
            depth_cell: &self.inference_depth as *const Cell<u32>,
        })
    }

    /// Decrement the unified inference depth counter.
    /// Kept for any remaining manual usage, but prefer the RAII guard from inc_inference_depth.
    #[inline]
    pub(super) fn dec_inference_depth(&self) {
        let d = self.inference_depth.get();
        if d > 0 {
            self.inference_depth.set(d - 1);
        }
    }

    /// Create a TypeChecker with language primitives only.
    ///
    /// STDLIB-AGNOSTIC: This constructor does NOT include hardcoded stdlib types.
    /// Stdlib types (Maybe, Result, List, etc.) are loaded dynamically from:
    /// - core/*.vr source files (via pipeline.load_stdlib_modules())
    /// - Pre-compiled VBC archives (via CoreMetadata)
    ///
    /// Only language primitives (Bool, Unit) and compiler intrinsics are included.
    pub fn new() -> Self {
        let mut checker = Self {
            ctx: TypeContext::new(),
            unifier: Unifier::new(),
            refinement: RefinementChecker::new(Default::default()),
            subtyping: Subtyping::new(),
            const_eval: ConstEvaluator::new(),
            protocol_checker: Shared::new(parking_lot::RwLock::new(ProtocolChecker::new())),
            integer_hierarchy: IntegerHierarchy::new(),
            // STDLIB-AGNOSTIC: Use new_minimal() instead of new() to avoid hardcoded types.
            // Type constructors are registered when stdlib is loaded from source files.
            kind_inferer: crate::kind_inference::KindInferer::new_minimal(),
            metrics: TypeCheckMetrics::new(),
            generator_context: Maybe::None,
            declared_meta_macros: std::collections::HashSet::new(),
            diagnostics: List::new(),
            diagnostic_sources: Default::default(),
            deferred_soundness_errors: Vec::new(),
            metadata_source_owners: Default::default(),
            source_type_registration: Default::default(),
            deferred_refinement_names: Vec::new(),
            in_type_declaration: false,
            pending_ambiguity: Vec::new(),
            protocols_with_known_defaults: Map::new(),
            pending_protocol_static_calls: Vec::new(),
            pending_method_overloads: Vec::new(),
            inherent_overloaded_methods: verum_common::Set::new(),
            glob_import_provenance: std::collections::HashMap::new(),
            current_cog_name: verum_common::Text::from(""),
            dependent_enabled: true,
            higher_kinded_enabled: true,
            universe_poly_enabled: false,
            universe_parameters: Default::default(),
            coinductive_enabled: true,
            quotient_enabled: true,
            instance_search_enabled: true,
            coherence_check_depth: 16,
            higher_kinded_protocols_enabled: false,
            generic_associated_types_enabled: false,
            classification_map: std::collections::HashMap::new(),
            module_resolver: NameResolver::new(),
            module_registry: Shared::new(parking_lot::RwLock::new(ModuleRegistry::new())),
            current_module_path: verum_common::Text::from("cog"),
            resolving_source_signature: false,
            loaded_source_receiver_methods: Set::new(),
            source_record_field_visibility: Map::new(),
            inline_modules: Map::new(),
            module_aliases: Map::new(),
            resolved_mount_bindings: Map::new(),
            meta_builtin_names: std::collections::HashSet::new(),
            registered_protocol_modules: std::collections::HashSet::new(),
            blanket_impls_registered_modules: std::collections::HashSet::new(),
            primitive_impls_registered_modules: std::collections::HashSet::new(),
            module_context: Maybe::None,
            current_function_return_type: Maybe::None,
            current_function_name: Maybe::None,
            current_function_return_span: Maybe::None,
            current_function_params: Set::new(),
            type_registry: crate::type_registry::TypeRegistry::new(),
            context_resolver: crate::context_resolution::ContextResolver::new(),
            current_self_type: Maybe::None,
            decl_param_frames: Vec::new(),
            context_declarations: Map::new(),
            context_method_signatures: Map::new(),
            current_source_contexts: List::new(),
            method_capability_mapper: crate::capability::MethodCapabilityMapper::new(),
            inherent_methods: Shared::new(parking_lot::RwLock::new(Map::new())),
            variance_checker: crate::variance::VarianceChecker::new(),
            variant_type_names: Map::new(),
            variant_collision_log: List::new(),
            variant_record_fields: Map::new(),
            variant_constructor_parents: Map::new(),
            type_var_bounds: Map::new(),
            hkt_type_var_by_name: Map::new(),
            type_var_type_bounds: Map::new(),
            pending_value_obligations: List::new(),
            value_obligation_scope_depth: 0,
            deferred_constraints: List::new(),
            property_inferrer: crate::computational_properties::PropertyInferrer::new(),
            in_async_context: false,
            try_recover_depth: 0,
            residual_loan_target: None,
            current_function_throws: Maybe::None,
            context_checker: ContextChecker::new(),
            stage_checker: StageChecker::with_defaults(),
            current_function_stage: 0,
            current_function_is_transparent: false,
            current_function_contexts: Maybe::None,
            current_function_call_sites: Map::new(),
            current_function_being_checked: Maybe::None,
            init_tracker: crate::context::InitTracker::new(),
            affine_tracker: crate::affine::AffineTracker::with_core(),
            borrow_tracker: crate::aliasing::BorrowTracker::new(),
            in_call_arg_context: false,
            self_by_value_methods: std::collections::HashSet::new(),
            in_unsafe_context: false,
            in_impl_block: false,
            in_inherent_impl: false,
            types_being_registered: std::collections::HashSet::new(),
            imports_in_progress: std::collections::HashSet::new(),
            glob_imports_in_progress: std::collections::HashSet::new(),
            glob_imports_stack: Vec::new(),
            metadata_own_surface: std::cell::RefCell::new(None),
            metadata_declaring_modules: std::cell::OnceCell::new(),
            reexport_resolution_in_progress: std::collections::HashSet::new(),
            imported_names: Map::new(),
            constants_being_evaluated: std::collections::HashSet::new(),
            constant_dependencies: Map::new(),
            current_constant_path: Maybe::None,
            imported_constant_paths: Map::new(),
            termination_checker: crate::termination::TerminationChecker::new(),
            function_required_params: Map::new(),
            function_contracts: Map::new(),
            function_param_names: Map::new(),
            function_param_classifications: Map::new(),
            core_metadata: Maybe::None,
            metadata_names: std::cell::OnceCell::new(),
            metadata_impls_by_owner: Maybe::None,
            metadata_impl_receipts: Map::new(),
            metadata_inherent_receipts: Set::new(),
            metadata_inherent_loading: Set::new(),
            metadata_source_impl_loading: Set::new(),
            analysis_control: None,
            place_operands: List::new(),
            evaluated_value_origins: Map::new(),
            payload_loops: List::new(),
            closure_return_scope: None,
            stdlib_tail_registered: Set::new(),
            lazy_resolver: None,
            session_registry: None,
            operator_protocols: OperatorProtocols::standard(),
            type_generics_count: Map::new(),
            refinement_evidence: crate::refinement_evidence::RefinementEvidence::new(),
            prototype_mode: false,
            implicit_context: crate::implicit::ImplicitContext::new(),
            mutable_bindings: std::collections::HashSet::new(),
            pattern_declarations: Map::new(),
            hit_path_constructors: Map::new(),
            deferred_verification_goals: List::new(),
            pending_arity_mismatch: None,
            user_code_phase: false,
            explicit_imports: std::collections::HashSet::new(),
            current_module_declared_types: std::collections::HashSet::new(),
            meta_param_refinements: std::collections::HashMap::new(),
            builtin_ambient_names: std::collections::HashSet::new(),
            alias_scope: None,
            in_explicit_import_registration: false,
            skolem_tracker: crate::existential::SkolemTracker::new(),
            cfg_evaluator: verum_ast::cfg::CfgEvaluator::new(),
            inference_depth: Cell::new(0),
            resolved_call_targets: std::collections::HashMap::new(),
            deref_adjustments: std::collections::HashMap::new(),
            prelude_seed: None,
            prelude_seed_applied: false,
            seen_eq_type: Cell::new(false),
        };
        checker.install_projection_resolver();
        checker
    }

    /// T0701: give the unifier its associated-type projection resolver
    /// (unify_inner case 3 — projection with a concrete base).  The
    /// closure captures the SHARED protocol checker, so every impl
    /// registered later (source decls, metadata lazy loads) is visible
    /// at resolution time; `try_find_associated_type` carries its own
    /// cycle detection.
    fn install_projection_resolver(&mut self) {
        let checker = self.protocol_checker.clone();
        self.unifier.set_projection_resolver(std::sync::Arc::new(
            move |base: &Type, assoc: &str| {
                let assoc_text: Text = assoc.into();
                let out = checker.read().try_find_associated_type(base, &assoc_text);
                if crate::env_flag_set!("VERUM_TRACE_PROJ") {
                    eprintln!("[proj] {}::{} -> {:?}", base.to_text(), assoc, out.as_ref().map(|t| t.to_text()));
                }
                out
            },
        ));
    }

    /// An interrupted checker cannot be rearmed: its partially populated
    /// inference state must be discarded, never reused as a complete result.
    pub fn set_analysis_control(&mut self, control: crate::AnalysisControl) {
        if self.analysis_control.as_ref().is_none_or(|old| !old.is_cancelled()) {
            self.analysis_control = Some(control);
        }
    }

    pub fn check_analysis_control(&self) -> Result<()> {
        self.analysis_control.as_ref().map_or(Ok(()), |control| control.check())
    }

    /// Create a new type checker with stdlib metadata loaded from stdlib.vbc.
    ///
    /// This is the PREFERRED constructor for compiling user code.
    /// Types and methods are loaded from stdlib.vbca metadata, enabling
    /// type checking of stdlib types without parsing .vr source files.
    pub fn new_with_core(
        metadata: std::sync::Arc<crate::core_metadata::CoreMetadata>,
    ) -> Self {
        // T2-extended-perf: defer eager `load_stdlib_from_metadata`
        // (~3.8s on release cold start, ~5.3s debug).  The
        // pipeline's `phase_type_check` calls
        // `register_stdlib_types_for_module(user_module)` which
        // pre-loads ONLY the stdlib types the user code actually
        // references (~10s of types vs 1000+).  Drops cold-start
        // typecheck from 3.8s → ~50ms for a hello.vr-style script.
        //
        // Production callers MUST drive `register_stdlib_types_for_module`
        // before the main typecheck pass.  Audit/corpus tooling
        // that needs the entire stdlib pre-registered upfront uses
        // [`new_with_core_eager`](Self::new_with_core_eager) instead.
        //
        // Takes `Arc<CoreMetadata>` so production callers (which
        // hold an `Arc` from the pipeline's lazy embedded sidecar)
        // hand off the metadata in O(1) — no 15ms 3MB deep clone.
        let trace = crate::env_flag_set!("VERUM_TRACE_LOADCOST");
        let t = std::time::Instant::now();
        let mut checker = Self::with_minimal_context();
        if trace {
            eprintln!("[loadcost]     nwc_minimal_context     {:>8.1} ms", t.elapsed().as_secs_f64() * 1e3);
        }
        let t = std::time::Instant::now();
        let index = std::sync::Arc::new(crate::core_metadata_index::CoreMetadataIndex::from_metadata(metadata));
        if checker.install_core_metadata_index(index.clone()) {
            checker.register_coercion_markers_from_index(&index);
        }
        if trace {
            eprintln!("[loadcost]     nwc_coercion_markers    {:>8.1} ms", t.elapsed().as_secs_f64() * 1e3);
        }
        // `<Type>.<method>` static fns are resolved LAZILY at their
        // lookup sites via `lookup_static_or_load_from_metadata` —
        // the eager 30k-scheme scan this constructor used to run
        // cost ~150 ms release / ~420 ms debug per cold start.
        checker
    }

    /// Construct a checker backed by a demand-loaded `CoreMetadataIndex` (M4A / T5584).
    /// Zero module AST shards are decoded during construction.
    pub fn new_with_core_index(
        index: std::sync::Arc<crate::core_metadata_index::CoreMetadataIndex>,
    ) -> Self {
        let trace = crate::env_flag_set!("VERUM_TRACE_LOADCOST");
        let t = std::time::Instant::now();
        let mut checker = Self::with_minimal_context();
        if trace {
            eprintln!("[loadcost]     nwc_minimal_context     {:>8.1} ms", t.elapsed().as_secs_f64() * 1e3);
        }
        let t = std::time::Instant::now();
        if checker.install_core_metadata_index(index.clone()) {
            checker.register_coercion_markers_from_index(&index);
        }
        if trace {
            eprintln!(
                "[loadcost]     nwc_coercion_markers    {:>8.1} ms (shards={})",
                t.elapsed().as_secs_f64() * 1e3,
                index.loaded_shard_count()
            );
        }
        checker
    }

    /// Share immutable declarations and lookup indexes. Each checker owns its inference state.
    pub fn new_with_core_snapshot(snapshot: std::sync::Arc<crate::CoreMetadataSnapshot>) -> Self {
        let mut checker = Self::with_minimal_context();
        checker.set_core_snapshot(&snapshot);
        checker
    }

    /// Fresh checkers share validated ownership. Replacements must also agree with
    /// every declaration this checker has already admitted.
    pub fn set_core_snapshot(&mut self, snapshot: &crate::CoreMetadataSnapshot) {
        let index = snapshot.index();
        if self.metadata_source_owners.is_empty() {
            self.metadata_source_owners = snapshot.source_owners.clone();
        } else if !std::sync::Arc::ptr_eq(&self.metadata_source_owners, &snapshot.source_owners)
            && !self.admit_core_index(index)
        {
            return;
        }
        self.attach_core_index(index.clone(), snapshot.identities.clone());
        self.register_coercion_markers_from_index(index);
        self.metadata_impls_by_owner = snapshot.implementations.clone();
        self.metadata_names = std::cell::OnceCell::from(snapshot.names.clone());
    }

    fn register_coercion_markers_from_index(
        &mut self,
        index: &crate::core_metadata_index::CoreMetadataIndex,
    ) {
        if let Some(markers) = index.coercion_markers() {
            use crate::core_metadata_index::CoercionMarkerKind;
            for (kind, target) in markers {
                if target.is_empty() {
                    continue;
                }
                match kind {
                    CoercionMarkerKind::IntCoercible => self.unifier.register_int_coercible_type(target.clone()),
                    CoercionMarkerKind::TensorLike => self.unifier.register_tensor_family_type(target.clone()),
                    CoercionMarkerKind::RangeLike => self.unifier.register_range_like_type(target.clone()),
                    CoercionMarkerKind::BytewiseFfi => self.unifier.register_bytewise_ffi_type(target.clone()),
                    CoercionMarkerKind::SizedNumeric => self.unifier.register_sized_numeric_type(target.clone()),
                    CoercionMarkerKind::ArrayCoercible => {
                        self.unifier.register_array_coercible_type(target.clone());
                        crate::subtype::register_global_array_coercible(target.clone());
                    }
                }
            }
            return;
        }
        if let Some(metadata) = index.as_in_memory() {
            self.register_coercion_markers_from_metadata(metadata);
        }
    }

    /// One-shot scan of `metadata.implementations` that mirrors
    /// `verum_compiler::stdlib_coercion_registry::scan_protocol_implementations`
    /// — but for the USER-SIDE typecheck path that doesn't re-walk
    /// stdlib AST.  Without this, the unifier's coercion-marker
    /// registries (ArrayCoercible / IntCoercible / TensorLike /
    /// RangeLike / BytewiseFfi / SizedNumeric) stay
    /// empty in `verum run` / `verum build`, and every
    /// `let bs: List<Byte> = [1, 2, 3]` style coercion fails with
    /// `expected 'List<Byte>', found '[Byte; 3]'` because
    /// `is_array_coercible("List")` returns false.
    ///
    /// Closes the user-side gap left by the stdlib-bootstrap-only
    /// scan path: the bootstrap populates the unifier built INSIDE
    /// the stdlib precompile process, but `verum run` constructs a
    /// fresh unifier and the registries default to empty.
    ///
    /// Idempotent — every `register_*` is a HashSet insert.
    fn register_coercion_markers_from_metadata(
        &mut self,
        metadata: &crate::core_metadata::CoreMetadata,
    ) {
        for impl_desc in metadata.implementations.iter() {
            let proto = impl_desc
                .protocol
                .as_str()
                .rsplit('.')
                .next()
                .unwrap_or(impl_desc.protocol.as_str());
            let target = impl_desc.target_type.clone();
            if target.as_str().is_empty() {
                continue;
            }
            match proto {
                "IntCoercible" => self.unifier.register_int_coercible_type(target),
                "TensorLike" => self.unifier.register_tensor_family_type(target),
                "RangeLike" => self.unifier.register_range_like_type(target),
                "BytewiseFfi" => self.unifier.register_bytewise_ffi_type(target),
                "SizedNumeric" => self.unifier.register_sized_numeric_type(target),
                "ArrayCoercible" => {
                    self.unifier.register_array_coercible_type(target.clone());
                    crate::subtype::register_global_array_coercible(target);
                }
                _ => {}
            }
        }
    }

    /// Install a metadata snapshot and invalidate derived indexes and load tails.
    /// Registration remains additive: already installed declarations/protocols
    /// are retained, but a new snapshot can contribute impls to completed names.
    fn install_core_metadata(
        &mut self,
        metadata: std::sync::Arc<crate::core_metadata::CoreMetadata>,
    ) -> bool {
        self.install_core_metadata_index(std::sync::Arc::new(
            crate::core_metadata_index::CoreMetadataIndex::from_metadata(metadata),
        ))
    }

    fn install_core_metadata_index(
        &mut self,
        index: std::sync::Arc<crate::core_metadata_index::CoreMetadataIndex>,
    ) -> bool {
        if let Some(in_mem) = index.as_in_memory() {
            if let Err(message) = crate::core_metadata::validate_archive_array_extents(in_mem) {
                self.deferred_soundness_errors.push(TypeError::Other(message));
                return false;
            }
            if !self.admit_core_metadata(in_mem) {
                return false;
            }
            let identities = std::sync::Arc::new(crate::metadata_snapshot::nominal_identities(in_mem));
            self.attach_core_index(index, identities);
            return true;
        }
        if !self.admit_core_index(&index) {
            return false;
        }
        let dir = index.directory().expect("sharded CoreMetadataIndex has directory");
        let mut identities = crate::metadata_snapshot::NominalIdentities::with_capacity(dir.type_directory.len());
        for entry in &dir.type_directory {
            if !entry.is_alias {
                identities.insert(entry.key.clone(), entry.declaring_key.clone());
            }
        }
        self.attach_core_index(index, std::sync::Arc::new(identities));
        true
    }

    fn admit_core_metadata(&mut self, metadata: &crate::core_metadata::CoreMetadata) -> bool {
        if let Err(message) = std::sync::Arc::make_mut(&mut self.metadata_source_owners).admit(metadata) {
            self.deferred_soundness_errors.push(TypeError::UniverseBinding {
                message, span: Span::default(),
            });
            return false;
        }
        true
    }

    fn admit_core_index(&mut self, index: &crate::core_metadata_index::CoreMetadataIndex) -> bool {
        if let Some(in_mem) = index.as_in_memory() {
            return self.admit_core_metadata(in_mem);
        }
        let Some(digests) = index.nominal_source_owner_digests() else {
            return true;
        };
        if let Err(message) = std::sync::Arc::make_mut(&mut self.metadata_source_owners).admit_digests(digests) {
            self.deferred_soundness_errors.push(TypeError::UniverseBinding {
                message, span: Span::default(),
            });
            return false;
        }
        true
    }

    fn attach_core_index(
        &mut self,
        index: std::sync::Arc<crate::core_metadata_index::CoreMetadataIndex>,
        identities: std::sync::Arc<crate::metadata_snapshot::NominalIdentities>,
    ) {
        self.install_metadata_nominal_identity(identities);
        self.core_metadata = Maybe::Some(index);
        self.source_type_registration.slot_exchanges.get_mut().clear();
        self.source_type_registration.record_constructors.clear();
        self.source_type_registration.lending_writes.get_mut().clear();
        self.metadata_names = std::cell::OnceCell::new();
        self.metadata_own_surface = std::cell::RefCell::new(None);
        self.metadata_declaring_modules = std::cell::OnceCell::new();
        self.metadata_impls_by_owner = Maybe::None;
        self.metadata_impl_receipts.clear();
        self.metadata_inherent_receipts.clear();
        self.metadata_inherent_loading.clear();
        self.metadata_source_impl_loading.clear();
        self.stdlib_tail_registered.clear();
    }

    pub(super) fn metadata_name_index(
        &self,
    ) -> Result<std::sync::Arc<crate::metadata_snapshot::MetadataNameIndex>> {
        self.check_analysis_control()?;
        if let Some(index) = self.metadata_names.get() {
            return Ok(index.clone());
        }
        let metadata = self.core_metadata.as_ref()
            .expect("metadata lookup requires an installed snapshot");
        let index = std::sync::Arc::new(crate::metadata_snapshot::MetadataNameIndex::from_index(
            std::sync::Arc::clone(metadata),
            self.analysis_control.as_ref(),
        )?);
        // Cancellation leaves the cell empty. No partial candidate set escapes.
        let _ = self.metadata_names.set(index.clone());
        Ok(index)
    }

    /// Retain exact metadata bindings and their declaration owners. This is a
    /// derived snapshot of descriptor facts, not a suffix or visibility lookup.
    /// Transparent aliases keep their existing argument-substitution authority.
    fn install_metadata_nominal_identity(
        &mut self, identities: std::sync::Arc<crate::metadata_snapshot::NominalIdentities>,
    ) {
        self.unifier.set_nominal_identity_resolver(std::sync::Arc::new(move |left, right| {
            let left_owner = identities.get(&Text::from(left));
            let right_owner = identities.get(&Text::from(right));
            // One descriptor also proves its exact declaring key when that
            // key has no separate entry in older metadata. Two unknown heads
            // supply no such proof, even if their last segments are equal.
            (left_owner.is_some() || right_owner.is_some())
                && left_owner.map_or(left, Text::as_str) == right_owner.map_or(right, Text::as_str)
        }));
    }

    /// Hand stdlib metadata to a TypeChecker constructed via a
    /// non-`new_with_core` path (e.g.
    /// [`with_shared_methods`](Self::with_shared_methods) or
    /// [`with_minimal_context`](Self::with_minimal_context)).
    ///
    /// Required so the receiver-driven lazy stdlib-type loader
    /// (`infer_method_call_inner_impl`'s `ensure_stdlib_type_loaded`
    /// call on the receiver's type-name) actually has a metadata
    /// table to pull from.  Without it, every method call on a
    /// stdlib type that wasn't named explicitly by user code (e.g.
    /// `pool.acquire().await?` returning `AsyncPgPoolGuard`
    /// inferred indirectly through `Result.Ok` arm) fails the
    /// inherent-method bucket lookup and surfaces as
    /// `MethodNotFound` despite the bodies being in the
    /// precompiled archive.
    pub fn set_core_metadata(
        &mut self,
        metadata: std::sync::Arc<crate::core_metadata::CoreMetadata>,
    ) {
        self.set_core_index(std::sync::Arc::new(
            crate::core_metadata_index::CoreMetadataIndex::from_metadata(metadata),
        ));
    }

    pub fn set_core_index(
        &mut self,
        index: std::sync::Arc<crate::core_metadata_index::CoreMetadataIndex>,
    ) {
        if self.install_core_metadata_index(index.clone()) {
            self.register_coercion_markers_from_index(&index);
        }
    }

    /// Eager construction — registers every type/protocol/function
    /// from the supplied metadata upfront.  ~3.8s on release cold
    /// start.  Used by audit / corpus tooling that needs the
    /// entire stdlib pre-registered regardless of what user code
    /// references.  Production `verum run` / `verum build` use the
    /// lazy [`new_with_core`](Self::new_with_core) path instead.
    pub fn new_with_core_eager(
        metadata: std::sync::Arc<crate::core_metadata::CoreMetadata>,
    ) -> Self {
        let mut checker = Self::with_minimal_context();
        checker.load_core_eager(metadata);
        checker
    }

    /// Admit archived declarations under this checker's configured language
    /// features, before any consumer attempts to resolve their members.
    pub fn load_core_eager(&mut self, metadata: std::sync::Arc<crate::core_metadata::CoreMetadata>) {
        // Retained source records must see their language carriers when first
        // elaborated, even if a consumer installs the remaining builtins later.
        self.register_primitives();
        if self.install_core_metadata(metadata.clone()) {
            self.load_stdlib_from_metadata(&metadata);
        }
    }

    /// Pre-scan a user module AST for every named type / protocol /
    /// generic-type-arg, and register each from `core_metadata` if
    /// not yet loaded.  Pairs with [`Self::new_with_core_lazy`] so a
    /// single pre-pass covers the entire typecheck of user code.
    ///
    /// O(names_in_module) — typically tens to low hundreds for a
    /// real script, vs O(stdlib_total) ≈ 1000+ for the eager path.
    pub fn register_stdlib_types_for_module(&mut self, module: &verum_ast::Module) {
        if matches!(self.core_metadata, Maybe::None) {
            return;
        }
        let mut needed = verum_common::Set::new();
        collect_named_types_from_module(module, &mut needed);
        // Drain the set into the registration loop.  Each `ensure`
        // call may register additional dependencies (variant payload
        // types, field types, super-protocols) that were transitively
        // referenced — those are picked up by repeated passes until
        // the set stabilises.
        //
        // SORTED, and this is the whole of T1065's grade A.  `needed` is
        // a `std::collections::HashSet`, whose iteration order is
        // randomised PER PROCESS, so `into_iter()` handed the drain a
        // different starting point on every run — and the order types
        // are registered in decides which method lookups succeed.
        //
        // Measured on `core/net/cidr.vr`, one binary, no rebuild:
        //
        //     14 runs -> EIGHT different first-registered types
        //       Bool.select 4, Maybe.and 2, Ipv4Addr.fmt 2,
        //       Int.fmt_binary 2, Result.and, List.all, IpAddr.fmt,
        //       CidrError.fmt
        //     verdicts: 2 errors or 5, roughly 3:1
        //
        // The registrations themselves were never in doubt: comparing
        // two disagreeing runs gave 5204 lines each, 123 types each,
        // difference of SETS 0, of MULTISETS 0 — and of SEQUENCES 3492.
        // Same work, different order, different answer.
        //
        // Sorting by name is arbitrary but STABLE, which is the whole
        // requirement; nothing here depends on a particular order, only
        // on it being the same one twice.  Same remedy as
        // `ProtocolRegistry::get_implementations`, which sorts its exact
        // matches by declaration index for exactly this reason (T0368).
        let mut to_load: Vec<Text> = needed.into_iter().collect();
        to_load.sort();
        let mut already: std::collections::HashSet<Text> =
            std::collections::HashSet::new();
        while let Some(name) = to_load.pop() {
            if self.check_analysis_control().is_err() {
                return;
            }
            if !already.insert(name.clone()) {
                continue;
            }
            self.ensure_stdlib_type_loaded(&name, &mut to_load);
        }

        // Register inductive constructors for pattern matching.
        // The eager `load_stdlib_from_metadata` calls this at the end
        // of its single-pass walk; the lazy path needs the same hook
        // so `match res { Ok(p) => …, Err(e) => … }` patterns
        // resolve against Result's variant body, and `Ok(x)` /
        // `Err(e)` / `Some(x)` value-position uses bind to the
        // constructor.  Without this, every pattern match on
        // Result/Maybe/IoResult fails `Pattern expects a variant
        // type, but scrutinee has type Result/IoResult`.
        let metadata = match &self.core_metadata {
            Maybe::Some(m) => m.clone(),
            Maybe::None => return,
        };
        self.register_stdlib_constructors_from_index(&metadata);
        // #97 — register stdlib consts (zero-arg fns with is_const=true)
        // as values in the env so user code's bare references
        // (`let s = SSO_CAPACITY;`) resolve via env.lookup.
        self.register_stdlib_consts_from_index(&metadata);

        if let Some(in_mem) = metadata.as_in_memory() {
            for (alias_name, td) in in_mem.types.iter() {
                if td.declared_visibility() != verum_ast::Visibility::Public {
                    continue;
                }
                let bare_shadowed_by_private = alias_name.contains(".")
                    && !td.name.contains(".")
                    && in_mem
                        .types
                        .get(&td.name)
                        .is_none_or(|bare| bare.declared_visibility() != verum_ast::Visibility::Public);
                if td.source_declaration.is_some() {
                    if matches!(td.kind, crate::core_metadata::TypeDescriptorKind::Alias { .. }) {
                        self.register_metadata_source_type(alias_name, td);
                        if bare_shadowed_by_private {
                            self.register_metadata_source_type(&td.name, td);
                        }
                    }
                    continue;
                }
                self.register_metadata_alias(alias_name, td);
                if bare_shadowed_by_private {
                    self.register_metadata_alias(&td.name, td);
                }
            }
        } else if let Some(summaries) = metadata.alias_summaries() {
            // Register ABI-only aliases from the directory in 0 shards.
            // Source-declaration aliases are demand-loaded when referenced by
            // the user module, function return types, or match scrutinees.
            for summary in summaries {
                if !summary.has_source_decl
                    && metadata
                        .type_dir_entry(summary.declaring_key.as_str())
                        .is_none_or(|e| e.is_public)
                {
                    self.register_metadata_alias_summary(summary, &metadata);
                }
            }
        }
    }

    /// Rewrite bare 1-segment nominal heads in metadata alias targets (e.g.
    /// `"Result"` -> `"core.base.result.Result"`, `"IoError"` -> `"core.io.protocols.IoError"`)
    /// so alias expansion and inherent-method lookup land directly on the
    /// canonical declaring key under both in-memory and sharded `VRMETA2\0`
    /// metadata (T5601). Generic alias parameters in `params` are never rewritten.
    fn canonicalize_metadata_alias_target(
        ty: Type,
        params: &List<Text>,
        index: &crate::core_metadata_index::CoreMetadataIndex,
    ) -> Type {
        fn canonical_path_for(
            name: &str,
            span: Span,
            params: &List<Text>,
            index: &crate::core_metadata_index::CoreMetadataIndex,
        ) -> Option<Text> {
            if name.contains('.') || params.iter().any(|p| p.as_str() == name) {
                return None;
            }
            let _ = span;
            let canonical = index.nominal_declaring_key_for(name)?;
            (canonical.as_str() != name && canonical.contains(".")).then_some(canonical)
        }
        fn make_qualified_path(canonical: &str, span: Span) -> verum_ast::ty::Path {
            let segments: List<verum_ast::ty::PathSegment> = canonical
                .split('.')
                .map(|seg| {
                    verum_ast::ty::PathSegment::Name(verum_ast::ty::Ident::new(seg, span))
                })
                .collect();
            verum_ast::ty::Path::new(segments, span)
        }
        match ty {
            Type::Named { path, args } => {
                let args: List<Type> = args
                    .into_iter()
                    .map(|a| Self::canonicalize_metadata_alias_target(a, params, index))
                    .collect();
                let path = if path.segments.len() == 1
                    && let verum_ast::ty::PathSegment::Name(ref ident) = path.segments[0]
                    && let Some(canonical) =
                        canonical_path_for(ident.name.as_str(), ident.span, params, index)
                {
                    make_qualified_path(canonical.as_str(), path.span)
                } else {
                    path
                };
                Type::Named { path, args }
            }
            Type::Generic { name, args } => {
                let args: List<Type> = args
                    .into_iter()
                    .map(|a| Self::canonicalize_metadata_alias_target(a, params, index))
                    .collect();
                let name = canonical_path_for(name.as_str(), Span::dummy(), params, index)
                    .unwrap_or(name);
                Type::Generic { name, args }
            }
            Type::Reference { mutable, inner } => Type::Reference {
                mutable,
                inner: Box::new(Self::canonicalize_metadata_alias_target(
                    *inner, params, index,
                )),
            },
            Type::CheckedReference { mutable, inner } => Type::CheckedReference {
                mutable,
                inner: Box::new(Self::canonicalize_metadata_alias_target(
                    *inner, params, index,
                )),
            },
            Type::UnsafeReference { mutable, inner } => Type::UnsafeReference {
                mutable,
                inner: Box::new(Self::canonicalize_metadata_alias_target(
                    *inner, params, index,
                )),
            },
            Type::Ownership { mutable, inner } => Type::Ownership {
                mutable,
                inner: Box::new(Self::canonicalize_metadata_alias_target(
                    *inner, params, index,
                )),
            },
            Type::Tuple(elems) => Type::Tuple(
                elems
                    .into_iter()
                    .map(|e| Self::canonicalize_metadata_alias_target(e, params, index))
                    .collect(),
            ),
            Type::Array { element, size } => Type::Array {
                element: Box::new(Self::canonicalize_metadata_alias_target(
                    *element, params, index,
                )),
                size,
            },
            Type::Slice { element } => Type::Slice {
                element: Box::new(Self::canonicalize_metadata_alias_target(
                    *element, params, index,
                )),
            },
            other => other,
        }
    }

    /// Register an ABI-only alias directly from a `VRMETA2\0` directory entry
    /// without decoding any module shard.
    fn register_metadata_alias_summary(
        &mut self,
        summary: &crate::core_metadata_index::DirectoryAliasSummary,
        index: &crate::core_metadata_index::CoreMetadataIndex,
    ) {
        let registration_key = if self.ctx.builtin_type_definition(&summary.key).is_some() {
            &summary.declaring_key
        } else {
            &summary.key
        };
        let canonical_key = &summary.declaring_key;
        let parameters = &summary.generic_param_names;
        let target_ty = Self::canonicalize_metadata_alias_target(
            parse_descriptor_type_string(summary.target.as_str()),
            parameters,
            index,
        );
        if self.ctx.type_aliases.get(canonical_key) != Some(&target_ty)
            && (canonical_key.contains(".") || !self.current_module_declared_types.contains(canonical_key.as_str()))
            && let Some((head, arguments)) = self.conversion_nominal_head(&target_ty)
            && index.nominal_generic_arity(head.as_str()) == Some(arguments.len())
            && !target_ty.contains_type(|ty| matches!(ty, Type::Unknown | Type::Var(_) | Type::Placeholder { .. }))
        {
            let slots: List<_> = parameters.iter().map(|_| crate::ty::TypeVar::fresh()).collect();
            let named: indexmap::IndexMap<_, _> = parameters.iter().cloned()
                .zip(slots.iter().copied().map(Type::Var)).collect();
            if named.len() == parameters.len()
                && let Ok(body) = self.substitute_declared_named_slots(&target_ty, &named)
                && let Ok(alias) = crate::protocol::AssociatedTypeAssignment::family(slots, body)
            {
                self.protocol_checker.write().register_type_declaration_kind(
                    canonical_key.clone(), verum_ast::decl::TypeDeclBodyKind::Alias,
                    Some(parameters.len()), Some(alias),
                );
            }
        }
        let mut publish = |alias_key: Text| {
            self.ctx.define_alias(alias_key.clone(), target_ty.clone());
            self.unifier
                .register_type_alias(alias_key.clone(), target_ty.clone());
            if !parameters.is_empty() {
                self.unifier
                    .register_type_alias_params(alias_key.clone(), parameters.clone());
                self.register_metadata_alias_type_params(&alias_key, parameters.as_slice());
            }
        };
        publish(registration_key.clone());
        if canonical_key != registration_key {
            publish(canonical_key.clone());
        }
    }

    /// Demand-load any unloaded stdlib type aliases mentioned inside `ty`
    /// (O(1) directory check per named head; 0 shards decoded for non-aliases).
    pub(super) fn ensure_aliases_in_type_loaded(&mut self, ty: &Type) {
        let Some(index) = self.core_metadata.clone() else {
            return;
        };
        let mut names = Vec::new();
        Self::push_referenced_type_names(ty, &mut names);
        for name in names {
            if !self.ctx.type_aliases.contains_key(&name) && index.is_alias(name.as_str()) {
                self.ensure_stdlib_type_loaded_transitive(&name);
            }
        }
    }

    /// Register a single stdlib type from `core_metadata` if it's
    /// declared there and not yet registered.  Pushes any
    /// transitively-referenced type names into `pending` so the
    /// caller's loop can continue until the closure stabilises.
    /// Idempotent under repeated calls (already-loaded types
    /// short-circuit on `ctx.lookup_type`).
    /// T1074 — turn a metadata protocol descriptor's associated-type
    /// entries into registry `AssociatedType`s, so a BOUND declared in
    /// `core/` (`type Conn: Connection;`) is knowable to a user compile.
    ///
    /// Both `Protocol` constructors below used to drop them — one kept
    /// whatever the registry already held, the other wrote
    /// `Map::new() // Simplified` — because there was nothing to read:
    /// `archive_metadata.rs` writes `associated_types: List::new()` for
    /// every protocol.  `precompile.rs::scan_protocol_associated_type_bounds`
    /// now recovers them from source; this is the consumer.
    ///
    /// Entries whose bound list is empty are skipped rather than
    /// recorded as an unbounded associated type: an unbounded entry and
    /// a not-yet-scanned one would be indistinguishable, and the check
    /// that reads this treats "no bounds" as "nothing to enforce".
    fn assoc_types_from_metadata(
        desc: &crate::core_metadata::ProtocolDescriptor,
    ) -> verum_common::Map<Text, crate::protocol::AssociatedType> {
        let mut out: verum_common::Map<Text, crate::protocol::AssociatedType> =
            verum_common::Map::new();
        if crate::env_flag_set!("VERUM_TRACE_ASSOC_BOUNDS") {
            // Entry line, BEFORE any narrowing: a silent trace inside the
            // loop cannot distinguish "no bounds carried" from "this
            // reader never runs". Five layers of this defect have each
            // looked like the next one's absence.
            eprintln!(
                "[assoc-read] protocol={} assoc_entries={}",
                desc.name,
                desc.associated_types.len()
            );
        }
        for assoc in desc.associated_types.iter() {
            if assoc.bounds.is_empty() {
                continue;
            }
            if crate::env_flag_set!("VERUM_TRACE_ASSOC_BOUNDS") {
                eprintln!(
                    "[assoc-read]   {} : {} bound(s)",
                    assoc.name,
                    assoc.bounds.len()
                );
            }
            let mut bounds: List<crate::protocol::ProtocolBound> = List::new();
            for b in assoc.bounds.iter() {
                bounds.push(crate::protocol::ProtocolBound {
                    associated_types: Default::default(),
                    protocol: Self::text_to_path(b),
                    args: List::new(),
                    // `type Conn: Connection` is a POSITIVE bound; the
                    // negative form (`!Send`) is a different construct
                    // and the scanner does not capture it.
                    is_negative: false,
                });
            }
            out.insert(
                assoc.name.clone(),
                crate::protocol::AssociatedType::simple(assoc.name.clone(), bounds),
            );
        }
        out
    }

    pub(crate) fn metadata_declaring_key(descriptor: &crate::core_metadata::TypeDescriptor) -> Text {
        crate::core_metadata::nominal_declaring_key(descriptor)
    }

    /// Replay a carried declaration through the source checker in its owner's
    /// scope. Rendered runtime fields cannot substitute for this authority.
    pub(super) fn load_metadata_source_type<'a>(
        &mut self,
        source: impl Into<TypeDescriptorRef<'a>>,
    ) -> Result<(Type, Text)> {
        let source = source.into();
        let descriptor = source.descriptor();
        let declaration = descriptor.source_declaration.as_ref().ok_or_else(|| TypeError::UniverseBinding {
            message: "missing metadata source type declaration".into(),
            span: Span::default(),
        })?;
        // Only the context-free source validation belongs to the shard.
        // Ownership, registration and all use-site checks still run below.
        if !source.source_checked_in(self.core_metadata.as_deref()) {
            verum_ast::source_signature::validate_source_type_declaration(declaration)
                .map_err(|message| TypeError::UniverseBinding { message, span: declaration.span })?;
        }
        let key = Self::metadata_declaring_key(descriptor);
        let (owner, name) = key.rsplit_once('.').ok_or_else(|| TypeError::UniverseBinding {
            message: "metadata source type declaration requires its declaring module".into(),
            span: declaration.span,
        })?;
        if name != declaration.name.name.as_str() {
            return Err(TypeError::UniverseBinding {
                message: "metadata source type declaration does not match its descriptor".into(),
                span: declaration.span,
            });
        }
        self.load_source_type_declaration_with_parameter_key(declaration, &owner.into(), declaration.span)
    }

    /// Incidental archive lookup keys cannot replace language declarations.
    /// The descriptor still loads under its exact owner. An explicit mount
    /// publishes its selected spelling separately via bind_source_type_import.
    fn metadata_registration_key(
        &self, name: &Text, descriptor: &crate::core_metadata::TypeDescriptor,
    ) -> Option<Text> {
        self.ctx.builtin_type_definition(name)
            .map(|_| Self::metadata_declaring_key(descriptor))
    }

    pub(super) fn register_metadata_source_type<'a>(
        &mut self,
        name: &Text,
        source: impl Into<TypeDescriptorRef<'a>>,
    ) -> Option<(Type, Text)> {
        let source = source.into();
        let descriptor = source.descriptor();
        let declaring_key = self.metadata_registration_key(name, descriptor);
        let name = declaring_key.as_ref().unwrap_or(name);
        match self.load_metadata_source_type(source) {
            Ok((ty, key)) => {
                if !self.current_module_declared_types.contains(name.as_str()) {
                    self.bind_source_type_import(
                        descriptor.source_declaration.as_ref().expect("checked source declaration").name.name.as_str(),
                        ty.clone(), &key, name.as_str(),
                    );
                    if let Some(target) = self.ctx.type_aliases.get(&key).cloned() {
                        self.ctx.define_alias(name.clone(), target);
                        let binding = self.unifier.alias_binding(key.as_str());
                        self.unifier.restore_alias_binding(name.clone(), binding);
                    }
                }
                Some((ty, key))
            }
            Err(error) => {
                self.deferred_soundness_errors.push(error);
                None
            }
        }
    }

    /// Read a descriptor by its declaration identity. Older metadata can index
    /// a leaf declaration under its archive bundle or a root-stripped key;
    /// those keys are conveniences, never proof of another declaring owner.
    /// Probe only the existing ordered index along the module's ancestors and
    /// its bare lookup alias, so a field lookup does not scan the complete archive.
    /// Every key must still carry the exact requested declaration owner.
    pub(crate) fn metadata_type_with_declaring_key<'a, M: crate::core_metadata_index::MetadataLookup>(
        metadata: &'a M,
        declaring_key: &Text,
    ) -> Maybe<&'a crate::core_metadata::TypeDescriptor> {
        metadata.md_declaring_type(declaring_key.as_str())
    }

    /// A nominal record and its field template are separate registrations.
    /// Publish the template under the descriptor's declaring key even when a
    /// flat-name registration already exists or the archive bundles several
    /// source modules. Consumers must not recover it from a same-leaf winner.
    fn register_metadata_record_shape(
        &mut self,
        descriptor: &crate::core_metadata::TypeDescriptor,
    ) {
        let crate::core_metadata::TypeDescriptorKind::Record { fields } = &descriptor.kind else {
            return;
        };
        if descriptor.is_transparent_wrapper {
            return;
        }
        let owner = Self::metadata_declaring_key(descriptor);
        // Legacy descriptors without an owner share the lexical namespace.
        // Preserve the lazy loader's existing source-declaration precedence;
        // an absent auxiliary slot is not permission to claim that name.
        if !owner.contains(".") && self.current_module_declared_types.contains(owner.as_str()) {
            return;
        }
        let key: Text = format!("__struct_fields_{owner}").into();
        if self.ctx.lookup_type(key.as_str()).is_none() {
            let field_map = fields.iter().map(|field| {
                let ty = if field.ty.is_empty() {
                    Type::Var(crate::ty::TypeVar::fresh())
                } else {
                    super::helpers::parse_metadata_member_type(field.ty.as_str(), descriptor, self.core_metadata.as_deref())
                };
                (field.name.clone(), ty)
            }).collect();
            self.ctx.define_type(key, Type::Record(field_map));
        }
        self.register_metadata_parameters(&owner, descriptor);
    }

    /// Pure metadata variants (e.g. `Ordering`, `Maybe`, `Result`) omit
    /// `source_declaration`, so they bypass `with_source_type_registration`.
    /// Publish their nominal declaration kind + arity into `protocol_checker`'s
    /// type authority so head-disjointness and Copy/Drop overlap proofs
    /// distinguish them from built-in types like `Text` and other nominal heads.
    fn register_metadata_type_authority(
        &mut self,
        descriptor: &crate::core_metadata::TypeDescriptor,
    ) {
        if !matches!(
            descriptor.kind,
            crate::core_metadata::TypeDescriptorKind::Variant { .. }
        ) {
            return;
        }
        let declaring_key = Self::metadata_declaring_key(descriptor);
        if !declaring_key.contains(".")
            && self
                .current_module_declared_types
                .contains(declaring_key.as_str())
        {
            return;
        }
        // A monomorphic sum still owns a constructor template with zero
        // parameters. The simple-name loader may have registered a different
        // declaration. Publish only the exact owner's body and slots here:
        // loading a qualified type must not import its bare cases.
        if descriptor.source_declaration.is_none()
            && descriptor.generic_params.is_empty()
            && declaring_key.contains(".")
            && self.unifier.declared_variant_template(&declaring_key).is_none()
        {
            let body = self.type_descriptor_to_type(descriptor);
            self.unifier.register_original_variant_type(declaring_key.clone(), body);
            self.unifier.register_variant_parameters(declaring_key.clone(), List::new());
        }
        let arity = Some(descriptor.generic_params.len());
        let mut registry = self.protocol_checker.write();
        registry.register_type_declaration_kind(
            declaring_key.clone(),
            verum_ast::decl::TypeDeclBodyKind::Variant,
            arity,
            None,
        );
        if self.ctx.builtin_type_definition(&descriptor.name).is_some()
            && descriptor.name != declaring_key
        {
            registry.register_type_declaration_kind(
                descriptor.name.clone(),
                verum_ast::decl::TypeDeclBodyKind::Variant,
                arity,
                None,
            );
        }
    }

    /// Preserve the variables minted for a nominal metadata template in its
    /// declaration order. Alias and variant payloads have their own parameter
    /// registration paths and must not borrow this template's variables.
    fn register_metadata_nominal_parameter_slots(
        &mut self,
        key: &Text,
        descriptor: &crate::core_metadata::TypeDescriptor,
        ty: &Type,
    ) {
        use crate::core_metadata::TypeDescriptorKind;
        if matches!(
            descriptor.kind,
            TypeDescriptorKind::Alias { .. } | TypeDescriptorKind::Variant { .. }
        ) {
            return;
        }
        if let Type::Generic { name, args } = ty
            && name == &Self::metadata_declaring_key(descriptor)
            && args.len() == descriptor.generic_params.len()
        {
            self.ctx.define_type(
                format!("__type_var_order_{key}"),
                Type::Tuple(args.clone()),
            );
        }
    }

    /// Parameter names/defaults belong to the selected descriptor key, even
    /// when another declaring owner occupies its simple-name registration.
    pub(super) fn register_metadata_parameters(
        &mut self,
        key: &Text,
        descriptor: &crate::core_metadata::TypeDescriptor,
    ) {
        if descriptor.generic_params.is_empty() {
            return;
        }
        self.type_generics_count.insert(key.clone(), descriptor.generic_params.len());
        let parameters_key = format!("__type_params_{key}");
        if self.ctx.lookup_type(&parameters_key).is_none() {
            let is_sum = matches!(descriptor.kind, crate::core_metadata::TypeDescriptorKind::Variant { .. });
            // Constructor recovery reads these values as well as their names.
            // A sum's ordered payload variables come only from its signature
            // producer; publishing placeholders first would suppress them.
            let sum_slots = match self.ctx.lookup_type(&format!("__type_var_order_{key}")) {
                Some(Type::Tuple(slots)) if is_sum && slots.len() == descriptor.generic_params.len() => Some(slots),
                _ => None,
            };
            if !is_sum || sum_slots.is_some() {
                let parameters = descriptor.generic_params.iter().enumerate()
                    .map(|(index, parameter)| {
                        let slot = match sum_slots {
                            Some(slots) => slots[index].clone(),
                            // Legacy type-only descriptors retain declared named
                            // slots, just like source record/alias declarations.
                            // Int is a concrete carrier, never a parameter marker.
                            None => Type::Named {
                                path: Path::single(Ident::new(parameter.name.as_str(), Span::default())),
                                args: List::new(),
                            },
                        };
                        (parameter.name.clone(), slot)
                    })
                    .collect();
                self.ctx.define_type(parameters_key, Type::Record(parameters));
            }
        }
        let defaults_key = format!("__type_param_defaults_{key}");
        if self.ctx.lookup_type(&defaults_key).is_none() {
            let mut any_default = false;
            let defaults = descriptor.generic_params.iter().map(|parameter| {
                match &parameter.default {
                    Some(default) if !default.is_empty() => {
                        any_default = true;
                        parse_descriptor_type_string(default.as_str())
                    }
                    _ => Type::Unknown,
                }
            }).collect();
            if any_default {
                self.ctx.define_type(defaults_key, Type::Tuple(defaults));
            }
        }
    }

    /// Both simple and mounted archive aliases use the same target and the
    /// alias declaration's own ordered parameters, before target expansion.
    fn register_metadata_alias(
        &mut self,
        key: &Text,
        descriptor: &crate::core_metadata::TypeDescriptor,
    ) -> Option<Text> {
        let crate::core_metadata::TypeDescriptorKind::Alias { target } = &descriptor.kind else {
            return None;
        };
        let declaring_key = self.metadata_registration_key(key, descriptor);
        let registration_key = declaring_key.as_ref().unwrap_or(key);
        let canonical_key = Self::metadata_declaring_key(descriptor);
        let parameters: List<Text> = descriptor
            .generic_params
            .iter()
            .map(|parameter| parameter.name.clone())
            .collect();
        let parsed_target = parse_descriptor_type_string(target.as_str());
        let target_ty = match self.core_metadata.as_deref() {
            Some(index) => Self::canonicalize_metadata_alias_target(parsed_target, &parameters, index),
            None => parsed_target,
        };
        if crate::env_flag_set!("VERUM_TRACE_ALIAS") {
            eprintln!(
                "[alias-trace] lazy register alias '{}' -> '{}' (parsed: {:?})",
                registration_key, target, target_ty
            );
        }
        // A type-only archive alias has no source registration transaction.
        // Give protocol selection the same ordered substitution as unification
        // before it indexes implementations by receiver head. Only an exact
        // declared target can authorize the alias, never a lookup spelling.
        if descriptor.source_declaration.is_none()
            && self.ctx.type_aliases.get(&canonical_key) != Some(&target_ty)
            && (canonical_key.contains(".") || !self.current_module_declared_types.contains(canonical_key.as_str()))
            && let Some((head, arguments)) = self.conversion_nominal_head(&target_ty)
            && let Some(metadata) = &self.core_metadata
            && Self::metadata_type_with_declaring_key(metadata.as_ref(), &head)
                .is_some_and(|target| target.generic_params.len() == arguments.len())
            && !target_ty.contains_type(|ty| matches!(ty, Type::Unknown | Type::Var(_) | Type::Placeholder { .. }))
        {
            let slots: List<_> = parameters.iter().map(|_| crate::ty::TypeVar::fresh()).collect();
            let named: indexmap::IndexMap<_, _> = parameters.iter().cloned()
                .zip(slots.iter().copied().map(Type::Var)).collect();
            if named.len() == parameters.len()
                && let Ok(body) = self.substitute_declared_named_slots(&target_ty, &named)
                && let Ok(alias) = crate::protocol::AssociatedTypeAssignment::family(slots, body)
            {
                self.protocol_checker.write().register_type_declaration_kind(
                    canonical_key.clone(), verum_ast::decl::TypeDeclBodyKind::Alias,
                    Some(parameters.len()), Some(alias),
                );
            }
        }
        let mut publish = |alias_key: Text| {
            self.ctx.define_alias(alias_key.clone(), target_ty.clone());
            self.unifier
                .register_type_alias(alias_key.clone(), target_ty.clone());
            if !parameters.is_empty() {
                self.unifier
                    .register_type_alias_params(alias_key.clone(), parameters.clone());
                self.register_metadata_alias_type_params(&alias_key, parameters.as_slice());
            }
        };
        publish(registration_key.clone());
        // A bundled submodule alias (whose `origin_module_path` differs from
        // its archive `module_path`) may be indexed only under its bare or
        // archive-bundle keys. Always publish its canonical declaring owner so
        // qualified alias expansion resolves the declaration itself.
        if canonical_key != *registration_key {
            publish(canonical_key);
        }
        Some(target.clone())
    }

    pub(super) fn register_metadata_alias_type_params(&mut self, alias_key: &Text, parameters: &[Text]) {
        if parameters.is_empty()
            || (!alias_key.contains(".")
                && self.current_module_declared_types.contains(alias_key.as_str()))
        {
            return;
        }
        let parameters_key = format!("__type_params_{alias_key}");
        if self.ctx.lookup_type(&parameters_key).is_some() {
            return;
        }
        let params_record = parameters
            .iter()
            .map(|parameter| {
                let slot = Type::Named {
                    path: Path::single(Ident::new(parameter.as_str(), Span::default())),
                    args: List::new(),
                };
                (parameter.clone(), slot)
            })
            .collect();
        self.ctx
            .define_type(parameters_key, Type::Record(params_record));
    }

    pub(super) fn push_metadata_member_type_names(
        raw: &str,
        type_desc: &crate::core_metadata::TypeDescriptor,
        metadata: Option<&crate::core_metadata_index::CoreMetadataIndex>,
        pending: &mut Vec<Text>,
    ) {
        let parsed = super::helpers::parse_metadata_member_type(raw, type_desc, metadata);
        let start = pending.len();
        Self::push_referenced_type_names(&parsed, pending);
        let Some(metadata) = metadata else {
            return;
        };
        let owner = type_desc
            .origin_module_path
            .as_ref()
            .filter(|s| !s.is_empty())
            .unwrap_or(&type_desc.module_path);
        if owner.is_empty() {
            return;
        }
        let end = pending.len();
        for idx in start..end {
            let entry = pending[idx].clone();
            if entry.contains(".")
                || type_desc
                    .generic_params
                    .iter()
                    .any(|gp| gp.name.as_str() == entry.as_str())
            {
                continue;
            }
            let sibling: Text = format!("{owner}.{entry}").into();
            if metadata.contains_type(sibling.as_str()) {
                pending.push(sibling);
            } else if let Some(target) = metadata
                .get_declaration_type_bindings(owner.as_str())
                .and_then(|bindings| bindings.get(&entry))
                .and_then(|target| target.as_ref())
            {
                if metadata.contains_type(target.as_str()) {
                    pending.push(target.clone());
                }
            }
        }
    }

    pub(super) fn register_metadata_resource_discipline(&mut self, descriptor: &crate::core_metadata::TypeDescriptor) {
        self.affine_tracker.register_resource_discipline(
            Self::metadata_declaring_key(descriptor), descriptor.resource_discipline,
        );
    }

    /// Declaration fact only; Unknown is not permission to copy or destroy.
    pub fn declared_resource_discipline(&self, owner_key: &str) -> verum_common::ResourceDiscipline {
        let discipline = self.affine_tracker.resource_discipline(owner_key);
        if discipline != verum_common::ResourceDiscipline::Unknown {
            return discipline;
        }
        self.core_metadata
            .as_ref()
            .and_then(|metadata| {
                Self::metadata_type_with_declaring_key(metadata.as_ref(), &Text::from(owner_key))
            })
            .map(|descriptor| descriptor.resource_discipline)
            .unwrap_or(verum_common::ResourceDiscipline::Unknown)
    }

    pub fn ensure_stdlib_type_loaded(
        &mut self,
        name: &Text,
        pending: &mut Vec<Text>,
    ) {
        let metadata = match &self.core_metadata {
            Maybe::Some(m) => m.clone(),
            Maybe::None => return,
        };
        // T1013: `metadata` above is a LOCAL clone of the Arc, so a reference
        // into it does not borrow `self` and can be held across the `&mut self`
        // registration calls below. The clone was copying a whole
        // `TypeDescriptor` — fields, variants, spans, texts — once per type in
        // the transitive closure, and `sample` put this function at the top of
        // the profile with its leaves in memmove/malloc.
        let source = match metadata.type_for_replay(name.as_str()) {
            Some(td) => td,
            None => {
                if crate::ctor_trace_enabled() {
                    eprintln!("[ctor-trace] ensure-load MISS name={}", name);
                }
                return;
            }
        };
        // A PRIVATE stdlib type is not the user's to name.  Metadata
        // keeps its descriptor — a public signature may still mention
        // it, and dropping it would make that signature unresolvable —
        // but naming it in user code must MISS exactly as an unknown
        // type does.  Without this, `let x: AliasEntry = 0;` reports a
        // type mismatch naming `AliasEntry` instead of `error<E101>:
        // type not found`, for 182 private-only names.
        //
        // **PRIVATE-HOMONYM-DOES-NOT-HIDE-PUBLIC-1 (T1201).** The simple
        // key is FIRST-WINS across the whole archive
        // (`archive_metadata.rs`, `if !simple_slot_was_occupied`), so a
        // private declaration can OWN the simple name of a public type
        // it has nothing to do with.  The rule above then read the wrong
        // descriptor and refused the public type as if it were private.
        //
        // Measured: `core/net/quic/stats_prometheus.vr:231` declares a
        // private `type TextBuilder is { parts: List<Text> }`; the public
        // `TextBuilder` is `core/text/builder.vr:77`.  A program that
        // mounts the public one BY PATH got
        //
        //     error<E400>: no method named `is_empty` found for type
        //                  `TextBuilder`
        //
        // because this function returned before registering any of its
        // methods.  `check-type-name-collisions` is green at 132
        // colliding simple names, 68 of them method-bearing, so the
        // exposure is the collision list rather than this one pair.
        //
        // The rule is about the DECLARATION the user reaches, not about
        // the name: when the simple slot holds a private descriptor,
        // look for a PUBLIC one of the same simple name under a
        // qualified key before giving up.  A name with no public
        // declaration anywhere still misses, which is the case A94
        // measured and the 182 private-only names it covers.
        // A private declaration remains nameable inside its own declaring
        // module (and wherever its restricted visibility reaches): that is
        // where its inherent and protocol implementations are checked.
        let type_desc = source.descriptor();
        let is_unconditionally_public =
            type_desc.declared_visibility() == verum_ast::Visibility::Public;
        let declared_here = !is_unconditionally_public && {
            let owner = type_desc
                .origin_module_path
                .as_ref()
                .filter(|owner| !owner.is_empty())
                .unwrap_or(&type_desc.module_path)
                .clone();
            !owner.is_empty()
                && self
                    .check_archived_type_visibility(type_desc, &owner, &type_desc.name, Span::dummy())
                    .is_ok()
        };
        let (descriptor_key, source) = if is_unconditionally_public || declared_here {
            (name.clone(), source)
        } else {
            match metadata.find_public_homonym(name.as_str()) {
                Some((key, public_td)) => {
                    if crate::ctor_trace_enabled() {
                        eprintln!(
                            "[ctor-trace] ensure-load PRIVATE-SHADOW name={} \
                             recovered public descriptor at '{}'",
                            name, key
                        );
                    }
                    (key, TypeDescriptorRef::from(public_td))
                }
                None => {
                    if crate::ctor_trace_enabled() {
                        eprintln!("[ctor-trace] ensure-load PRIVATE name={}", name);
                    }
                    return;
                }
            }
        };
        let type_desc = source.descriptor();
        let declaring_key = self.metadata_registration_key(name, type_desc);
        let name = declaring_key.as_ref().unwrap_or(name);
        self.register_metadata_resource_discipline(type_desc);
        if type_desc.source_declaration.is_some() {
            if self.register_metadata_source_type(name, source).is_some() {
                self.load_metadata_members(name, &descriptor_key, &metadata, pending);
            }
            if let crate::core_metadata::TypeDescriptorKind::Alias { target } = &type_desc.kind {
                let params: List<Text> = type_desc
                    .generic_params
                    .iter()
                    .map(|p| p.name.clone())
                    .collect();
                let target_ty = Self::canonicalize_metadata_alias_target(
                    parse_descriptor_type_string(target.as_str()),
                    &params,
                    metadata.as_ref(),
                );
                Self::push_referenced_type_names(&target_ty, pending);
            }
            return;
        }
        self.register_metadata_record_shape(type_desc);
        self.register_metadata_type_authority(type_desc);
        // A registered alias does not prove its target was loaded: eager
        // registration and lazy dependency loading are separate operations.
        if let crate::core_metadata::TypeDescriptorKind::Alias { target } = &type_desc.kind {
            let params: List<Text> = type_desc
                .generic_params
                .iter()
                .map(|p| p.name.clone())
                .collect();
            let target = Self::canonicalize_metadata_alias_target(
                parse_descriptor_type_string(target.as_str()),
                &params,
                metadata.as_ref(),
            );
            Self::push_referenced_type_names(&target, pending);
        }
        if crate::ctor_trace_enabled() {
            eprintln!(
                "[ctor-trace] ensure-load HIT name={} kind_record={} in_ctx={}",
                name,
                matches!(
                    type_desc.kind,
                    crate::core_metadata::TypeDescriptorKind::Record { .. }
                ),
                self.ctx.lookup_type(name.as_str()).is_some(),
            );
        }
        // For built-in primitive types (Text, Int, Float, Bool, …)
        // already registered by `register_builtins`, the type
        // definition does NOT need re-registration — but its
        // inherent-method bucket DOES need population from
        // `core_metadata`, otherwise method-call typecheck
        // (`text.push_str(...)`, `text.trim()`, …) fails despite
        // the bodies being present in the precompiled archive.
        // Run the type-definition registration only when the type
        // isn't yet in ctx, but ALWAYS run inherent-method
        // registration (which is idempotent — skips already-
        // populated method names).
        // T0724 residual: registered OUTSIDE the "type not yet loaded"
        // guard below, deliberately.
        //
        // The whole registration block used to sit inside that guard, so a
        // type already present in ctx — put there by any earlier path —
        // short-circuited the helper and `__type_params_<name>` was never
        // written. The record-literal checker reads exactly that key to
        // build its parameter substitution, so every archive-imported
        // GENERIC record kept its declared field types as parameter NAMES:
        // `Edge { src: 1, tgt: 2, label: 7 }` failed `expected 'L', found
        // 'Int'`, and an explicit `Edge<Int, Int>` annotation did not help,
        // because an empty parameter list gives the type ARGS nothing to
        // bind to.
        //
        // The presence of the TYPE and the presence of its PARAMS are two
        // facts; one guard cannot stand for both.
        // Sums and aliases also carry declared defaults and arity. The
        // selected template key now travels with generic resolution, so these
        // facts must be published for every descriptor kind. Keep source-name
        // ownership below: an ambient descriptor cannot redefine a local type.
        // A DECLARATION OWNS ITS NAME (T0780).
        //
        // How many parameters a type has is a fact of its DECLARATION,
        // not of the simple name it happens to share. This write is
        // keyed by simple name and used to run unconditionally, so a
        // file declaring `type Cell is { v: Int }` — no parameters —
        // had the library's nine-levels-down `Cell<T>` set its arity to
        // one behind its back. The literal `Cell { v: 3 }` then typed
        // as `Cell<_>` while `fn f(c: Cell)` still meant the declared
        // type, and the file failed with `expected 'Cell', found
        // 'Cell<_>'` — a program correct in its own terms, rejected
        // because of a name it never referenced.
        //
        // The type DEFINITION below is already guarded this way (it
        // only registers when nothing holds the name). Arity is the
        // same fact about the same type and needs the same guard: the
        // comment further up is right that the presence of a type and
        // the presence of its params are two facts, but neither of them
        // is the library's to state about someone else's declaration.
        let declared_here = self
            .current_module_declared_types
            .contains(name.as_str());
        if self.ctx.lookup_type(name.as_str()).is_none() {
            // Convert + register this single type.  Mirror of the body
            // of `load_stdlib_from_metadata` reduced to one entry.
            let ty = self.type_descriptor_to_type(&type_desc);
            self.register_metadata_nominal_parameter_slots(name, type_desc, &ty);
            self.ctx.define_type(name.clone(), ty.clone());
            self.ctx.env.insert(name.clone(), TypeScheme::mono(ty.clone()));

            // Mirror the eager loader's `type_generics_count` write.
            // Without this, `try_resolve_variant_constructor` falls
            // into its `generics_count == 0` branch and synthesises
            // bare `Type::Named { path: parent, args: [] }` for the
            // constructor return — every `Ok(x)` / `Err(e)` /
            // `Some(x)` value-position use against an expected
            // `Result<T, E>` then fails unification with "found
            // 'Result'" because the synthesised type carries no
            // type arguments.  The eager loader ran this at
            // `load_stdlib_from_metadata` (line 1981-1984); the
            // lazy `ensure_stdlib_type_loaded` path missed it.

            // Type alias: also register in BOTH the ctx's alias
            // registry AND the unifier's alias registry so
            // `try_expand_alias` and the pattern matcher can resolve
            // `IoResult<T>` → `Result<T, IoError>` etc.  Generic
            // alias param-name list goes through
            // `register_type_alias_params` so positional type
            // argument substitution works (`IoResult<Text>` →
            // `Result<Text, StreamError>`, not just
            // `Result<T, StreamError>`).
            //
            // Pre-fix every match pattern over a stdlib alias
            // (`match res { Ok(p) => …, Err(e) => … }` on
            // `IoResult<Text>`) failed `Pattern expects a variant
            // type, but scrutinee has type IoResult<...>`.
            if let Some(target) = self.register_metadata_alias(name, type_desc) {
                let params: List<Text> = type_desc
                    .generic_params
                    .iter()
                    .map(|p| p.name.clone())
                    .collect();
                let target_ty = Self::canonicalize_metadata_alias_target(
                    parse_descriptor_type_string(target.as_str()),
                    &params,
                    metadata.as_ref(),
                );
                Self::push_referenced_type_names(&target_ty, pending);
            }

            // Variant signatures — same logic as the eager loader, gated
            // to this single type.  Pushes payload type names into
            // `pending` so the loop registers them too.
            if let crate::core_metadata::TypeDescriptorKind::Variant { cases } = &type_desc.kind {
                register_variant_signature_for_lazy(self, name, &type_desc, cases, pending);
            }
            // Record fields — parse field type strings and push referenced type names into `pending`.
            if let crate::core_metadata::TypeDescriptorKind::Record { fields } = &type_desc.kind {
                for f in fields.iter() {
                    if !f.ty.is_empty() {
                        Self::push_metadata_member_type_names(
                            f.ty.as_str(),
                            type_desc,
                            Some(metadata.as_ref()),
                            pending,
                        );
                    }
                }
            }
            // Generic param defaults — also dependencies.
            for gp in type_desc.generic_params.iter() {
                if let Maybe::Some(default_text) = &gp.default {
                    if !default_text.is_empty() {
                        Self::push_metadata_member_type_names(
                            default_text.as_str(),
                            type_desc,
                            Some(metadata.as_ref()),
                            pending,
                        );
                    }
                }
            }
        }

        if !declared_here {
            self.register_metadata_parameters(name, type_desc);
        }

        // FUNDAMENTAL #3 — transparent-wrapper newtype inner type
        // registration.  Mirror of the source-decl path at
        // `infer/decls.rs:454` so archive-loaded `type X is T;` and
        // `type X is (T);` produce a `__newtype_inner_X` key — the
        // same one `infer/env.rs:1993-2014` consults when typechecking
        // `<wrapper>.0` access.
        //
        // ALWAYS runs (outside the `lookup_type(name).is_none()` gate
        // above) — mirrors the inherent-methods discipline.  Without
        // this, types already registered into ctx by an upstream
        // pathway (`archive_ctx_loader::populate_ctx_from_archive`
        // primary types, eager `load_stdlib_from_metadata`, or a
        // prior `ensure_stdlib_type_loaded` call) miss the
        // `__newtype_inner_X` registration.  Idempotent: re-defining
        // the same key with the same value is a no-op.
        //
        // The inner-type field is keyed as "_0" by
        // `compile_type_decl`'s Newtype / Tuple-single arms; the
        // parser produces only one such field per transparent
        // wrapper.  Use that field's `ty` text and route it through
        // `parse_descriptor_type_string` so generic-instantiated
        // inner types (`type Cell<T> is (T)`) resolve to the right
        // structural shape.
        if type_desc.is_transparent_wrapper
            && let crate::core_metadata::TypeDescriptorKind::Record { fields } = &type_desc.kind
            && let Some(first_field) = fields.first()
            && !first_field.ty.is_empty()
        {
            let inner_key_text =
                verum_common::Text::from(format!("__newtype_inner_{}", name).as_str());
            if self.ctx.lookup_type(inner_key_text.as_str()).is_none() {
                let inner_ty = parse_descriptor_type_string(first_field.ty.as_str());
                self.ctx.define_type(inner_key_text, inner_ty);
            }
        }

        // **`__struct_fields_<name>` registration for non-transparent
        // Record types** (task #8 / AOT field-type loss close).
        //
        // `type_descriptor_to_type` returns `Type::Named { path, args }`
        // for Records — the canonical nominal-identity form — but
        // doesn't carry the field-type map.  `lookup_field_type`
        // (`infer/modules.rs:11132`) consults the `__struct_fields_<X>`
        // key for Named-receiver field access; without this
        // registration, every stdlib record's `.field` access fails
        // typecheck with `Cannot access field 'X' on non-record type:
        // Unit` (the Unit shape is from the `_` fallthrough arm in
        // `infer_expr_field`'s match because `ctx.lookup_type` returns
        // the bare Named that doesn't structurally encode the fields).
        //
        // Mirrors the source-decl path at `infer/decls.rs:1158`
        // (`register_record_type_body`) which always writes
        // `__struct_fields_<X>` alongside the nominal Named definition.
        //
        // ALWAYS runs (outside the `lookup_type(name).is_none()` gate)
        // for the same idempotency rationale as the transparent-wrapper
        // arm above — types registered by upstream pathways still need
        // the field-type map populated.
        //
        // Skipped for transparent wrappers (handled by the
        // `__newtype_inner_X` arm above — they have no record-shaped
        // field access by definition; users write `.0` not `.field_name`).
        if !type_desc.is_transparent_wrapper
            && let crate::core_metadata::TypeDescriptorKind::Record { fields } = &type_desc.kind
            && !fields.is_empty()
        {
            let struct_key_text =
                verum_common::Text::from(format!("__struct_fields_{}", name).as_str());
            if self.ctx.lookup_type(struct_key_text.as_str()).is_none() {
                let mut field_map: indexmap::IndexMap<verum_common::Text, Type> =
                    indexmap::IndexMap::new();
                for f in fields.iter() {
                    let field_ty = if f.ty.is_empty() {
                        Type::Var(crate::ty::TypeVar::fresh())
                    } else {
                        super::helpers::parse_metadata_member_type(f.ty.as_str(), type_desc, self.core_metadata.as_deref())
                    };
                    field_map.insert(f.name.clone(), field_ty);
                }
                self.ctx
                    .define_type(struct_key_text, Type::Record(field_map));
            }
        }

        // ALWAYS register inherent methods, even when the type
        // itself was already in ctx (e.g. primitives like Text,
        // List, Map registered via `register_builtins`).  Without
        // this unconditional pass, every `text.push_str(...)` /
        // `list.iter()` / `map.get()` call site fails `no method
        // named …` typecheck despite the bodies being in the
        // precompiled archive.  The pass is idempotent — skips
        // method names already populated in the
        // inherent_methods bucket.
        //
        // Method signatures push their referenced type names into
        // `pending` so dependent stdlib types (Path, Metadata,
        // IoResult, …) load transitively — needed for alias
        // resolution + variant pattern matching at user-code
        // call sites.
        // T1013 — THE MEMO GOES HERE, and the placement is the whole fix.
        //
        // Everything above is already guarded: the type DEFINITION by
        // `lookup_type(name).is_none()` at the top of the block, the
        // `__type_params_` / defaults / newtype-inner writes each by their own
        // key. A repeat call skips all of it cheaply. What it does NOT skip is
        // the three registrations below, which are documented as always-run and
        // are the reason a four-line `Set` program spends 2.9s where the same
        // program on `List` spends 0.5s: `ensure_stdlib_type_loaded` is entered
        // 66_846 times, 259 distinct names, 64_228 of them repeats — `Iterator`
        // alone 13_106 times.
        //
        // MEASURED WRONG PLACEMENT FIRST, and it is worth recording because it
        // looked obviously right: memoising at the TOP of the function made the
        // same program 30x SLOWER (list 542ms -> 17_346ms). The deps captured
        // there include the ones pushed from inside the
        // `lookup_type(name).is_none()` block, which a repeat call never pushed
        // — so replaying them added worklist entries that had never existed and
        // the drain exploded. The memo has to cover exactly the span that
        // actually re-runs, which is this one.
        if self.stdlib_tail_registered.contains(name) {
            return;
        }

        // #130 — When the loaded type is itself a Protocol, register
        // its body (methods / super-protocols / type-params) into
        // `protocol_checker` so impl-registration consumers can look
        // up its method signatures.  The eager
        // `load_stdlib_from_metadata` registers every protocol
        // upfront via `metadata.protocols`; the lazy path needs the
        // same hook gated to this single name.
        if matches!(
            type_desc.kind,
            crate::core_metadata::TypeDescriptorKind::Protocol { .. }
        ) {
            self.register_stdlib_protocol_for_name(name, &metadata);
        }

        self.load_metadata_members(name, &descriptor_key, &metadata, pending);
    }

    fn load_metadata_members(
        &mut self,
        name: &Text,
        descriptor_key: &Text,
        metadata: &crate::core_metadata_index::CoreMetadataIndex,
        pending: &mut impl Extend<Text>,
    ) {
        // Tail admissions have no rollback journal. A provisional source
        // declaration must finish its transaction before admitting members.
        if self.source_type_registration.depth != 0 || self.stdlib_tail_registered.contains(name) {
            return;
        }
        if let Some(queue) = &mut self.source_type_registration.metadata_members {
            queue.schedule(name, descriptor_key, &self.current_module_path);
            return;
        }
        let mut queue = super::source_type_registration::MetadataMemberQueue::default();
        queue.schedule(name, descriptor_key, &self.current_module_path);
        self.source_type_registration.metadata_members = Some(queue);
        self.drain_metadata_members(metadata, pending, Set::new());
    }

    fn drain_metadata_members(
        &mut self,
        metadata: &crate::core_metadata_index::CoreMetadataIndex,
        pending: &mut impl Extend<Text>,
        mut admitted_owners: Set<Text>,
    ) {
        let ambient = self.current_module_path.clone();
        while let Some(job) = self.source_type_registration.metadata_members.as_mut().and_then(|q| q.pop()) {
            // Preserve the original visibility decision, including a public
            // descriptor reached through a private simple-name collision.
            let descriptor = metadata.get_type(job.descriptor_key.as_str()).expect("scheduled metadata descriptor");
            self.current_module_path = job.module;
            let errors = self.deferred_soundness_errors.len();
            pending.extend(self.register_inherent_methods_from_metadata(&job.name, descriptor, metadata));
            // Inherent methods bind each spelling. Implementations attach to
            // their declaring owner, even if a signature reached it again via
            // a second spelling during this drain. Failed owners remain retryable.
            let owner = Self::metadata_impl_owner(&job.name, metadata);
            if !admitted_owners.contains(&owner) {
                pending.extend(self.register_stdlib_impls_for_target(&job.name));
            }
            if self.deferred_soundness_errors.len() == errors {
                admitted_owners.insert(owner);
                self.stdlib_tail_registered.insert(job.name);
            }
        }
        self.current_module_path = ambient;
        self.source_type_registration.metadata_members = None;
    }

    /// Bounded-drain wrapper over [`Self::ensure_stdlib_type_loaded`]:
    /// load `name` plus the stdlib dependencies its registration
    /// transitively references (same 256-step bound every inline
    /// drain site uses). Idempotent; no-op without metadata or for
    /// non-stdlib names.
    pub(crate) fn ensure_stdlib_type_loaded_transitive(&mut self, name: &Text) {
        let mut pending: Vec<Text> = Vec::new();
        self.ensure_stdlib_type_loaded(name, &mut pending);
        let mut bound = 256usize;
        while let Some(next) = pending.pop() {
            bound = bound.saturating_sub(1);
            if bound == 0 {
                break;
            }
            self.ensure_stdlib_type_loaded(&next, &mut pending);
        }
    }

    /// A returned source iterable may have no directly imported methods. Load
    /// its declared protocol implementation before projecting the element type.
    pub(crate) fn resolve_into_iterator_with_loading(
        &mut self,
        ty: &Type,
        span: Span,
    ) -> Result<Option<crate::protocol::IntoIteratorResolution>> {
        use verum_common::well_known_types::WellKnownProtocol;
        let mut head = ty;
        loop {
            match head {
                Type::Reference { inner, .. }
                | Type::CheckedReference { inner, .. }
                | Type::UnsafeReference { inner, .. }
                | Type::Ownership { inner, .. } => head = inner,
                _ => break,
            }
        }
        let head_name = match head {
            Type::Named { path, .. } => crate::ty::nominal_path_name(path).map(|name| Text::from(name.as_ref())),
            Type::Generic { name, .. } => Some(name.clone()),
            _ => None,
        };
        if let Some(name) = head_name {
            self.ensure_stdlib_type_loaded_transitive(&name);
        }
        let role = WellKnownProtocol::IntoIterator;
        let Some(name) = self.source_operator_name(role) else {
            return Ok(self.protocol_checker.read().resolve_into_iterator_protocol(ty));
        };
        self.with_source_operator(head, name, span, |registry, protocol, environment| {
            registry.read().into_iterator_in(ty, protocol, environment)
        })
    }

    pub(super) fn declared_iterator_item(&mut self, ty: &Type, span: Span) -> Result<Option<Type>> {
        use verum_common::well_known_types::WellKnownProtocol;
        let Some(name) = self.source_operator_name(WellKnownProtocol::Iterator) else { return Ok(None); };
        self.with_source_operator(ty, name, span, |registry, protocol, environment| {
            registry.read().operator_member_in(ty, protocol, "Item", environment)
        })
    }

    /// MOUNT-TYPE-AUTHORITY-1 — mount-scoped lazy type load.
    ///
    /// Load the stdlib type that the file's `mount <module>.{Name}`
    /// actually names, via the OWNING-MODULE-QUALIFIED metadata key
    /// (`<module>.<Name>` — always emitted by
    /// `archive_metadata::register_module_metadata` alongside the
    /// collision-prone simple slot), and register it under that
    /// qualified ctx key.
    ///
    /// This is the TYPE-layer companion of
    /// `resolve_function_via_metadata_reexports` (the D1 free-fn
    /// fix): the archive-driven stdlib loader builds every module's
    /// `ModuleInfo` around a synthetic EMPTY AST, so the AST-walking
    /// type importer inside `import_type_export` finds no
    /// declaration to register — a mounted type's only durable home
    /// is `core_metadata.types`.  When TWO stdlib modules declare
    /// the same simple type name, `metadata.types[<simple>]` holds
    /// only one of them (deterministic collision policy at the
    /// bake), so the lazy `ensure_stdlib_type_loaded` can hand a
    /// mounted file the OTHER module's type.  Resolving through the
    /// qualified key is collision-immune.
    ///
    /// Follows the `module_reexports` chain to a fixpoint (Stage C,
    /// T0566) via `reexport_source_module_for`, so a multi-level
    /// umbrella (`mount core.x.{Name}` where `core/x/mod.vr` re-exports
    /// `Name` from `core.x.mid` which re-exports it from `core.x.leaf`)
    /// resolves to the TRUE defining module's key — not just the first
    /// hop. `reexport_source_module_for` is the single transitive
    /// re-export authority (name-resolution.md §3.6 + §3.7).
    ///
    /// Registers ONLY qualified ctx slots — the flat simple-name
    /// table is left untouched, so unmounted files (and every other
    /// simple-name consumer) keep today's behavior. Declaration authority is
    /// rechecked before reusing the flat or qualified registrations.
    ///
    /// Stdlib-agnostic per `crates/verum_types/src/AGENTS.md`: the
    /// mapping comes from `imported_names` (caller) + metadata keys,
    /// never from type-name knowledge.
    pub(crate) fn ensure_mounted_type_loaded_qualified(
        &mut self,
        name: &str,
        canonical_module: &str,
    ) -> Option<Type> {
        self.ensure_mounted_type_loaded_with_parameter_key(name, canonical_module)
            .map(|(ty, _)| ty)
    }

    /// A mount obeys the declaration's visibility from the importing module.
    /// Field and signature replay use the declaring module's authority.
    pub(super) fn ensure_visible_mounted_type_loaded_qualified(
        &mut self,
        name: &str,
        canonical_module: &str,
        span: Span,
    ) -> Result<Option<(Type, Text)>> {
        let Some((ty, key)) = self.load_mounted_type_checked(name, canonical_module, true, span)?
        else {
            return Ok(None);
        };
        if matches!(ty, Type::Variant(_)) {
            // A mount carries the selected sum's identity, not just its payload
            // map. Renames must retain that owner for construction and patterns.
            let Some(descriptor) = self
                .core_metadata
                .as_ref()
                .and_then(|md| md.get_type(key.as_str()))
            else {
                return Ok(None);
            };
            let nominal = Type::Named {
                path: Self::text_to_path(&Self::metadata_declaring_key(descriptor)),
                args: List::new(),
            };
            return Ok(Some((nominal, key)));
        }
        Ok(Some((ty, key)))
    }

    /// Keep the selected registration key with its template. A same-owner
    /// flat template and a separately loaded qualified template may contain
    /// different parameter variables even though they denote one declaration.
    pub(super) fn ensure_mounted_type_loaded_with_parameter_key(
        &mut self,
        name: &str,
        canonical_module: &str,
    ) -> Option<(Type, Text)> {
        self.load_mounted_type(name, canonical_module, false)
    }

    pub(super) fn load_mounted_type(
        &mut self,
        name: &str,
        canonical_module: &str,
        require_visible: bool,
    ) -> Option<(Type, Text)> {
        self.load_mounted_type_checked(name, canonical_module, require_visible, Span::dummy())
            .ok()
            .flatten()
    }

    pub(super) fn load_mounted_type_checked(
        &mut self,
        name: &str,
        canonical_module: &str,
        require_visible: bool,
        span: Span,
    ) -> Result<Option<(Type, Text)>> {
        let metadata = match &self.core_metadata {
            Maybe::Some(m) => m.clone(),
            Maybe::None => return Ok(None),
        };
        let direct_key: Text =
            format!("{}.{}", canonical_module, name).into();
        // Re-export metadata supplies both the actual declaration name and
        // owner. An ancestor index or cached context entry cannot establish
        // that authority merely because its trailing name matches.
        let (declared_name, declared_module) = self
            .reexport_source_module_for(canonical_module, name)
            .unwrap_or_else(|| (name.into(), canonical_module.into()));
        let owning_key: Text = format!("{declared_module}.{declared_name}").into();
        // The local Arc keeps this precise index and its shards alive across
        // mutable checker calls. Borrow the selected declaration, including its
        // source and methods, even when a nested signature mounts it again.
        let Some(source) = metadata.declaring_type_for_replay(owning_key.as_str()) else {
            return Ok(None);
        };
        let desc = source.descriptor();
        if require_visible {
            self.check_archived_type_visibility(desc, &declared_module, &declared_name, span)?;
        }
        self.register_metadata_resource_discipline(desc);
        let is_unconditionally_public =
            desc.declared_visibility() == verum_ast::Visibility::Public;
        if desc.source_declaration.is_some() {
            let loaded = if is_unconditionally_public {
                self.register_metadata_source_type(&direct_key, source)
            } else {
                match self.load_metadata_source_type(source) {
                    Ok(loaded) => Some(loaded),
                    Err(error) => {
                        self.deferred_soundness_errors.push(error);
                        None
                    }
                }
            };
            if loaded.is_some() {
                // A mounted nominal declaration includes its methods and
                // implementation obligations. Reuse the ordinary lazy drain;
                // loading only the shape leaves associated projections inert.
                self.ensure_stdlib_type_loaded_transitive(&owning_key);
            }
            return Ok(loaded);
        }
        self.register_metadata_record_shape(desc);
        self.register_metadata_type_authority(desc);

        // Run the standard SIMPLE-name lazy load only for unconditionally public
        // declarations. Private carriers must stay scoped to their canonical
        // declaring owner and never mint bare flat names or field/param tables.
        let name_text = declared_name;
        let mut pending: Vec<Text> = Vec::new();
        if is_unconditionally_public {
            self.ensure_stdlib_type_loaded(&name_text, &mut pending);
            let mut bound = 256usize;
            while let Some(next) = pending.pop() {
                bound = bound.saturating_sub(1);
                if bound == 0 {
                    break;
                }
                self.ensure_stdlib_type_loaded(&next, &mut pending);
            }
        }

        // Non-colliding fast path: when the metadata SIMPLE slot
        // holds THIS SAME declaring owner (including its source-module
        // origin, not merely its archive bundle) and kind, the flat path
        // already resolves the mounted name
        // correctly — return the bare ctx registration VERBATIM and
        // register NO qualified keys.  Every §Y consumer's hit/miss
        // pattern then stays byte-identical to pre-fix behavior for
        // unique names.  (Registering qualified ctx keys for a
        // unique GENERIC record flipped `lookup_record_type`'s
        // mount-scoped probe from miss to hit with a value shape its
        // record-literal consumer can't use — meta/contexts
        // `ParseResult<Int>` E103.)  The qualified machinery below
        // engages for genuine collisions only.
        // THE FAST PATH INFERS ctx CORRECTNESS FROM *METADATA* AGREEMENT,
        // AND THE TWO TABLES CAN DISAGREE (A120) — BUT MAKING IT STEP ASIDE
        // COSTS 1366 TESTS, MEASURED 2026-09-13 AND REVERTED.
        //
        // The diagnosis stands: `VERUM_TRACE_DEFTYPE` shows that for `Child`
        // — declared at `core/sys/process_ops.vr:99` and again at
        // `core/io/process.vr:310` — `core.sys.process_ops.Child` is never
        // registered as a type, because this early return fires. The
        // metadata simple slot agreed with the descriptor while the ctx flat
        // entry had last been written by the OTHER module.
        //
        // The obvious repair — skip the shortcut when `metadata.types` files
        // more than one type under the simple name — was implemented and
        // measured against the whole suite: **874 failures became 2240.**
        // `base/result/unit_test` 0 -> 150, `base/maybe/unit_test` 0 -> 135,
        // `text/text/protocol_test` 0 -> 119, and eleven more files went from
        // clean to entirely red, with diagnostics like `no method named
        // 'is_none' found for type 'T'` — the qualified registration changes
        // what a GENERIC receiver resolves to. It also fixed nothing: the
        // mount still bound the flat entry and `c.read_stdout()` was still
        // refused.
        //
        // The comment below already warned of exactly this shape for
        // `ParseResult<Int>`, and "contested names only" is not a narrow
        // enough guard, because the contested set includes the generic
        // vocabulary the whole corpus is written in.
        //
        // So the fix is NOT here. Registration is necessary and not
        // sufficient; lookup is the other half, and until lookup prefers a
        // qualified entry, publishing one does harm.
        // A mounted transparent alias owns its target, parameter order and
        // declaration key. The bare context slot can still hold a language
        // placeholder or a homonym in the consuming file even when both
        // archive indices name the same declaration.
        if is_unconditionally_public
            && !matches!(desc.kind, crate::core_metadata::TypeDescriptorKind::Alias { .. })
            && let Some(simple_desc) = metadata.get_type(name_text.as_str())
            && Self::metadata_declaring_key(simple_desc) == owning_key
            && std::mem::discriminant(&simple_desc.kind)
                == std::mem::discriminant(&desc.kind)
        {
            if let Some(existing) = self.ctx.lookup_type(name_text.as_str()) {
                // The flat context may have recovered a different public
                // homonym. Reuse structural/legacy carriers, but never an
                // explicitly qualified nominal belonging to another owner.
                let existing_owner = match existing {
                    Type::Named { path, .. } => Some(self.path_to_string(path)),
                    Type::Generic { name, .. } => Some(name.clone()),
                    _ => None,
                };
                let nominal = owning_key != name_text && matches!(
                    desc.kind,
                    crate::core_metadata::TypeDescriptorKind::Record { .. }
                        | crate::core_metadata::TypeDescriptorKind::Variant { .. }
                        | crate::core_metadata::TypeDescriptorKind::Protocol { .. }
                );
                let builtin = existing.primitive_name().is_some()
                    || existing_owner.as_ref().is_some_and(|name|
                        verum_common::well_known_types::type_names::is_primitive_value_type(name.as_str()));
                if !(nominal && builtin) && existing_owner.is_none_or(|owner| {
                    !owner.contains(".") || owner == owning_key
                }) {
                    let ty = existing.clone();
                    self.register_metadata_parameters(&name_text, desc);
                    return Ok(Some((ty, name_text)));
                }
            } else {
                self.register_metadata_parameters(&name_text, desc);
                return Ok(Some((self.type_descriptor_to_type(desc), name_text)));
            }
        }

        self.register_metadata_parameters(&owning_key, desc);
        let ty = if let Some(existing) = self.ctx.lookup_type(owning_key.as_str()) {
            existing.clone()
        } else {
            let ty = self.type_descriptor_to_type(desc);
            self.register_metadata_nominal_parameter_slots(&owning_key, desc, &ty);
            self.ctx.define_type(owning_key.clone(), ty.clone());
            ty
        };
        // A sum's payload variables and their order must be minted together.
        // Reuse the ordinary descriptor producer, never recover variable order
        // by walking a structural payload that may contain foreign parameters.
        let ty = if let crate::core_metadata::TypeDescriptorKind::Variant { cases } = &desc.kind
            && !desc.generic_params.is_empty()
            && self.ctx.lookup_type(&format!("__type_var_order_{owning_key}")).is_none()
        {
            register_variant_signature_for_lazy(self, &owning_key, desc, cases, &mut pending);
            self.register_metadata_parameters(&owning_key, desc);
            self.ctx.lookup_type(owning_key.as_str()).cloned().unwrap_or(ty)
        } else {
            ty
        };
        if self.unifier.alias_binding(owning_key.as_str()).0.is_none()
            && let Some(target) = self.register_metadata_alias(&owning_key, desc)
        {
            pending.push(target);
        }
        if owning_key != direct_key {
            // The re-export key names this exact same template. Preserve its
            // slots/defaults as well as the body when publishing that binding.
            self.register_metadata_parameters(&direct_key, desc);
            self.register_metadata_nominal_parameter_slots(&direct_key, desc, &ty);
            if let Some(order) = self.ctx.lookup_type(&format!("__type_var_order_{owning_key}")).cloned() {
                self.ctx.define_type(format!("__type_var_order_{direct_key}"), order);
            }
            self.ctx.define_type(direct_key.clone(), ty.clone());
            if self.unifier.alias_binding(direct_key.as_str()).0.is_none() {
                self.register_metadata_alias(&direct_key, desc);
            }
        }
        // Dependencies discovered by the shared sum/alias registration obey
        // the same bounded transitive loader as the initial simple-name load.
        let mut bound = 256usize;
        while let Some(next) = pending.pop() {
            bound = bound.saturating_sub(1);
            if bound == 0 {
                break;
            }
            self.ensure_stdlib_type_loaded(&next, &mut pending);
        }

        // Qualified record-fields key for the mount-scoped record
        // consumers: `lookup_record_type` probes
        // `<module>.__struct_fields_<name>` (via
        // `lookup_type_mount_scoped(name, "__struct_fields_")`)
        // before the bare slot, so a COLLIDING mounted record's
        // field map must exist under the qualified key — the bare
        // `__struct_fields_<name>` written by the simple-slot load
        // above may describe the other module's same-named record.
        if !desc.is_transparent_wrapper
            && let crate::core_metadata::TypeDescriptorKind::Record { fields } = &desc.kind
            && !fields.is_empty()
        {
            let mut field_map: indexmap::IndexMap<Text, Type> =
                indexmap::IndexMap::new();
            for f in fields.iter() {
                let field_ty = if f.ty.is_empty() {
                    Type::Var(crate::ty::TypeVar::fresh())
                } else {
                    super::helpers::parse_metadata_member_type(f.ty.as_str(), desc, self.core_metadata.as_deref())
                };
                field_map.insert(f.name.clone(), field_ty);
            }
            for base_key in [&owning_key, &direct_key] {
                let Some((owner, item)) = base_key.rsplit_once('.') else {
                    continue;
                };
                let fields_key: Text = format!("{owner}.__struct_fields_{item}").into();
                if self.ctx.lookup_type(fields_key.as_str()).is_none() {
                    self.ctx
                        .define_type(fields_key, Type::Record(field_map.clone()));
                }
            }
        }

        // SYS-IOENGINE-FD-CTOR (MOUNT-TYPE-AUTHORITY-1 newtype leg) —
        // the exact transparent-wrapper mirror of the qualified
        // `__struct_fields_` block above.  A COLLIDING mounted
        // newtype's ctor/`.0` inner type must exist under the
        // qualified `<module>.__newtype_inner_<name>` key: the bare
        // `__newtype_inner_<name>` written by the simple-slot load may
        // describe the OTHER module's same-named type — or not exist
        // at all when the simple slot holds a same-named RECORD (the
        // live case: `core.shell.resources.Fd` record vs
        // `core.sys.io_engine.Fd` newtype — the record wins the
        // sorted-walk simple slot, so `Fd(0)` failed `not a function`
        // for every mounted io_engine consumer).  Consumers probe via
        // `lookup_type_mount_scoped(name, "__newtype_inner_")`.
        if desc.is_transparent_wrapper
            && let crate::core_metadata::TypeDescriptorKind::Record { fields } = &desc.kind
            && let Some(first_field) = fields.first()
            && !first_field.ty.is_empty()
        {
            let inner_ty = crate::infer::helpers::parse_descriptor_type_string(
                first_field.ty.as_str(),
            );
            for base_key in [&owning_key, &direct_key] {
                let Some((owner, item)) = base_key.rsplit_once('.') else {
                    continue;
                };
                let inner_key: Text =
                    format!("{owner}.__newtype_inner_{item}").into();
                if self.ctx.lookup_type(inner_key.as_str()).is_none() {
                    self.ctx.define_type(inner_key, inner_ty.clone());
                }
            }
        }
        Ok(Some((ty, owning_key)))
    }

    fn protocol_methods_from_metadata(
        descriptor: &crate::core_metadata::ProtocolDescriptor,
    ) -> verum_common::Map<Text, crate::protocol::ProtocolMethod> {
        let mut methods = verum_common::Map::new();
        for (signatures, has_default) in [
            (&descriptor.required_methods, false),
            (&descriptor.default_methods, true),
        ] {
            for signature in signatures {
                // ProtocolMethod stores call arguments. The ABI can include the receiver in slot zero.
                let values = &signature.params.as_slice()[usize::from(signature.stores_receiver())..];
                let params = values.iter()
                    .map(|param| parse_descriptor_type_string(&param.ty))
                    .collect();
                let result = parse_descriptor_type_string(&signature.return_type);
                let method = crate::protocol::ProtocolMethod::from_metadata(
                    signature, Type::function(params, result), has_default,
                );
                methods.insert(signature.name.clone(), method);
            }
        }
        methods
    }

    /// Register the body of a single stdlib protocol from
    /// `metadata.protocols[name]` into `protocol_checker`.  Idempotent
    /// (no-op if `protocol_checker.get_protocol(name)` already returns
    /// `Some`).  Mirror of the eager loop in
    /// `load_stdlib_from_metadata` lines ~2178-2275, gated to a
    /// single name for the lazy path.
    pub(super) fn register_stdlib_protocol_for_name(
        &mut self,
        name: &Text,
        metadata: &crate::core_metadata_index::CoreMetadataIndex,
    ) {
        use crate::protocol::Protocol;
        if let Some(source) = metadata.type_for_replay(name.as_str())
            && source.descriptor().source_declaration.is_some()
        {
            self.register_metadata_source_type(name, source);
            return;
        }
        let protocol_desc = match metadata.get_protocol(name.as_str()) {
            Some(d) => d,
            None => return,
        };

        // Conservative MERGE policy with `register_standard_protocols`
        // hardcoded baseline (in `crates/verum_types/src/protocol.rs:1973+`):
        //
        //  * If the existing protocol has ≥2 methods, it's a
        //    well-formed hardcoded entry (Eq/Ord/Show/PartialOrd/etc
        //    all seed multiple methods with hand-curated TypeVar
        //    shapes that round-trip correctly through the unifier).
        //    OVERWRITING those with VBCA-derived signatures breaks
        //    operator-protocol unification (Layer E gap: TypeRef::Generic
        //    method-local param ids render as concrete TypeIds via
        //    fallback to PTR / well-known-type-name — so e.g. PartialOrd's
        //    `lt(T, T) -> Bool` gets stomped by `lt(Heap<_,_>, Heap<_,_>)
        //    -> Bool`).  Skip in this case — keep the hardcoded entry.
        //  * If the existing protocol has 0 or 1 methods, it's a
        //    stub (e.g. Iterator hardcoded with only `next`).  Layer D
        //    populates the missing 73 default-method signatures.
        //    SUPPLEMENT in this case — preserve the hardcoded
        //    protocol's `associated_types` + `associated_consts`
        //    (the stub seeds `Iterator::Item`, etc.) but replace the
        //    methods table with the VBCA-derived 74 entries.
        //
        // This split is the cleanest co-existence with the legacy
        // hardcoded path until `register_standard_protocols` is
        // removed in favour of pure metadata-driven registration
        // (separate refactor; AGENTS.md "no stdlib knowledge in
        // compiler" rule).
        let (existing_assoc_types, existing_assoc_consts, existing_method_count) = {
            let pc = self.protocol_checker.read();
            match pc.get_protocol(name) {
                Maybe::Some(p) => (
                    p.associated_types.clone(),
                    p.associated_consts.clone(),
                    p.methods.len(),
                ),
                Maybe::None => (verum_common::Map::new(), verum_common::Map::new(), 0),
            }
        };
        // Skip when the hardcoded baseline is well-formed (≥2 methods), OR when
        // the VBCA metadata carries NO method signatures to contribute yet the
        // existing protocol (hardcoded stub / coercion marker) already has some
        // — never ERASE real methods with an empty metadata entry. From/Default
        // arrive with 1 real method (Default's hardcoded `default`; From's
        // coercion-marker path) but `desc.required_methods + default_methods`=0,
        // so this loader was silently emptying them, leaving the impl loader
        // (`register_stdlib_impls_for_target`) to copy 0 methods onto every
        // From/Default impl and making static `From`/`Default` dispatch on a
        // concrete receiver unresolvable (T0402 L4).
        let desc_total =
            protocol_desc.required_methods.len() + protocol_desc.default_methods.len();
        if existing_method_count >= 2 || (desc_total == 0 && existing_method_count > 0) {
            return;
        }

        let methods = Self::protocol_methods_from_metadata(protocol_desc);
        let (constraints, super_protocols) =
            Self::metadata_protocol_telescope_and_supers(protocol_desc);

        let protocol = Protocol {
            source_parameters: None,
            constraints,
            name: name.clone(),
            kind: crate::protocol::ProtocolKind::Constraint,
            type_params: protocol_desc
                .generic_params
                .iter()
                .map(|g| crate::protocol::TypeParam {
                    name: g.name.clone(),
                    bounds: g
                        .bounds
                        .iter()
                        .map(|b| Self::parse_metadata_protocol_bound(b, &Map::new(), None))
                        .collect(),
                    default: g.default.as_ref().map(|d| Type::Named {
                        path: Self::text_to_path(d),
                        args: List::new(),
                    }),
                })
                .collect(),
            methods,
            associated_types: {
                // Metadata-carried bounds win over the registry's
                // existing entry: the registry's came from an earlier
                // load of the same descriptor, so they cannot be
                // richer, and a hardcoded stub must not out-rank the
                // declaration (T1074).
                let mut merged = existing_assoc_types;
                for (k, v) in Self::assoc_types_from_metadata(protocol_desc).into_iter() {
                    merged.insert(k, v);
                }
                merged
            },
            associated_consts: existing_assoc_consts,
            super_protocols,
            specialization_info: Maybe::None,
            defining_crate: Maybe::None,
            span: Span::default(),
        };
        self.unifier.register_protocol_name(protocol.name.as_str());
        let _ = self.protocol_checker.write().register_protocol(protocol);
    }

    /// Build a declaration-owned `ProtocolConstraints::Declared` telescope and
    /// instantiated superprotocol bounds (preserving generic arguments) from an
    /// archived `ProtocolDescriptor` (`T2586`).
    fn metadata_protocol_telescope_and_supers(
        protocol_desc: &crate::core_metadata::ProtocolDescriptor,
    ) -> (
        crate::protocol::ProtocolConstraints,
        List<crate::protocol::ProtocolBound>,
    ) {
        let self_var = TypeVar::fresh();
        let mut param_map: Map<Text, Type> = Map::new();
        let mut parameters: List<crate::context::GenericBinder> = List::new();
        let mut defaults: List<Maybe<Type>> = List::new();
        let mut parameter_bounds: List<crate::protocol::WhereClause> = List::new();

        for g in protocol_desc.generic_params.iter() {
            let tv = TypeVar::fresh();
            param_map.insert(g.name.clone(), Type::Var(tv));
            parameters.push(crate::context::GenericBinder::Type(tv));
        }
        for g in protocol_desc.generic_params.iter() {
            defaults.push(g.default.as_ref().map(|d| {
                Self::parse_metadata_type_arg(d.as_str(), &param_map, Some(self_var))
            }));
            if !g.bounds.is_empty()
                && let Some(param_ty) = param_map.get(&g.name)
            {
                let bounds: List<crate::protocol::ProtocolBound> = g
                    .bounds
                    .iter()
                    .map(|b| Self::parse_metadata_protocol_bound(b, &param_map, Some(self_var)))
                    .collect();
                parameter_bounds.push(crate::protocol::WhereClause {
                    ty: param_ty.clone(),
                    bounds,
                });
            }
        }
        let super_protocols: List<crate::protocol::ProtocolBound> = protocol_desc
            .super_protocols
            .iter()
            .map(|sp| Self::parse_metadata_protocol_bound(sp, &param_map, Some(self_var)))
            .collect();
        let constraints = crate::protocol::ProtocolConstraints::Declared {
            self_type: self_var,
            parameters,
            defaults,
            parameter_bounds,
            callable_bounds: List::new(),
        };
        (constraints, super_protocols)
    }

    fn parse_metadata_protocol_bound(
        raw: &Text,
        param_map: &Map<Text, Type>,
        self_var: Option<TypeVar>,
    ) -> crate::protocol::ProtocolBound {
        let trimmed = raw.as_str().trim();
        let (is_negative, body) = match trimmed.strip_prefix('!') {
            Some(rest) => (true, rest.trim()),
            None => (false, trimmed),
        };
        if let Some(open) = body.find('<')
            && body.ends_with('>')
        {
            let head = body[..open].trim();
            let inner = &body[open + 1..body.len() - 1];
            let mut args = List::new();
            let mut associated_types = Map::new();
            let mut depth = 0usize;
            let mut start = 0usize;
            let push_part = |part: &str,
                             args: &mut List<Type>,
                             assoc: &mut Map<Text, Type>| {
                let p = part.trim();
                if p.is_empty() {
                    return;
                }
                if let Some((lhs, rhs)) = p.split_once('=')
                    && !lhs.contains('<')
                    && !lhs.contains('(')
                {
                    assoc.insert(
                        Text::from(lhs.trim()),
                        Self::parse_metadata_type_arg(rhs.trim(), param_map, self_var),
                    );
                } else {
                    args.push(Self::parse_metadata_type_arg(p, param_map, self_var));
                }
            };
            for (idx, ch) in inner.char_indices() {
                match ch {
                    '<' | '(' | '[' => depth += 1,
                    '>' | ')' | ']' => depth = depth.saturating_sub(1),
                    ',' if depth == 0 => {
                        push_part(&inner[start..idx], &mut args, &mut associated_types);
                        start = idx + 1;
                    }
                    _ => {}
                }
            }
            push_part(&inner[start..], &mut args, &mut associated_types);
            crate::protocol::ProtocolBound {
                associated_types,
                protocol: Self::text_to_path(&Text::from(head)),
                args,
                is_negative,
            }
        } else {
            crate::protocol::ProtocolBound {
                associated_types: Map::new(),
                protocol: Self::text_to_path(&Text::from(body)),
                args: List::new(),
                is_negative,
            }
        }
    }

    fn parse_metadata_type_arg(
        raw: &str,
        param_map: &Map<Text, Type>,
        self_var: Option<TypeVar>,
    ) -> Type {
        let trimmed = raw.trim();
        if trimmed == "Self"
            && let Some(sv) = self_var
        {
            return Type::Var(sv);
        }
        if let Some(ty) = param_map.get(&Text::from(trimmed)) {
            return ty.clone();
        }
        match trimmed {
            "Int" => Type::Int,
            "Float" => Type::Float,
            "Bool" => Type::Bool,
            "Char" => Type::Char,
            "Text" => Type::Text,
            "Unit" | "()" => Type::Unit,
            _ => {
                if let Some(open) = trimmed.find('<')
                    && trimmed.ends_with('>')
                {
                    let head = trimmed[..open].trim();
                    let inner = &trimmed[open + 1..trimmed.len() - 1];
                    let mut args = List::new();
                    let mut depth = 0usize;
                    let mut start = 0usize;
                    for (idx, ch) in inner.char_indices() {
                        match ch {
                            '<' | '(' | '[' => depth += 1,
                            '>' | ')' | ']' => depth = depth.saturating_sub(1),
                            ',' if depth == 0 => {
                                let part = inner[start..idx].trim();
                                if !part.is_empty() {
                                    args.push(Self::parse_metadata_type_arg(
                                        part, param_map, self_var,
                                    ));
                                }
                                start = idx + 1;
                            }
                            _ => {}
                        }
                    }
                    let tail = inner[start..].trim();
                    if !tail.is_empty() {
                        args.push(Self::parse_metadata_type_arg(tail, param_map, self_var));
                    }
                    Type::Named {
                        path: Self::text_to_path(&Text::from(head)),
                        args,
                    }
                } else {
                    Type::Named {
                        path: Self::text_to_path(&Text::from(trimmed)),
                        args: List::new(),
                    }
                }
            }
        }
    }

    /// Register every protocol implementation in
    /// `metadata.implementations` that targets `type_name`.  Returns
    /// the set of protocol names referenced by these impls so the
    /// caller can push them onto the pending queue (so the protocol's
    /// own type-definition + body load before any subsequent
    /// dispatch tries to resolve a default method on the impl).
    /// Mirror of the eager loop in `load_stdlib_from_metadata` lines
    /// ~2278-2320, gated to a single target.
    /// SINGLE authority for turning an [`ImplementationDescriptor`]'s
    /// carried protocol type-args (source-rendered text, VBC v2.7
    /// `protocol_args_text` carry) into unification-ready `Type`s.
    /// Both stdlib impl loaders (the EAGER `load_stdlib_from_metadata`
    /// loop and the LAZY `register_stdlib_impls_for_target`) MUST go
    /// through this fn — a diverging literal in one path is exactly
    /// how the eager loader shipped `protocol_args: List::new()` and
    /// `FromResidual<Maybe<Never>> for Result` became unfindable
    /// (#47 tail, E0203 on `m?` in a Result fn).
    fn parse_impl_protocol_args(
        impl_desc: &crate::core_metadata::ImplementationDescriptor,
    ) -> verum_common::List<Type> {
        impl_desc
            .protocol_args
            .iter()
            .map(|s| crate::infer::helpers::parse_descriptor_type_string(s.as_str()))
            .collect()
    }

    /// Resolve the carried target through the metadata declaration table, not
    /// by stripping a qualified name. The archive's old target spelling is a
    /// supported alias of this exact declaration; its declaring owner is the
    /// identity used by reconstructed nominal receivers.
    fn metadata_impl_target_keys(
        target: &Text,
        metadata: &crate::core_metadata_index::CoreMetadataIndex,
    ) -> List<Text> {
        let mut keys = List::from_iter([target.clone()]);
        if let Some(owner) = metadata.nominal_declaring_key_for(target.as_str()) {
            if owner != *target {
                keys.push(owner);
            }
        }
        keys
    }

    fn register_metadata_impl(
        &mut self,
        implementation: crate::protocol::ProtocolImpl,
        target: &Text,
        metadata: &crate::core_metadata_index::CoreMetadataIndex,
        position: Option<usize>,
    ) {
        let keys: List<_> = Self::metadata_impl_target_keys(target, metadata)
            .into_iter()
            .filter(|key| {
                !position
                    .and_then(|position| self.metadata_impl_receipts.get(&position))
                    .is_some_and(|registered| registered.contains(key))
            })
            .collect();
        let Some((last, initial)) = keys.split_last() else {
            return;
        };
        let mut register = |mut current: crate::protocol::ProtocolImpl, key: &Text| {
            if let Type::Named { path, .. } = &mut current.for_type {
                *path = Self::text_to_path(key);
            }
            let accepted = self.protocol_checker.write().register_impl(current).is_ok();
            if accepted && let Some(position) = position {
                self.metadata_impl_receipts
                    .entry(position)
                    .or_default()
                    .insert(key.clone());
            }
        };
        for key in initial {
            register(implementation.clone(), key);
        }
        // The final registration consumes the value, even for a single owner.
        register(implementation, last);
    }

    /// Replay the implementation's actual lexical telescope through ordinary
    /// declaration checking. Runtime descriptor strings cannot substitute for it.
    fn register_metadata_source_impl(
        &mut self,
        descriptor: &crate::core_metadata::ImplementationDescriptor,
        metadata: &crate::core_metadata_index::CoreMetadataIndex,
    ) -> Result<()> {
        let source = descriptor.source_implementation.as_ref()
            .ok_or_else(|| TypeError::Other("missing source implementation".into()))?;
        let declaration = source.declaration_arc().map_err(TypeError::Other)?;
        let protocol = metadata.nominal_declaring_key_for(descriptor.protocol.as_str())
            .or_else(|| metadata.get_protocol(descriptor.protocol.as_str()).map(|protocol| {
                let owner = protocol.origin_module_path.as_ref().filter(|owner| !owner.is_empty())
                    .unwrap_or(&protocol.module_path);
                verum_common::qualified_name::qualify_module_name(owner, &protocol.name).into()
            }))
            .ok_or_else(|| TypeError::Other("source implementation has no declared protocol owner".into()))?;
        use super::decls::ImplementationReceiver;
        let target;
        let receiver = if let Some((slot, name)) = source.blanket_receiver() {
            if name != descriptor.target_type.as_str() {
                return Err(TypeError::Other("open implementation target differs from its declaration".into()));
            }
            ImplementationReceiver::Parameter(slot)
        } else if let Some((slot, mutable, name)) = source.borrowed_receiver() {
            // The retained declaration is the only evidence for a template.
            // No executable slots or independent bounds may be smuggled in.
            if name != descriptor.target_type.as_str()
                || !descriptor.methods.is_empty()
                || !descriptor.associated_types.is_empty()
                || !descriptor.generic_params.is_empty()
                || !descriptor.where_clause.is_empty()
                || !descriptor.protocol_args.is_empty()
            {
                return Err(TypeError::Other("borrowed implementation differs from its declaration".into()));
            }
            ImplementationReceiver::BorrowedParameter { slot, mutable }
        } else {
            let descriptor = metadata.get_type(descriptor.target_type.as_str())
                .ok_or_else(|| TypeError::Other("source implementation has no declared target owner".into()))?;
            self.register_metadata_resource_discipline(descriptor);
            self.register_metadata_type_authority(descriptor);
            target = Self::metadata_implementation_target(descriptor);
            ImplementationReceiver::Attached(&target)
        };
        self.with_metadata_implementation_source(source, |checker|
            checker.register_owned_impl_block(&declaration, &protocol, receiver))
    }

    /// Check declaration-bearing implementations through the same lazy admission
    /// path used by compiler, LSP and Studio consumers. Publication must not
    /// attach a valid declaration to a different runtime owner.
    pub fn validate_source_implementation_metadata(
        metadata: std::sync::Arc<crate::core_metadata::CoreMetadata>,
    ) -> Result<()> {
        // Publication validates the declarations the archive actually carries.
        // The consuming project's feature policy is applied separately when
        // its checker loads those declarations. Neither policy proves a
        // receiver identity, an implementation bound or a family domain.
        let mut checker = Self::with_minimal_context();
        checker.set_universe_poly_enabled(true);
        checker.set_generic_associated_types_enabled(true);
        checker.set_core_metadata(metadata.clone());
        if let Some(error) = checker.take_deferred_errors().into_iter().next() { return Err(error); }
        checker.register_primitives();
        // Each declaration is admitted from its own declaring module, so a
        // private target and its implementations resolve exactly as they did
        // in their source, while remaining unnameable everywhere else.
        let declaring_module = |descriptor: &crate::core_metadata::TypeDescriptor| -> Text {
            descriptor
                .origin_module_path
                .as_ref()
                .filter(|owner| !owner.is_empty())
                .unwrap_or(&descriptor.module_path)
                .clone()
        };
        let ambient_module = checker.current_module_path.clone();
        for owner in metadata.inherent_implementations.keys() {
            let descriptor = Self::metadata_type_with_declaring_key(&metadata, owner)
                .ok_or_else(|| TypeError::Other("inherent implementation has no target declaration".into()))?;
            let module = declaring_module(descriptor);
            checker.current_module_path = if module.is_empty() { ambient_module.clone() } else { module };
            checker.ensure_stdlib_type_loaded_transitive(owner);
            if let Some(error) = checker.take_deferred_errors().into_iter().next() {
                return Err(error);
            }
            checker.register_metadata_inherent_sources(owner, descriptor)?;
        }
        checker.current_module_path = ambient_module.clone();
        if let Some(error) = checker.take_deferred_errors().into_iter().next() { return Err(error); }
        for (position, implementation) in metadata.implementations.iter().enumerate() {
            if implementation.source_implementation.is_none() { continue; }
            checker.current_module_path = Self::metadata_type_with_declaring_key(&metadata, implementation.attachment_owner())
                .map(declaring_module)
                .filter(|module| !module.is_empty())
                .unwrap_or_else(|| ambient_module.clone());
            checker.register_stdlib_impls_for_target(implementation.attachment_owner());
            if let Some(error) = checker.take_deferred_errors().into_iter().next() {
                return Err(error);
            }
            if let Some(diagnostic) = checker.diagnostics().iter().find(|diagnostic| diagnostic.is_error()) {
                return Err(TypeError::Other(format!("{diagnostic:?}").into()));
            }
            let complete = checker.metadata_impl_receipts.get(&position).is_some_and(|registered| {
                let idx = checker.core_metadata.as_ref().expect("installed metadata");
                Self::metadata_impl_target_keys(implementation.attachment_owner(), idx)
                    .iter().all(|key| registered.contains(key))
            });
            if !complete {
                return Err(TypeError::Other("source implementation has no completed owner admission".into()));
            }
        }
        Ok(())
    }

    fn require_legacy_monomorphic_implementation(
        descriptor: &crate::core_metadata::ImplementationDescriptor,
        metadata: &crate::core_metadata_index::CoreMetadataIndex,
    ) -> Result<()> {
        if metadata.version() >= crate::core_metadata::CORE_METADATA_VERSION
            || !descriptor.generic_params.is_empty()
            || metadata.get_type(descriptor.target_type.as_str())
                .is_some_and(|target| !target.generic_params.is_empty())
        {
            return Err(TypeError::Other(
                "implementation lacks its declaration-owned source telescope; rebuild the metadata archive".into(),
            ));
        }
        Ok(())
    }

    fn metadata_impl_owner(
        name: &Text,
        metadata: &crate::core_metadata_index::CoreMetadataIndex,
    ) -> Text {
        metadata.nominal_declaring_key_for(name.as_str())
            .unwrap_or_else(|| name.clone())
    }

    pub(super) fn register_stdlib_impls_for_target(&mut self, type_name: &Text) -> Vec<Text> {
        use crate::protocol::ProtocolImpl;
        let mut proto_deps: Vec<Text> = Vec::new();
        // Take both descriptors and index positions from the installed snapshot;
        // accepting an unrelated metadata argument could reuse stale positions.
        let Maybe::Some(metadata) = self.core_metadata.clone() else {
            return proto_deps;
        };
        let requested_owner = Self::metadata_impl_owner(type_name, &metadata);
        let candidates: Vec<(usize, &crate::core_metadata::ImplementationDescriptor)> =
            if let Some(in_mem) = metadata.as_in_memory() {
                if self.metadata_impls_by_owner.is_none() {
                    let index = crate::metadata_snapshot::implementation_index(
                        in_mem,
                        self.analysis_control.as_ref(),
                        &mut self.metrics.metadata_impl_index_entries,
                    );
                    let Ok(index) = index else { return proto_deps; };
                    self.metadata_impls_by_owner = Some(std::sync::Arc::new(index));
                }
                let index = self.metadata_impls_by_owner.as_ref().expect("completed metadata index");
                index
                    .get(&requested_owner)
                    .map(|positions| {
                        positions
                            .iter()
                            .map(|&pos| (pos, &in_mem.implementations[pos]))
                            .collect()
                    })
                    .unwrap_or_default()
            } else {
                let raw = match metadata.implementations_for_owner(requested_owner.as_str()) {
                    Ok(candidates) => candidates,
                    Err(error) => {
                        self.deferred_soundness_errors.push(TypeError::OtherWithCode {
                            code: "E405".into(),
                            msg: format!(
                                "cannot load implementations for `{requested_owner}` from the standard library: {error}. Rebuild the metadata archive."
                            ).into(),
                        });
                        return proto_deps;
                    }
                };
                let mut seen = Set::with_capacity(raw.len());
                raw.into_iter().filter(|(_, imp)| seen.insert(*imp)).collect()
            };
        // The active outer walk owns this bucket's declaration order. A source
        // header may resolve its own target again; do not publish later siblings
        // ahead of the declaration currently being admitted.
        if candidates.iter().any(|(position, _)| self.metadata_source_impl_loading.contains(position)) {
            return proto_deps;
        }
        // Eager loading and bound resolution can enter here outside a member
        // drain. Resolving a header then loads its own nominal receiver. A
        // method returning Next<Self> may require a sibling implementation,
        // which cannot be selected until the ordered walk below has finished.
        // Share the lazy queue so each signature keeps its declaring scope.
        let owns_queue = !candidates.is_empty()
            && self.source_type_registration.depth == 0
            && self.source_type_registration.metadata_members.is_none();
        if owns_queue {
            self.source_type_registration.metadata_members = Some(Default::default());
        }
        let errors = self.deferred_soundness_errors.len();
        for (position, impl_desc) in candidates {
            if self.check_analysis_control().is_err() {
                if owns_queue {
                    self.source_type_registration.metadata_members = None;
                }
                return proto_deps;
            }
            self.metrics.metadata_impl_candidates += 1;
            if impl_desc.protocol.as_str().is_empty() {
                continue;
            }
            if impl_desc.source_implementation.is_some()
                && !self.metadata_source_impl_loading.insert(position) { continue; }
            // Make sure the protocol body is registered so we can
            // pull its method-signature map.  Idempotent — a no-op
            // when this protocol was already loaded earlier.
            self.register_stdlib_protocol_for_name(&impl_desc.protocol, &metadata);

            // Reuse only successful admissions of this exact installed descriptor.
            // A protocol/target lookup is insufficient: it drops constraints and
            // associated assignments, and its argless receiver misses generics.
            if self.metadata_impl_receipts.get(&position).is_some_and(
                |registered| {
                    Self::metadata_impl_target_keys(impl_desc.attachment_owner(), &metadata)
                        .iter()
                        .all(|key| registered.contains(key))
                },
            ) {
                self.metadata_source_impl_loading.remove(&position);
                proto_deps.push(impl_desc.protocol.clone());
                continue;
            }

            if impl_desc.source_implementation.is_some() {
                if self.source_type_registration.depth != 0
                    && let Some(protocol_key) = metadata.nominal_declaring_key_for(impl_desc.protocol.as_str())
                    && self.types_being_registered.contains(&protocol_key)
                {
                    self.metadata_source_impl_loading.remove(&position);
                    continue;
                }
                let result = self.register_metadata_source_impl(impl_desc, &metadata);
                self.metadata_source_impl_loading.remove(&position);
                match result {
                    Ok(()) => {
                        self.metadata_impl_receipts.entry(position).or_default().extend(
                            Self::metadata_impl_target_keys(impl_desc.attachment_owner(), &metadata));
                        proto_deps.push(impl_desc.protocol.clone());
                    }
                    Err(error) => self.deferred_soundness_errors.push(error),
                }
                continue;
            }

            // Pillar-3 increment 1 (ARRAY-ITER-CONCRETIZE-1) — parse
            // the carried associated-type bindings STRUCTURALLY and
            // register the impl's `for_type` WITH positional generic
            // args.  The archive renders bindings against the parent
            // type's `type_params` order (`type Item = &T;` on
            // `implement<T> Iterator for SliceIter<T>` →
            // `"&__generic_0"`), so parsing the synthesized target
            // args `__generic_0..k` and the binding values under ONE
            // interning scope links them: `for_type =
            // SliceIter<Var_a>` and `Item = &Var_a` share `Var_a`,
            // and the protocol-checker's `build_type_substitution`
            // then binds `Var_a := Rec` from the RECEIVER's args when
            // resolving `::Item<SliceIter<Rec>>` — exactly the
            // AST-driven impl-registration shape (`Generic{ListIter,
            // [Var]}` cross-matching arm).  Pre-carry this path built
            // `Named{path: "&T"}` garbage from `text_to_path` and an
            // ARGLESS for_type, so `try_find_associated_type` never
            // resolved an archive-loaded iterator's Item and closure
            // params stayed `Item<_>` (E103).
            if let Err(error) = Self::require_legacy_monomorphic_implementation(impl_desc, &metadata) {
                self.deferred_soundness_errors.push(error);
                continue;
            }
            let assoc_arg_count = metadata
                .get_type(impl_desc.target_type.as_str())
                .map(|td| td.generic_params.len())
                .unwrap_or(0);
            let ((for_type_registered, associated_types), _assoc_scope): (
                (Type, verum_common::Map<Text, Type>),
                _,
            ) = crate::infer::helpers::with_generic_var_scope_capture(|| {
                let args: List<Type> = (0..assoc_arg_count)
                    .map(|i| {
                        crate::infer::helpers::parse_descriptor_type_string(&format!(
                            "__generic_{}",
                            i
                        ))
                    })
                    .collect();
                let for_type = Type::Named {
                    path: Self::text_to_path(&impl_desc.target_type),
                    args,
                };
                let assoc: verum_common::Map<Text, Type> = impl_desc
                    .associated_types
                    .iter()
                    .map(|(name, type_text)| {
                        (
                            name.clone(),
                            crate::infer::helpers::parse_descriptor_type_string(
                                type_text.as_str(),
                            ),
                        )
                    })
                    .collect();
                (for_type, assoc)
            });

            let methods: verum_common::Map<Text, Type> = {
                let pc = self.protocol_checker.read();
                if let Maybe::Some(protocol) = pc.get_protocol(&impl_desc.protocol) {
                    protocol
                        .methods
                        .iter()
                        .map(|(name, method)| (name.clone(), method.ty.clone()))
                        .collect()
                } else {
                    verum_common::Map::new()
                }
            };

            // Task #23 — parse precompile-captured protocol-arg
            // text-renders into `Type`s so that
            // `ProtocolChecker::can_convert_residual` (and every
            // other arg-aware impl probe) sees the actual
            // protocol-argument shape instead of an empty list.
            //
            // The text comes from
            // `precompile::scan_implementation_protocol_args`, which
            // ran `pretty::format_type` over each
            // `ImplKind::Protocol.protocol_args` entry.  Re-parse
            // through the structural reader so the result is a
            // `Type` that round-trips through unification.
            let protocol_args: List<Type> = Self::parse_impl_protocol_args(impl_desc);

            let protocol_impl = ProtocolImpl {
                parameters: verum_common::List::new(),
                protocol: Self::text_to_path(&impl_desc.protocol),
                protocol_args,
                // Args-ful shape (see the carry comment above) — the
                // argless targets above serve only the
                // idempotence probe; `get_implementations`' base-key
                // fallback matches both shapes.
                for_type: for_type_registered,
                where_clauses: List::new(),
                methods,
                associated_types: associated_types.into_iter().map(|(name, ty)| (name, crate::protocol::AssociatedTypeAssignment::ordinary(ty))).collect(),
                associated_consts: verum_common::Map::new(),
                specialization: Maybe::None,
                impl_crate: Maybe::None,
                span: Span::default(),
                type_param_fn_bounds: verum_common::Map::new(),
            };
            // Its OWN variable, not `VERUM_TRACE_ASSOC`: this fires once
            // per archived impl — 36111 times on a two-function program —
            // and would swamp any trace it shared a gate with.
            //
            // What it measured, and it is the reason the gap above is a
            // bake gap rather than a load gap: every `MappedIter` impl
            // arrives with `params=0`. The archive carries NO generic
            // parameter list for implementations, so the bound
            // `F: fn(I.Item) -> B` that `type_param_fn_bounds` would be
            // built from is not merely unread — it is not there (T0997).
            if crate::env_flag_set!("VERUM_TRACE_IMPLLOAD") {
                eprintln!(
                    "[impl-load] for={} proto={} params={} bounds={:?}",
                    impl_desc.target_type,
                    impl_desc.protocol,
                    impl_desc.generic_params.len(),
                    impl_desc
                        .generic_params
                        .iter()
                        .map(|gp| format!("{}:{:?}", gp.name, gp.bounds))
                        .collect::<Vec<_>>()
                );
            }
            self.register_metadata_impl(
                protocol_impl,
                &impl_desc.target_type,
                &metadata,
                Some(position),
            );
            proto_deps.push(impl_desc.protocol.clone());
        }
        if owns_queue {
            let mut admitted_owners = Set::new();
            if self.deferred_soundness_errors.len() == errors {
                admitted_owners.insert(requested_owner);
            }
            self.drain_metadata_members(&metadata, &mut proto_deps, admitted_owners);
        }
        proto_deps
    }

    /// Walk a parsed Type and push every named-type reference
    /// (Type::Named, Type::Generic.name, Type::Reference.inner …)
    /// into the lazy-loader's pending set.  Ensures that methods
    /// whose signatures reference stdlib type aliases (e.g.
    /// `fs_metadata(p: &Path) -> IoResult<Metadata>`) trigger
    /// loading of IoResult, Metadata, and Path so their alias
    /// targets and inductive-constructor registrations are
    /// available when the user code matches against them.
    /// On-demand stdlib type loader for method-dispatch sites.
    ///
    /// The pre-pass (`register_stdlib_types_for_module`) doesn't
    /// recurse into function bodies — `collect_named_types_from_function_body`
    /// is intentionally a no-op for performance.  Body-local
    /// pattern matches that bind variables of stdlib types (e.g.
    /// `match fs_metadata(p) { Ok(m) => m.len() }`) therefore reach
    /// method dispatch with the receiver type's `inherent_methods`
    /// bucket empty.  This helper closes that gap by walking every
    /// type name reachable from `recv_ty` and lazy-loading each
    /// through the same machinery the pre-pass uses.
    ///
    /// Idempotent — short-circuits at every layer:
    ///  * `ensure_stdlib_type_loaded` skips if `ctx.type_defs`
    ///    already has the type.
    ///  * `register_inherent_methods_from_metadata` skips method
    ///    names already populated in the bucket.
    pub fn lazy_load_receiver_methods(&mut self, recv_ty: &Type) {
        if self.core_metadata.is_none() {
            return;
        }
        let mut names: Vec<Text> = Vec::new();
        Self::push_referenced_type_names(recv_ty, &mut names);
        // The component types of a function do not own methods on the function.
        // Load the structural catalogue only for a receiver lookup.
        if let Type::Function { params, .. } = self.unwrap_reference_type(recv_ty) {
            names.push(verum_ast::source_implementation::function_method_catalogue(params.len()));
        }
        if names.is_empty() {
            return;
        }
        let mut pending: Vec<Text> = names;
        let mut already: std::collections::HashSet<Text> =
            std::collections::HashSet::new();
        while let Some(name) = pending.pop() {
            if !already.insert(name.clone()) {
                continue;
            }
            self.ensure_stdlib_type_loaded(&name, &mut pending);
        }
    }

    /// CoreMetadata-driven re-export resolver for free functions.
    ///
    /// Walks `ast`'s public mount declarations looking for a tree
    /// that re-exports `func_name`.  When found, derives the source
    /// module path from the mount's prefix and constructs the
    /// `module_path.func_name` key for `metadata.functions`.  If
    /// metadata holds that key, parse the descriptor's parameter
    /// + return strings into a `Type::Function` and return.
    ///
    /// Stops at the first match — multiple re-export chains
    /// shouldn't produce duplicate keys (the first-wins discipline
    /// in archive_metadata gives at most one qualified key per
    /// concrete (module_path, simple_name) pair).
    pub fn resolve_metadata_reexport_function(
        &mut self,
        metadata: &crate::core_metadata_index::CoreMetadataIndex,
        ast: &verum_ast::Module,
        func_name: &str,
        ast_module_path: &Text,
    ) -> Option<TypeScheme> {
        use verum_ast::ItemKind;
        use verum_ast::decl::{MountTreeKind, Visibility as AstVisibility};
        use verum_ast::ty::PathSegment;
        for item in ast.items.iter() {
            let mount = match &item.kind {
                ItemKind::Mount(m) if m.visibility == AstVisibility::Public => m,
                _ => continue,
            };
            // Two surfaces: `pub mount .X.{name}` (Nested) and
            // `pub mount .X.name` (Path).
            let (matched_prefix_segments, matched) = match &mount.tree.kind {
                MountTreeKind::Nested { prefix, trees } => {
                    let mut found = false;
                    for tree in trees.iter() {
                        if let MountTreeKind::Path(item_path) = &tree.kind {
                            if let Some(PathSegment::Name(id)) = item_path.segments.last() {
                                if id.name.as_str() == func_name {
                                    found = true;
                                    break;
                                }
                            }
                        }
                    }
                    if !found {
                        continue;
                    }
                    let segs: Vec<&str> = prefix
                        .segments
                        .iter()
                        .filter_map(|s| match s {
                            PathSegment::Name(id) => Some(id.name.as_str()),
                            _ => None,
                        })
                        .collect();
                    (segs, true)
                }
                MountTreeKind::Path(path) => {
                    if let Some(PathSegment::Name(id)) = path.segments.last() {
                        if id.name.as_str() != func_name {
                            continue;
                        }
                    } else {
                        continue;
                    }
                    let segs: Vec<&str> = path
                        .segments
                        .iter()
                        .take(path.segments.len() - 1)
                        .filter_map(|s| match s {
                            PathSegment::Name(id) => Some(id.name.as_str()),
                            _ => None,
                        })
                        .collect();
                    (segs, true)
                }
                _ => continue,
            };
            if !matched {
                continue;
            }
            // Build `current_module.prefix.func_name`.  We don't
            // have direct access to the source module's path here,
            // but `self.current_module_path` reflects the unit
            // currently being typechecked — the usual case is the
            // caller passes ast = module_info.ast where module_info
            // is the directly-mounted module, so its path lives in
            // the resolved_module_path the caller already knows.
            // Pass that through current_module_path so this helper
            // can compose the qualified key.
            let module_path = matched_prefix_segments.join(".");
            // Compose candidate qualified keys for the
            // `metadata.functions` lookup.  The function's actual
            // recorded module_path is the SOURCE module — but the
            // function may have been re-exported through any number
            // of intermediate modules, so we have to try multiple
            // assumptions about which module owns the descriptor.
            //
            // Precedence:
            //   1. `<ast_module_path>.<func_name>` — the function
            //      was registered against the re-exporting module
            //      (most common for stdlib's `public module X;` +
            //      `public mount .X.{fn}` pattern, where the VBC
            //      module_path strips the file segment).
            //   2. `<ast_module_path>.<prefix>.<func_name>` — the
            //      function lives in the prefix submodule.
            //   3. `<prefix>.<func_name>` — absolute prefix.
            //   4. `core.<prefix>.<func_name>` — root prefix
            //      where the prefix already starts at `core`.
            let cur = ast_module_path.as_str();
            let mut candidates: Vec<String> = Vec::new();
            if !cur.is_empty() {
                candidates.push(format!("{}.{}", cur, func_name));
                if !module_path.is_empty() {
                    candidates.push(format!("{}.{}.{}", cur, module_path, func_name));
                }
            }
            if !module_path.is_empty() {
                candidates.push(format!("core.{}.{}", module_path, func_name));
                candidates.push(format!("{}.{}", module_path, func_name));
            }
            for key in candidates {
                let key_text: Text = key.into();
                if let Some(fd) = metadata.get_function(key_text.as_str()) {
                    if fd.source_signature.is_some() {
                        return self.scheme_from_function_descriptor(fd, metadata);
                    }
                    // Parse params AND return under ONE CAPTURED generic-var
                    // scope (T0175).  Previously each
                    // `parse_descriptor_type_string` ran WITHOUT a shared
                    // scope, so a `__generic_N` in a param and the SAME
                    // `__generic_N` in the return minted DISTINCT fresh
                    // TypeVars (param `T` != return `T`); and the bare `Type`
                    // returned here was `mono`-wrapped at the caller, giving a
                    // scheme with ZERO quantified vars — the "expects 0
                    // explicit type arguments" face — whose free vars then
                    // leaked (mono-free-var poison) across call sites.
                    let declared_names: std::collections::HashSet<String> = fd
                        .impl_generic_names
                        .iter()
                        .map(|n| n.as_str().to_string())
                        .chain(
                            fd.generic_params
                                .iter()
                                .map(|gp| gp.name.as_str().to_string()),
                        )
                        .collect();
                    let ((params, return_ty, hof_reconnect), scope_vars): (
                        (List<Type>, Type, Vec<(Text, Type)>),
                        _,
                    ) = crate::infer::helpers::with_declared_generic_names(
                        declared_names.clone(),
                        || {
                            crate::infer::helpers::with_generic_var_scope_capture(|| {
                                // HOF reconnection (T0702): see the twin in
                                // env.rs `metadata_fn_scheme` — the declared
                                // name of a fn-bounded generic param survives
                                // only in the v2.10 `declared_ty` carry; a
                                // return naming it (`-> FromFn<F>`) otherwise
                                // keeps a forever-free var.
                                let mut hof_reconnect: Vec<(Text, Type)> =
                                    Vec::new();
                                let params: List<Type> = fd
                                    .params
                                    .iter()
                                    .map(|p| {
                                        let t = super::helpers::parse_function_descriptor_type(
                                            p.ty.as_str(), fd, metadata,
                                        );
                                        if !p.declared_ty.is_empty()
                                            && fd
                                                .generic_params
                                                .iter()
                                                .any(|gp| gp.name == p.declared_ty)
                                        {
                                            hof_reconnect.push((
                                                p.declared_ty.clone(),
                                                t.clone(),
                                            ));
                                        }
                                        t
                                    })
                                    .collect();
                                let return_ty =
                                    super::helpers::parse_function_descriptor_type(fd.return_type.as_str(), fd, metadata);
                                (params, return_ty, hof_reconnect)
                            })
                        },
                    );
                    let return_ty = {
                        let mut ret = return_ty;
                        if !hof_reconnect.is_empty() {
                            let mut subst = crate::ty::Substitution::new();
                            for (gname, structural) in &hof_reconnect {
                                let tv_opt = scope_vars
                                    .get(gname.as_str())
                                    .copied()
                                    .or_else(|| {
                                        fd.generic_params
                                            .iter()
                                            .rposition(|gp| gp.name == *gname)
                                            .and_then(|i| {
                                                scope_vars
                                                    .get(&format!(
                                                        "__generic_{}",
                                                        i
                                                    ))
                                                    .copied()
                                            })
                                    });
                                if let Some(tv) = tv_opt {
                                    subst.insert(tv, structural.clone());
                                }
                            }
                            if !subst.is_empty() {
                                ret = ret.apply_subst(&subst);
                            }
                        }
                        ret
                    };
                    let fn_ty = Type::function(params, return_ty);
                    // ONE authority (T0175): declared generics quantified in
                    // appearance order, `__opaque_type_N` existentials marked
                    // implicit; the caller inserts THIS scheme (not
                    // `mono(bare)`).
                    let scheme = crate::infer::helpers::build_metadata_function_scheme(
                        fn_ty,
                        &scope_vars,
                        &declared_names,
                    );
                    self.ensure_aliases_in_type_loaded(&scheme.ty);
                    return Some(scheme);
                }
            }
        }
        None
    }

    pub(super) fn push_referenced_type_names(ty: &Type, out: &mut Vec<Text>) {
        match ty {
            // Scalar receivers carry inherent methods under their bare names in metadata.
            Type::Char => out.push(Text::from("Char")),
            Type::Int => out.push(Text::from("Int")),
            Type::Float => out.push(Text::from("Float")),
            Type::Bool => out.push(Text::from("Bool")),
            Type::Named { path, args } => {
                if path.segments.len() > 1 {
                    let mut parts = Vec::with_capacity(path.segments.len());
                    let mut all_names = true;
                    for seg in &path.segments {
                        if let verum_ast::ty::PathSegment::Name(id) = seg {
                            parts.push(id.name.as_str());
                        } else {
                            all_names = false;
                            break;
                        }
                    }
                    if all_names {
                        out.push(Text::from(parts.join(".")));
                    }
                }
                if let Some(seg) = path.segments.last() {
                    if let verum_ast::ty::PathSegment::Name(id) = seg {
                        out.push(Text::from(id.name.as_str()));
                    }
                }
                for a in args.iter() {
                    Self::push_referenced_type_names(a, out);
                }
            }
            Type::Generic { name, args } => {
                out.push(name.clone());
                for a in args.iter() {
                    Self::push_referenced_type_names(a, out);
                }
            }
            Type::Reference { inner, .. }
            | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. } => {
                Self::push_referenced_type_names(inner, out)
            }
            // ARRAY-ITER-CONCRETIZE-1 (a)-leg — structural receivers
            // lazy-load their method-catalogue descriptors.  Codegen
            // now materialises "Slice"/"Array" TypeDescriptors for
            // `implement<T> [T]`-style blocks
            // (`ensure_structural_impl_target_type`), and the method
            // lookup's `get_fallback_type_names` maps Array→Slice —
            // mirror that naming here so `lazy_load_receiver_methods`
            // populates the buckets before the lookup runs.  A name
            // absent from metadata is a no-op in
            // `ensure_stdlib_type_loaded`, so this is inert for
            // metadata that predates the synthesis.
            Type::Array { element, .. } => {
                out.push(Text::from("Array"));
                out.push(Text::from("Slice"));
                Self::push_referenced_type_names(element, out);
            }
            Type::Slice { element } => {
                out.push(Text::from("Slice"));
                Self::push_referenced_type_names(element, out);
            }
            Type::Tuple(elems) => {
                for e in elems.iter() {
                    Self::push_referenced_type_names(e, out);
                }
            }
            Type::Function { params, return_type, .. } => {
                for p in params.iter() {
                    Self::push_referenced_type_names(p, out);
                }
                Self::push_referenced_type_names(return_type, out);
            }
            _ => {}
        }
    }

    /// Lazy counterpart of the AST-driven `import_impl_blocks` pass.
    ///
    /// Walks `type_desc.methods` (populated by
    /// `archive_metadata::register_module_metadata` from VBC
    /// `FunctionDescriptor.parent_type`) and registers each
    /// `(method_name → method_type_scheme)` pair into the checker's
    /// `inherent_methods` table — same structure the AST path
    /// populates.  Without this step calls like
    /// `Text.with_capacity(n)` would fail typecheck even though
    /// the body is in the precompiled VBC archive.
    ///
    /// Idempotent: skips method names already present in
    /// `inherent_methods[name]` so repeated
    /// `ensure_stdlib_type_loaded` calls don't accumulate
    /// duplicates.
    pub(super) fn register_inherent_methods_from_metadata(
        &mut self,
        type_name: &Text,
        type_desc: &crate::core_metadata::TypeDescriptor,
        metadata: &crate::core_metadata_index::CoreMetadataIndex,
    ) -> Vec<Text> {
        let mut referenced: Vec<Text> = Vec::new();
        if type_desc.methods.is_empty() {
            return referenced;
        }
        if let Err(error) = self.register_metadata_inherent_sources(type_name, type_desc) {
            self.deferred_soundness_errors.push(error);
            return referenced;
        }
        let mut methods_guard = self.inherent_methods.write();
        let bucket = methods_guard.entry(type_name.clone()).or_default();
        for method_name in type_desc.methods.iter() {
            if bucket.get(method_name).is_some() {
                continue;
            }
            // Prefer qualified `Type.method` lookup so a simple name
            // shared across multiple types (e.g. `with_capacity` on
            // Text + TextBuilder + List) resolves to the descriptor
            // belonging to THIS type.  Fall back to the bare simple
            // name for free functions / single-type methods.
            let qualified: Text = format!("{}.{}", type_name, method_name).into();
            let fn_desc = match metadata.get_function(qualified.as_str()) {
                Some(d) => d,
                None => match metadata.get_function(method_name.as_str()) {
                    Some(d) => d,
                    None => continue,
                },
            };
            // The implementation header admits every source member with its
            // actual receiver pattern. Reinstalling the first ABI signature
            // here would make that specialization callable on every sibling.
            if fn_desc.source_signature.is_some() {
                continue;
            }
            // An index key does not override the descriptor's declaring
            // parent. Share static selection's owner authority before placing
            // a method into this type's inherent bucket. Legacy descriptors
            // without a resolvable parent retain their existing registration.
            if let Some(owner) = Self::metadata_function_owner(fn_desc, metadata)
                && Self::metadata_declaring_key(owner) != Self::metadata_declaring_key(type_desc)
            {
                continue;
            }
            // Build the function type from the descriptor.
            // `parse_descriptor_type_string` handles primitives,
            // bare names, generic instantiations
            // (`IoResult<Metadata>`), and references (`&Text`)
            // — required because `archive_metadata::type_ref_to_text`
            // serialises VBC TypeRefs as joined strings, and a
            // naive `Type::Named { path: "IoResult<Metadata>" }`
            // would never unify with the call-site
            // `Type::Generic { name: "IoResult", args: [Metadata] }`.
            let to_type = |s: &Text| super::helpers::parse_function_descriptor_type(s, fn_desc, metadata);
            // Skip the `self` receiver parameter when present.  VBC
            // stores method descriptors with the receiver as the
            // first parameter (named `"self"`) but its `type_ref`
            // is a `TypeId::UNIT` sentinel — `type_ref_to_text`
            // renders this as `"Unit"`, which would yield a method
            // signature `fn(Unit, …) -> R`.  Verum dispatches the
            // receiver separately during method resolution; the
            // inherent_methods bucket should hold ONLY the
            // call-site arg types.  Skipping `self` here aligns
            // with how `import_impl_blocks` (the AST-driven path)
            // populates the bucket.
            // Parse params AND return under ONE generic-var scope so a param
            // `F` and a projection `F.Output` in the return share one TypeVar.
            // Capture the scope's placeholder→TypeVar map: the impl-generics
            // carry below matches `__generic_i` placeholders by index.
            // #51: register the descriptor's DECLARED generic names
            // (impl-level + method-level) so carried source-verbatim
            // spellings ("&[T]") intern "T" to the scope TypeVar
            // instead of parsing as Named{T}.
            let declared_names: std::collections::HashSet<String> = fn_desc
                .impl_generic_names
                .iter()
                .map(|n| n.as_str().to_string())
                .chain(
                    fn_desc
                        .generic_params
                        .iter()
                        .map(|gp| gp.name.as_str().to_string()),
                )
                .collect();
            let ((params, return_ty, hof_reconnect, fn_bounds_parsed, declared_receiver), scope_vars): (
                (
                    List<Type>,
                    Type,
                    Vec<(Text, Type)>,
                    Vec<(verum_common::Maybe<u16>, Text, Type)>,
                    Option<Type>,
                ),
                _,
            ) = crate::infer::helpers::with_declared_generic_names(declared_names, || {
                crate::infer::helpers::with_generic_var_scope_capture(|| {
                    // PARAMNAME-CARRY (T0701) pre-seed + alias: every
                    // declared generic gets ONE scope var reachable under
                    // BOTH its source name ("T") and its positional
                    // placeholder ("__generic_0").  Carried verbatim
                    // spellings and legacy TypeRef renders of the SAME
                    // parameter otherwise intern to DISCONNECTED vars —
                    // the receiver bind then constrains one while `Self`
                    // instantiates the other.  `generic_params` is the
                    // FULL pid-ordered list (impl level first) on v2.10+
                    // bakes; `impl_generic_names` covers older bakes.
                    if !Self::seed_metadata_generic_ids(fn_desc) {
                        let mut slot_names: Vec<String> = fn_desc
                            .generic_params
                            .iter()
                            .map(|gp| gp.name.as_str().to_string())
                            .collect();
                        if slot_names.len() < fn_desc.impl_generic_names.len() {
                            slot_names = fn_desc
                                .impl_generic_names
                                .iter()
                                .map(|n| n.as_str().to_string())
                                .collect();
                        }
                        // SHADOW BAND (T0701 variant C): a DUPLICATE name in
                        // the pid-ordered list is a band entry — a method
                        // generic that reuses an impl-level name, published
                        // AFTER the dense vector with pid `0x8000 | seq`
                        // (writer: compile_function's band construction;
                        // dense names are unique by construction, so
                        // duplicate ⇒ band, and the j-th duplicate carries
                        // band seq j).  Band entries get their OWN var,
                        // reachable under the band placeholder, and the
                        // BARE name re-points to it (method slot wins —
                        // measured pre-fix: reduce's verbatim-carried `f: F`
                        // interned into the IMPL's F, the call-site closure
                        // unified with the receiver's captured closure, and
                        // `reduce`/`max` judged
                        // `Some(Item<MappedIter<_, fn(_,_)->_>>)` E404).
                        let mut seen_slot_names: std::collections::HashSet<&str> =
                            std::collections::HashSet::new();
                        let mut band_seq: usize = 0;
                        for (i, n) in slot_names.iter().enumerate() {
                            if seen_slot_names.insert(n.as_str()) {
                                if let Some(tv) =
                                    crate::infer::helpers::intern_scope_generic(n)
                                {
                                    crate::infer::helpers::alias_scope_generic(
                                        &format!("__generic_{}", i),
                                        tv,
                                    );
                                }
                            } else {
                                // Band var pre-seeded under its placeholder so
                                // every occurrence in the bound strings interns
                                // to ONE var.  The BARE name deliberately stays
                                // on the impl var: a global re-point (measured
                                // b114/b115) starves the receiver-coupled paths
                                // that resolve by source name and regressed
                                // zip5 to the pre-band error; the parse-side
                                // consumer that needs the band var reaches it
                                // through the placeholder spelling.
                                let band_key = format!("__generic_{}", 0x8000usize | band_seq);
                                band_seq += 1;
                                let _ = crate::infer::helpers::intern_scope_generic(&band_key);
                            }
                        }
                    }
                    // HOF reconnection (T0701): a fn-bounded generic param
                    // (`f: F` where `F: fn(Self.Item) -> B`) is DELIBERATELY
                    // expanded to its structural fn-shape in `ty` (that
                    // expansion types closure args at call sites) — but a
                    // return type naming `F` (`-> MappedIter<Self, F>`) then
                    // keeps a forever-free var.  The v2.10 `declared_ty`
                    // carry says WHICH method generic the param IS; record
                    // name → structural type here, substituted after parse.
                    let method_generic_names: std::collections::HashSet<&str> =
                        fn_desc
                            .generic_params
                            .iter()
                            .skip(fn_desc.impl_generic_names.len())
                            .map(|gp| gp.name.as_str())
                            .collect();
                    let mut hof_reconnect: Vec<(Text, Type)> = Vec::new();
                    let params: List<Type> = fn_desc
                        .params
                        .iter()
                        .enumerate()
                        .filter_map(|(i, p)| {
                            if i == 0 && p.name.as_str() == "self" {
                                None
                            } else {
                                let t = to_type(&p.ty);
                                if !p.declared_ty.is_empty()
                                    && method_generic_names
                                        .contains(p.declared_ty.as_str())
                                {
                                    hof_reconnect
                                        .push((p.declared_ty.clone(), t.clone()));
                                }
                                Some(t)
                            }
                        })
                        .collect();
                    let return_ty = to_type(&fn_desc.return_type);
                    // FN-BOUND-CARRY (T0701): parse each generic's
                    // carried Function-typed bound UNDER THIS SCOPE so
                    // the bound's structure shares vars with the
                    // signature (`F: fn(Item<I>) -> B` — the B here IS
                    // the return's B).  Attached to the scheme after
                    // birth; the call-site rule unifies the structure
                    // against the receiver-bound F value, extracting B.
                    let mut fn_bounds_parsed: Vec<(verum_common::Maybe<u16>, Text, Type)> =
                        Vec::new();
                    for gp in fn_desc.generic_params.iter() {
                        for tb in gp.type_bounds.iter() {
                            fn_bounds_parsed
                                .push((gp.pid, gp.name.clone(), to_type(tb)));
                        }
                    }
                    if crate::ctor_trace_enabled()
                        && matches!(method_name.as_str(), "next" | "reduce" | "max")
                    {
                        eprintln!(
                            "[ctor-trace] fnbound-reader {}.{} gp={} bounds_parsed={}",
                            type_name,
                            method_name,
                            fn_desc.generic_params.len(),
                            fn_bounds_parsed.len(),
                        );
                    }
                    // Retain the actual self slot in this same binder scope.
                    // `&Self` describes permission, not the implementation head;
                    // in that case only a complete typed parameter supplies it.
                    let declared_receiver = fn_desc.params.first()
                        .filter(|parameter| parameter.name == "self")
                        .map(|parameter| {
                            let spelling = if parameter.declared_ty.is_empty()
                                || crate::core_metadata::ReceiverKind::from_declared_self_type(&parameter.declared_ty).is_some()
                            { &parameter.ty } else { &parameter.declared_ty };
                            to_type(spelling)
                        });
                    (params, return_ty, hof_reconnect, fn_bounds_parsed, declared_receiver)
                })
            });
            // SELF-RECONNECT (T0701): the carried verbatim return of a
            // materialized protocol default method spells the receiver as
            // `Self` (`MappedIter<Self, F>`) — the archive render had
            // collapsed it to the PTR sentinel (`__opaque_type_14`), i.e. a
            // fresh var that no call site ever binds (E404 "not fully
            // determined" on every un-annotated adapter binding).
            // Instantiate: Self → THIS bucket's type applied to the
            // impl-slot scope vars, so the receiver bind at the call site
            // flows into the return type.
            let impl_k = fn_desc.impl_generic_names.len();
            // SHADOW BAND (T0701 variant C): resolve the impl slots by
            // POSITIONAL placeholder, not by source name — when a
            // method generic shadows an impl name, the bare-name scope
            // entry points at the METHOD's band var (parsing scope,
            // where the shadowed spelling can only mean the method
            // param), while `Self` instantiates in the IMPL scope.
            // Measured on the name-keyed form: `ZipIter<A, B>`'s Self
            // took the band B, the receiver bind never reached the
            // impl slot, and zip regressed to "expected ListIter<Int>,
            // found Int" with the band reader on.
            let self_args: List<Type> = (0..impl_k)
                .filter_map(|i| {
                    scope_vars
                        .get(format!("__generic_{}", i).as_str())
                        .map(|tv| Type::Var(*tv))
                })
                .collect();
            let declaring_key = Self::metadata_declaring_key(type_desc);
            let parent = type_desc.name.as_str().rsplit('.').next().unwrap();
            // Only this declaration's impl binders can occur in the retained
            // receiver. Opaque ABI holes or method-local binders are not an
            // implementation telescope. Reconnection qualifies the declared
            // parent but never manufactures arguments or substitutes `Self`.
            let receiver_variables = self_args.iter().filter_map(|ty| match ty {
                Type::Var(variable) => Some(*variable), _ => None,
            }).collect::<verum_common::Set<_>>();
            let bare_owner = Type::Named {
                path: Self::text_to_path(&declaring_key), args: List::new(),
            };
            let declared_receiver = declared_receiver
                .filter(|_| Self::metadata_function_owner(fn_desc, metadata).is_some())
                // This legacy reader carries callable bounds below, but cannot
                // reconstruct protocol premises. Those require the source header.
                .filter(|_| fn_desc.generic_params.iter().all(|parameter| parameter.bounds.is_empty()))
                .filter(|ty| ty.free_vars().iter().all(|variable| receiver_variables.contains(variable)))
                .map(|ty| {
                    let receiver = ty.reference_parts().map_or(&ty, |(inner, _, _)| inner);
                    Self::reconnect_metadata_parent(receiver, parent, &declaring_key, &bare_owner)
                })
                .filter(|ty| !matches!(ty, Type::Unit | Type::Unknown));
            let self_ty = if impl_k > 0 && self_args.len() == impl_k {
                Type::Generic {
                    name: declaring_key.clone(),
                    args: self_args,
                }
            } else {
                Type::Named {
                    path: Self::text_to_path(&declaring_key),
                    args: List::new(),
                }
            };
            // Metadata can spell this declaration's own nominal head with its
            // bare name, including generic results such as Container<T>. Rebind
            // only that head to the descriptor's declaring owner. Qualified
            // siblings retain their identity; declared generic names have already
            // become Type::Var and cannot be mistaken for this nominal head.
            // Legacy argless parent spellings denote Self and recover impl args.
            let reconnect = |t: &Type, checker: &Self| -> Type {
                let with_self = checker.substitute_self_type(t, &self_ty);
                Self::reconnect_metadata_parent(&with_self, parent, &declaring_key, &self_ty)
            };
            let params: List<Type> =
                params.iter().map(|t| reconnect(t, self)).collect();
            let mut return_ty = reconnect(&return_ty, self);
            if !hof_reconnect.is_empty() {
                let mut subst = crate::ty::Substitution::new();
                for (gname, structural) in &hof_reconnect {
                    // The scope interns by PLACEHOLDER spelling when the
                    // signature strings carry `__generic_i` (the common
                    // bake form) and by SOURCE NAME when verbatim carries
                    // spell "F" — probe both (i = the declared param's
                    // pid position in generic_params, GENERICNAME order).
                    let tv_opt = scope_vars.get(gname.as_str()).copied().or_else(|| {
                        fn_desc.generic_params
                            .iter()
                            .rposition(|gp| gp.name == *gname)
                            .and_then(|i| {
                                scope_vars
                                    .get(&format!("__generic_{}", i))
                                    .copied()
                            })
                    });
                    if let Some(tv) = tv_opt {
                        subst.insert(tv, structural.clone());
                    }
                }
                if !subst.is_empty() {
                    return_ty = return_ty.apply_subst(&subst);
                }
            }
            // Recursively collect referenced type names so the
            // lazy loader registers any types this method's
            // signature touches (Path, Metadata, IoResult, …).
            for p in params.iter() {
                Self::push_referenced_type_names(p, &mut referenced);
            }
            Self::push_referenced_type_names(&return_ty, &mut referenced);
            let fn_ty = Type::function(params, return_ty);
            // Determine whether the method is static (no `self`
            // receiver).  Static-method dispatch sites
            // (`Text.with_capacity(64)`, `Heap.alloc(layout)` …)
            // read from the `$static$<method>` bucket key;
            // instance-method dispatch reads the bare key.  The
            // AST-driven registration path elsewhere in this file
            // follows the same convention.  Pre-fix every
            // metadata-loaded static method was registered ONLY
            // under the bare key, so every `Type.static_method(...)`
            // call site failed typecheck despite the body being in
            // the precompiled archive.
            let is_static = fn_desc
                .params
                .first()
                .map(|p| p.name.as_str() != "self")
                .unwrap_or(true);
            // Wrap in a polymorphic TypeScheme when the method's
            // signature contains free TypeVars (introduced by
            // `parse_descriptor_type_string`'s
            // `__generic_N`/`__opaque_type_N` → fresh-TypeVar
            // conversion).  These represent the method's generic
            // parameters: e.g. `Shared.new(value: T) -> Shared<T>`
            // gets `fn(_TyVar_a) -> Shared<_TyVar_a>` after
            // structural parsing.
            //
            // Pre-fix the method was registered as `mono(fn_ty)`,
            // which means the SAME TypeVars are reused on every
            // lookup.  First call site `Shared<Int>.new(42)` binds
            // `_TyVar_a := Int` in the unifier's substitution
            // table; second call site `Shared<Bool>.new(true)`
            // looks up the SAME scheme, sees `_TyVar_a` already
            // bound to `Int`, and rejects `true: Bool` with
            // `expected 'Int', found 'Bool'`.
            //
            // Wrapping with `TypeScheme::poly(bound_vars, fn_ty)`
            // forces fresh instantiation of every bound TypeVar
            // on each `instantiate()` call — the canonical
            // Hindley-Milner discipline already used by the AST-
            // driven impl-block path (`register_impl_method` and
            // `compile_pending_default_methods` produce poly
            // schemes; the metadata-driven path was just missing
            // the wrapper).
            //
            // Stdlib-agnostic — the bound-vars list is harvested
            // from the parsed signature itself via
            // `collect_type_vars` (already used by the
            // dependent-types subsystem), no hardcoded type-name
            // list.
            let scheme = {
                use crate::dependent_helpers::collect_type_vars;
                let mut vars = collect_type_vars(&fn_ty);
                if let Some(receiver) = &declared_receiver { vars.extend(receiver.free_vars()); }
                if vars.is_empty() {
                    TypeScheme::mono(fn_ty.clone())
                } else {
                    // ARRAY-ITER-CONCRETIZE-1 / Pillar-3 increment 1
                    // (the sixth scheme-birth path): metadata-loaded
                    // inherent methods used to carry impl_var_count = 0
                    // (constructor default), so the receiver-arg→typevar
                    // bind loop's limit was 0 and the element var of
                    // e.g. `implement<T> [T]`'s iter() never bound —
                    // closure params typed Item<var> → E103.
                    //
                    // TWO signature-side derivations were FALSIFIED
                    // before this carry (kept for the record):
                    //  * receiver-position — impossible: the receiver
                    //    is skipped/UNIT-sentineled at serialisation,
                    //    so the element var appears only in the return
                    //    (SliceIter<T>);
                    //  * count from type_desc.generic_params — regressed
                    //    102 tests: appearance-ordered vars put METHOD-
                    //    level generics first in many signatures, so
                    //    the cap bound receiver args onto them (the
                    //    exact hazard impl_var_count=0 protects).
                    //
                    // The fix is the metadata CARRY: descriptors now
                    // record `impl_generic_names` (the impl block's
                    // ordered generic params — see the writer in
                    // `verum_compiler::archive_metadata`).  VBC codegen
                    // numbers impl-level params FIRST when resolving
                    // method TypeRefs, so the serialised placeholder
                    // `__generic_i` is impl-level iff
                    // `i < impl_generic_names.len()`.  Match the
                    // captured scope map against that contract:
                    // impl-level vars (sorted by placeholder index)
                    // go FIRST in the scheme's var list so the bind
                    // loop's positional zip lines receiver args up
                    // with them; method-level vars stay behind the
                    // limit, preserving the protection the limit
                    // exists for.
                    //
                    // PREFIX-CONTIGUITY GUARD: the bind loop zips
                    // receiver type-args positionally, so partial
                    // coverage is only sound when the matched indices
                    // are exactly 0..m.  A method mentioning only the
                    // SECOND impl param (e.g. Map's `values() ->
                    // Values<V>`) must NOT bind V := args[0] (that's
                    // K's slot) — such schemes conservatively keep
                    // impl_var_count = 0 (today's behaviour).
                    let impl_k = fn_desc.impl_generic_names.len();
                    let mut impl_ordered: Vec<(usize, crate::ty::TypeVar)> = Vec::new();
                    if impl_k > 0 {
                        for (placeholder, tv) in scope_vars.iter() {
                            if let Some(rest) = placeholder.strip_prefix("__generic_") {
                                if let Ok(i) = rest.parse::<usize>() {
                                    if i < impl_k {
                                        impl_ordered.push((i, *tv));
                                    }
                                }
                            } else if let Some(i) = fn_desc
                                .impl_generic_names
                                .iter()
                                .position(|n| n.as_str() == placeholder.as_str())
                            {
                                // #51: carried verbatim strings intern
                                // by SOURCE NAME ("T"), not by the
                                // __generic_i placeholder — match the
                                // impl-level slot by name.
                                impl_ordered.push((i, *tv));
                            }
                        }
                        impl_ordered.sort_by_key(|(i, _)| *i);
                        // T0701: the pre-seed/alias step registers BOTH
                        // spellings of an impl generic ("T" and
                        // "__generic_0") onto the SAME TypeVar — dedup the
                        // slot before the prefix-contiguity check or the
                        // duplicate index clears the whole list.
                        impl_ordered.dedup_by_key(|(i, _)| *i);
                        if !impl_ordered
                            .iter()
                            .enumerate()
                            .all(|(pos, (i, _))| pos == *i)
                        {
                            impl_ordered.clear();
                        }
                    }
                    let impl_count = impl_ordered.len();
                    let mut var_list: List<crate::ty::TypeVar> =
                        impl_ordered.iter().map(|(_, tv)| *tv).collect();
                    // Deterministic method-var tail (T0175): iterate the
                    // CAPTURED scope map (insertion = appearance order)
                    // instead of the hashed `collect_type_vars` Set, whose
                    // per-process-random iteration order made the method-
                    // level quantification order — and thus positional
                    // explicit `<..>` binding — non-deterministic across
                    // runs on the SAME fixed archive.  MEMBERSHIP is
                    // preserved bit-for-bit: only vars `collect_type_vars`
                    // already harvested pass the `vars.contains` gate, so
                    // this widens nothing (guards the base/iterator 11->282
                    // completeness regression) and leaves `impl_ordered` /
                    // `impl_var_count` untouched.
                    for (_placeholder, tv) in scope_vars.iter() {
                        if vars.contains(tv)
                            && !impl_ordered.iter().any(|(_, iv)| iv == tv)
                        {
                            var_list.push(*tv);
                        }
                    }
                    let mut s = TypeScheme::poly(var_list, fn_ty.clone());
                    s.impl_var_count = impl_count;
                    // FN-BOUND-CARRY (T0701): attach the parsed
                    // fn-bounds keyed by each generic's scope var
                    // (source name first, positional placeholder as
                    // the fallback — the two-key discipline).
                    if !fn_bounds_parsed.is_empty() {
                        let mut tb_map: verum_common::Map<
                            crate::ty::TypeVar,
                            List<Type>,
                        > = verum_common::Map::new();
                        for (gpid, gname, bound) in fn_bounds_parsed.iter() {
                            // BAND-PID ATTACH (T0701 LEG 1): a bound on a
                            // SHADOW-BAND entry (declared pid >= 0x8000 —
                            // read from the carried GenericParam.pid, never
                            // re-derived from duplicate order) constrains
                            // the METHOD's var, which the pre-seed interned
                            // under the band placeholder.  Keying by bare
                            // name attached BOTH same-name bounds to the
                            // impl var (measured b121: one tv, bounds=2 —
                            // the extraction rule then unified the method
                            // bound's return against the impl F value).
                            let band_tv = match gpid {
                                verum_common::Maybe::Some(pid) if *pid >= 0x8000 => {
                                    scope_vars
                                        .get(&format!("__generic_{}", pid))
                                        .copied()
                                }
                                _ => None,
                            };
                            let tv_opt = band_tv.or_else(|| {
                                scope_vars
                                    .get(gname.as_str())
                                    .copied()
                                    .or_else(|| {
                                        fn_desc
                                            .generic_params
                                            .iter()
                                            .rposition(|gp| gp.name == *gname)
                                            .and_then(|i| {
                                                scope_vars
                                                    .get(&format!("__generic_{}", i))
                                                    .copied()
                                            })
                                    })
                            });
                            if let Some(tv) = tv_opt {
                                let bucket = tb_map
                                    .get_mut(&tv)
                                    .map(|b| {
                                        b.push(bound.clone());
                                    });
                                if bucket.is_none() {
                                    let mut l: List<Type> = List::new();
                                    l.push(bound.clone());
                                    tb_map.insert(tv, l);
                                }
                            }
                        }
                        if !tb_map.is_empty() {
                            s = s.with_type_bounds(tb_map);
                        }
                    }
                    // Which vars the signature MENTIONS versus which the
                    // scheme QUANTIFIES. A mentioned-but-free var is shared
                    // by every call site, so the first call would bind it
                    // for all — the shape T0997 looks like from outside.
                    //
                    // IT IS NOT THAT, and this instrument is what says so:
                    // on the failing program all 3150 registered schemes
                    // report FREE=[], `transduce_stateful` for `MappedIter`
                    // among them. Generalisation is complete; the loss is
                    // later. Kept because the question recurs and reading
                    // the code answered it wrongly twice.
                    //
                    // Gated on ITS OWN variable and nothing else. Nested
                    // inside the METHOD_LOOKUP block it needed both, and
                    // then reported nothing when asked with one — an
                    // instrument that is silent for the wrong reason is
                    // worse than none.
                    if crate::env_flag_set!("VERUM_TRACE_SCHEME_VARS") {
                        // DEEP enumeration, independent of the collector.
                        // Scanning the Debug text for `TypeVar(` finds every
                        // occurrence wherever it sits, including positions
                        // `collect_type_vars` treats as intentional no-ops
                        // (`Forall`, `Exists`, records, …).
                        //
                        // Comparing `collect_type_vars` against a var_list
                        // BUILT from `collect_type_vars` can only ever report
                        // FREE=[]; that comparison is true by construction
                        // and says nothing (T0997).
                        let deep: Vec<String> = {
                            let text = format!("{:?}", fn_ty);
                            let mut out: Vec<String> = Vec::new();
                            let mut rest = text.as_str();
                            while let Some(i) = rest.find("TypeVar(") {
                                rest = &rest[i + "TypeVar(".len()..];
                                if let Some(j) = rest.find(')') {
                                    let id = &rest[..j];
                                    let name = format!("TypeVar({id})");
                                    if !out.contains(&name) {
                                        out.push(name);
                                    }
                                }
                            }
                            out.sort();
                            out
                        };
                        let mut mentioned: Vec<String> =
                            vars.iter().map(|t| format!("{t:?}")).collect();
                        mentioned.sort();
                        let quantified: Vec<String> =
                            s.vars.iter().map(|t| format!("{t:?}")).collect();
                        let free: Vec<&String> = mentioned
                            .iter()
                            .filter(|m| !quantified.contains(m))
                            .collect();
                        let deep_free: Vec<&String> = deep
                            .iter()
                            .filter(|d| !quantified.contains(d))
                            .collect();
                        eprintln!(
                            "[implvc-deep] method={} deep={} quantified={} DEEP_FREE={:?}",
                            method_name.as_str(),
                            deep.len(),
                            quantified.len(),
                            deep_free
                        );
                        eprintln!(
                            "[implvc-vars] method={} mentioned={:?} quantified={:?} FREE={:?}",
                            method_name.as_str(),
                            mentioned,
                            quantified,
                            free
                        );
                    }
                    if crate::env_flag_set!("VERUM_TRACE_METHOD_LOOKUP") {
                        let p0 = if let crate::ty::Type::Function { params, .. } = &fn_ty {
                            params.first().map(|p| format!("{:?}", p)).unwrap_or_default()
                        } else { String::new() };
                        let ret = if let crate::ty::Type::Function { return_type, .. } = &fn_ty {
                            format!("{}", return_type.to_text())
                        } else { String::new() };
                        // `type=` is here because its absence stalled a
                        // diagnosis: comparing traces of two runs that
                        // disagreed showed a `hash` registration moving
                        // relative to a neighbour's `fmt`/`fmt_debug`,
                        // which says the order of TYPES varies — but not
                        // WHICH types, because the line named only the
                        // method (T1065).
                        eprintln!(
                            "[implvc-set] site=core.rs:metadata type={} method={} impl_count={} k={} ret={} p0={}",
                            type_name.as_str(),
                            method_name.as_str(),
                            impl_count,
                            impl_k,
                            &ret[..ret.len().min(90)],
                            &p0[..p0.len().min(120)]
                        );
                    }
                    s
                }
            };
            let mut scheme = scheme;
            scheme.impl_self_type = declared_receiver;
            use crate::core_metadata::ReceiverKind;
            scheme.receiver_kind = if let Some(signature) = &fn_desc.source_signature {
                Some(ReceiverKind::from_declaration(signature))
            } else if is_static {
                Some(ReceiverKind::None)
            } else if let Some(parameter) = fn_desc.params.first()
                && parameter.name == "self"
                && let Some(kind) = ReceiverKind::from_declared_self_type(&parameter.declared_ty)
            {
                Some(kind)
            } else {
                fn_desc.params.first().and_then(|p| match to_type(&p.ty) {
                    Type::Reference { mutable, .. }
                    | Type::CheckedReference { mutable, .. }
                    | Type::UnsafeReference { mutable, .. } => {
                        Some(if mutable { ReceiverKind::SelfMut } else { ReceiverKind::SelfRef })
                    }
                    // Legacy archives can encode self as Unit. Such a slot
                    // cannot establish the callee's permission to borrow.
                    _ => None,
                })
            };
            Self::record_metadata_explicit_slots(fn_desc, &scope_vars, &mut scheme);
            bucket.insert(method_name.clone(), scheme.clone());
            if is_static {
                let static_key: Text =
                    format!("$static${}", method_name.as_str()).into();
                bucket.entry(static_key).or_insert(scheme);
            }
        }
        referenced
    }

    pub(super) fn reconnect_metadata_parent(
        ty: &Type,
        parent: &str,
        declaring_key: &Text,
        self_ty: &Type,
    ) -> Type {
        match ty {
            Type::Named { path, args }
                if args.is_empty()
                    && path
                        .as_ident()
                        .is_some_and(|id| id.name.as_str() == parent) =>
            {
                self_ty.clone()
            }
            Type::Generic { name, args }
                if args.is_empty() && name.as_str() == parent =>
            {
                self_ty.clone()
            }
            Type::Named { path, args } => Type::Named {
                path: if path.as_ident().is_some_and(|id| id.name.as_str() == parent) {
                    Self::text_to_path(declaring_key)
                } else {
                    path.clone()
                },
                args: args
                    .iter()
                    .map(|a| Self::reconnect_metadata_parent(a, parent, declaring_key, self_ty))
                    .collect(),
            },
            Type::Generic { name, args } => Type::Generic {
                name: if name.as_str() == parent { declaring_key.clone() } else { name.clone() },
                args: args
                    .iter()
                    .map(|a| Self::reconnect_metadata_parent(a, parent, declaring_key, self_ty))
                    .collect(),
            },
            Type::Reference { inner, mutable } => Type::Reference {
                inner: Box::new(Self::reconnect_metadata_parent(inner, parent, declaring_key, self_ty)),
                mutable: *mutable,
            },
            Type::Function {
                property_requirement,
                params,
                return_type,
                contexts,
                type_params,
                properties,
            } => Type::Function {
                property_requirement: property_requirement.clone(),
                params: params
                    .iter()
                    .map(|p| Self::reconnect_metadata_parent(p, parent, declaring_key, self_ty))
                    .collect(),
                return_type: Box::new(Self::reconnect_metadata_parent(
                    return_type,
                    parent,
                    declaring_key,
                    self_ty,
                )),
                contexts: contexts.clone(),
                type_params: type_params.clone(),
                properties: properties.clone(),
            },
            Type::Tuple(elems) => Type::Tuple(
                elems
                    .iter()
                    .map(|e| Self::reconnect_metadata_parent(e, parent, declaring_key, self_ty))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    /// Convert a StageError from the stage checker to a TypeError.
    /// Used for integrating stage validation into type checking.
    /// Stage coherence: runtime code cannot depend on meta-only values, meta code cannot observe runtime state — Stage Coherence Rule
    pub(super) fn stage_error_to_type_error(err: crate::stage_checker::StageError) -> TypeError {
        use crate::stage_checker::StageError;
        match err {
            StageError::StageMismatch {
                current_stage,
                target_stage,
                expected_stage,
                hint,
                ..
            } => TypeError::Other(Text::from(format!(
                "E1001: stage mismatch in quote expression: current stage is {}, target stage is {} (expected {}). {}",
                current_stage, target_stage, expected_stage, hint
            ))),
            StageError::CrossStageCall {
                caller_stage,
                callee_stage,
                callee_name,
                hint,
                ..
            } => TypeError::Other(Text::from(format!(
                "E1002: cross-stage call: stage {} function cannot directly call stage {} function '{}'. {}",
                caller_stage, callee_stage, callee_name, hint
            ))),
            StageError::StageOverflow {
                used_stage,
                max_stage,
                function_name,
                ..
            } => TypeError::Other(Text::from(format!(
                "E1003: stage overflow: meta({}) exceeds maximum allowed stage {} for function '{}'",
                used_stage, max_stage, function_name
            ))),
            StageError::CyclicStage { cycle, start, .. } => TypeError::Other(Text::from(format!(
                "E1004: cyclic stage dependency starting from '{}': {}",
                start,
                cycle
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(" -> ")
            ))),
            StageError::InvalidStageEscape {
                escape_stage,
                current_stage,
                valid_range,
                ..
            } => TypeError::Other(Text::from(format!(
                "E1005: invalid stage escape: $(stage {}) is invalid in stage {} context (valid: {})",
                escape_stage, current_stage, valid_range
            ))),
        }
    }

    /// Create a TypeChecker with minimal context (no stdlib types at all).
    ///
    /// STDLIB-AGNOSTIC: This is the most minimal constructor, used when:
    /// - Compiling stdlib itself - types are registered as .vr files are parsed
    /// - Testing type system in isolation
    ///
    /// Contains NO types - not even primitives. Caller must register
    /// all types and methods via the type checker APIs.
    ///
    /// For compiling user code, use `new_with_core()` instead.
    pub fn with_minimal_context() -> Self {
        let mut checker = Self {
            ctx: TypeContext::new_minimal(),
            unifier: Unifier::new(),
            refinement: RefinementChecker::new(Default::default()),
            subtyping: Subtyping::new(),
            const_eval: ConstEvaluator::new(),
            protocol_checker: Shared::new(parking_lot::RwLock::new(ProtocolChecker::new())),
            integer_hierarchy: IntegerHierarchy::new(),
            // STDLIB-AGNOSTIC: Minimal context uses minimal kind inferer
            kind_inferer: crate::kind_inference::KindInferer::new_minimal(),
            metrics: TypeCheckMetrics::new(),
            generator_context: Maybe::None,
            declared_meta_macros: std::collections::HashSet::new(),
            diagnostics: List::new(),
            diagnostic_sources: Default::default(),
            deferred_soundness_errors: Vec::new(),
            metadata_source_owners: Default::default(),
            source_type_registration: Default::default(),
            deferred_refinement_names: Vec::new(),
            in_type_declaration: false,
            pending_ambiguity: Vec::new(),
            protocols_with_known_defaults: Map::new(),
            pending_protocol_static_calls: Vec::new(),
            pending_method_overloads: Vec::new(),
            inherent_overloaded_methods: verum_common::Set::new(),
            glob_import_provenance: std::collections::HashMap::new(),
            current_cog_name: verum_common::Text::from(""),
            dependent_enabled: true,
            higher_kinded_enabled: true,
            universe_poly_enabled: false,
            universe_parameters: Default::default(),
            coinductive_enabled: true,
            quotient_enabled: true,
            instance_search_enabled: true,
            coherence_check_depth: 16,
            higher_kinded_protocols_enabled: false,
            generic_associated_types_enabled: false,
            classification_map: std::collections::HashMap::new(),
            module_resolver: NameResolver::new(),
            module_registry: Shared::new(parking_lot::RwLock::new(ModuleRegistry::new())),
            current_module_path: verum_common::Text::from("cog"),
            resolving_source_signature: false,
            loaded_source_receiver_methods: Set::new(),
            source_record_field_visibility: Map::new(),
            inline_modules: Map::new(),
            module_aliases: Map::new(),
            resolved_mount_bindings: Map::new(),
            meta_builtin_names: std::collections::HashSet::new(),
            registered_protocol_modules: std::collections::HashSet::new(),
            blanket_impls_registered_modules: std::collections::HashSet::new(),
            primitive_impls_registered_modules: std::collections::HashSet::new(),
            module_context: Maybe::None,
            current_function_return_type: Maybe::None,
            current_function_name: Maybe::None,
            current_function_return_span: Maybe::None,
            current_function_params: Set::new(),
            type_registry: crate::type_registry::TypeRegistry::new(),
            context_resolver: crate::context_resolution::ContextResolver::new(),
            current_self_type: Maybe::None,
            decl_param_frames: Vec::new(),
            context_declarations: Map::new(),
            context_method_signatures: Map::new(),
            current_source_contexts: List::new(),
            method_capability_mapper: crate::capability::MethodCapabilityMapper::new(),
            inherent_methods: Shared::new(parking_lot::RwLock::new(Map::new())),
            variance_checker: crate::variance::VarianceChecker::new(),
            variant_type_names: Map::new(),
            variant_collision_log: List::new(),
            variant_record_fields: Map::new(),
            variant_constructor_parents: Map::new(),
            type_var_bounds: Map::new(),
            hkt_type_var_by_name: Map::new(),
            type_var_type_bounds: Map::new(),
            pending_value_obligations: List::new(),
            value_obligation_scope_depth: 0,
            deferred_constraints: List::new(),
            property_inferrer: crate::computational_properties::PropertyInferrer::new(),
            in_async_context: false,
            try_recover_depth: 0,
            residual_loan_target: None,
            current_function_throws: Maybe::None,
            context_checker: ContextChecker::new(),
            stage_checker: StageChecker::with_defaults(),
            current_function_stage: 0,
            current_function_is_transparent: false,
            current_function_contexts: Maybe::None,
            current_function_call_sites: Map::new(),
            current_function_being_checked: Maybe::None,
            init_tracker: crate::context::InitTracker::new(),
            affine_tracker: crate::affine::AffineTracker::with_core(),
            borrow_tracker: crate::aliasing::BorrowTracker::new(),
            in_call_arg_context: false,
            self_by_value_methods: std::collections::HashSet::new(),
            in_unsafe_context: false,
            in_impl_block: false,
            in_inherent_impl: false,
            types_being_registered: std::collections::HashSet::new(),
            imports_in_progress: std::collections::HashSet::new(),
            glob_imports_in_progress: std::collections::HashSet::new(),
            glob_imports_stack: Vec::new(),
            metadata_own_surface: std::cell::RefCell::new(None),
            metadata_declaring_modules: std::cell::OnceCell::new(),
            reexport_resolution_in_progress: std::collections::HashSet::new(),
            imported_names: Map::new(),
            constants_being_evaluated: std::collections::HashSet::new(),
            constant_dependencies: Map::new(),
            current_constant_path: Maybe::None,
            imported_constant_paths: Map::new(),
            termination_checker: crate::termination::TerminationChecker::new(),
            function_required_params: Map::new(),
            function_contracts: Map::new(),
            function_param_names: Map::new(),
            function_param_classifications: Map::new(),
            core_metadata: Maybe::None,
            metadata_names: std::cell::OnceCell::new(),
            metadata_impls_by_owner: Maybe::None,
            metadata_impl_receipts: Map::new(),
            metadata_inherent_receipts: Set::new(),
            metadata_inherent_loading: Set::new(),
            metadata_source_impl_loading: Set::new(),
            analysis_control: None,
            place_operands: List::new(),
            evaluated_value_origins: Map::new(),
            payload_loops: List::new(),
            closure_return_scope: None,
            stdlib_tail_registered: Set::new(),
            lazy_resolver: None,
            session_registry: None,
            operator_protocols: OperatorProtocols::standard(),
            type_generics_count: Map::new(),
            refinement_evidence: crate::refinement_evidence::RefinementEvidence::new(),
            prototype_mode: false,
            implicit_context: crate::implicit::ImplicitContext::new(),
            mutable_bindings: std::collections::HashSet::new(),
            pattern_declarations: Map::new(),
            hit_path_constructors: Map::new(),
            deferred_verification_goals: List::new(),
            pending_arity_mismatch: None,
            user_code_phase: false,
            explicit_imports: std::collections::HashSet::new(),
            current_module_declared_types: std::collections::HashSet::new(),
            meta_param_refinements: std::collections::HashMap::new(),
            builtin_ambient_names: std::collections::HashSet::new(),
            alias_scope: None,
            in_explicit_import_registration: false,
            skolem_tracker: crate::existential::SkolemTracker::new(),
            cfg_evaluator: verum_ast::cfg::CfgEvaluator::new(),
            inference_depth: Cell::new(0),
            resolved_call_targets: std::collections::HashMap::new(),
            deref_adjustments: std::collections::HashMap::new(),
            prelude_seed: None,
            prelude_seed_applied: false,
            seen_eq_type: Cell::new(false),
        };
        checker.install_projection_resolver();
        checker
    }

    /// Load stdlib types from metadata into the type context.
    ///
    /// This registers all types, protocols, and implementations from
    /// the pre-loaded stdlib.vbca metadata.
    ///
    /// Stdlib bootstrap: dependency-ordered compilation of core .vr modules, type metadata extracted from parsed stdlib files
    pub fn load_stdlib_from_metadata(&mut self, metadata: &crate::core_metadata::CoreMetadata) {
        use crate::core_metadata::TypeDescriptorKind;
        use crate::protocol::Protocol;
        use crate::ty::Type;
        use verum_common::span::Span;

        // The public eager loader also accepts a borrowed, in-memory snapshot.
        // Install its authority before loading anything; existing registrations
        // may outlive earlier snapshots, so receipts are retained separately.
        let installed = self.core_metadata.as_ref()
            .and_then(|current| current.as_in_memory())
            .is_some_and(|current| std::ptr::eq(current.as_ref(), metadata));
        if !installed && !self.install_core_metadata(std::sync::Arc::new(metadata.clone())) {
            return;
        }

        // Register types from metadata in source declaration order.
        //

        // The variant_type_names registry uses first-registered-wins semantics,
        // so the order types are registered determines which type owns each
        // variant signature when names overlap (e.g., Result.Ok vs CheckedResult.Ok).
        //

        // Iteration walks `type_declaration_order`, which records insertion order
        // through the metadata pipeline:
        //  archive layer order (Core → Text → Collections → …)
        //  → per-module .vr file declaration order
        //

        // This means stdlib's `Maybe`/`Result`/`Ordering` register before any
        // sibling cog's variant aliases naturally — no hardcoded priority list,
        // no compiler-side stdlib type knowledge.
        //

        // Trailing tail: any type present in `metadata.types` but missing from
        // the order list (defensive — should never happen in practice) is
        // appended in alphabetical order so we still register every type.
        let ordered_types = Self::stdlib_iteration_order(metadata);
        for (name, type_desc) in ordered_types {
            let is_public = type_desc.declared_visibility() == verum_ast::Visibility::Public;
            let canonical_key = Self::metadata_declaring_key(type_desc);
            self.register_metadata_resource_discipline(type_desc);
            if !is_public {
                // Honor private and visibility-restricted metadata descriptors
                // in eager mode just as in lazy mode: retain canonical owner
                // metadata so owner-local code and inferred public signatures
                // still resolve fields/methods, without ever minting bare flat
                // names, aliases, constructors, or flat field tables.
                if type_desc.source_declaration.is_some() {
                    // Defer private source-backed descriptors to demand-time so
                    // eager construction before `set_module_registry_direct` does
                    // not record stale empty-registry dependency observations or
                    // publish bare names.
                    continue;
                }
                self.register_metadata_record_shape(type_desc);
                self.register_metadata_type_authority(type_desc);
                self.register_metadata_parameters(&canonical_key, type_desc);
                if matches!(
                    type_desc.kind,
                    crate::core_metadata::TypeDescriptorKind::Alias { .. }
                ) {
                    self.register_metadata_alias(&canonical_key, type_desc);
                }
                let ty = self.type_descriptor_to_type(type_desc);
                self.register_metadata_nominal_parameter_slots(&canonical_key, type_desc, &ty);
                if canonical_key.contains(".") {
                    self.ctx.define_type(canonical_key.clone(), ty.clone());
                }
                if !type_desc.generic_params.is_empty() {
                    self.type_generics_count
                        .insert(canonical_key.clone(), type_desc.generic_params.len());
                }
                if !type_desc.is_transparent_wrapper
                    && let TypeDescriptorKind::Record { fields } = &type_desc.kind
                    && !fields.is_empty()
                    && let Some((owner_mod, leaf)) = canonical_key.rsplit_once('.')
                {
                    let fields_key: verum_common::Text =
                        format!("{owner_mod}.__struct_fields_{leaf}").into();
                    if self.ctx.lookup_type(fields_key.as_str()).is_none() {
                        let mut field_map: indexmap::IndexMap<verum_common::Text, Type> =
                            indexmap::IndexMap::new();
                        for f in fields.iter() {
                            let field_ty = if f.ty.is_empty() {
                                Type::Var(crate::ty::TypeVar::fresh())
                            } else {
                                super::helpers::parse_metadata_member_type(
                                    f.ty.as_str(),
                                    type_desc,
                                    self.core_metadata.as_deref(),
                                )
                            };
                            field_map.insert(f.name.clone(), field_ty);
                        }
                        self.ctx
                            .define_type(fields_key, Type::Record(field_map));
                    }
                }
                if type_desc.is_transparent_wrapper
                    && let TypeDescriptorKind::Record { fields } = &type_desc.kind
                    && let Some(first_field) = fields.first()
                    && !first_field.ty.is_empty()
                {
                    let inner_ty = parse_descriptor_type_string(first_field.ty.as_str());
                    if let Some((owner_mod, leaf)) = canonical_key.rsplit_once('.') {
                        let inner_key = format!("{owner_mod}.__newtype_inner_{leaf}");
                        self.ctx.define_type(
                            verum_common::Text::from(inner_key.as_str()),
                            inner_ty.clone(),
                        );
                    }
                    let inner_key = format!("__newtype_inner_{canonical_key}");
                    self.ctx.define_type(
                        verum_common::Text::from(inner_key.as_str()),
                        inner_ty,
                    );
                }
                continue;
            }
            let bare_shadowed_by_private = name.contains(".")
                && !type_desc.name.contains(".")
                && metadata
                    .types
                    .get(&type_desc.name)
                    .is_none_or(|bare| bare.declared_visibility() != verum_ast::Visibility::Public)
                && self.ctx.lookup_type(type_desc.name.as_str()).is_none()
                && self.ctx.builtin_type_definition(type_desc.name.as_str()).is_none();
            let declaring_key = self.metadata_registration_key(name, type_desc);
            let name = declaring_key.as_ref().unwrap_or(name);
            if type_desc.source_declaration.is_some() {
                self.register_metadata_source_type(name, type_desc);
                if bare_shadowed_by_private {
                    self.register_metadata_source_type(&type_desc.name, type_desc);
                }
                continue;
            }
            self.register_metadata_record_shape(type_desc);
            self.register_metadata_type_authority(type_desc);
            // Publish defaults before the generic-sum branch can finish this
            // descriptor. Eager and lazy registration share the same contract.
            self.register_metadata_parameters(name, type_desc);
            self.register_metadata_alias(name, type_desc);
            if bare_shadowed_by_private {
                self.register_metadata_parameters(&type_desc.name, type_desc);
                self.register_metadata_alias(&type_desc.name, type_desc);
            }
            // Convert core_metadata::TypeDescriptor to Type
            let ty = self.type_descriptor_to_type(type_desc);
            self.register_metadata_nominal_parameter_slots(name, type_desc, &ty);
            self.ctx.define_type(name.clone(), ty.clone());
            // Also register in the type environment so type names can be resolved
            // (e.g., `List<Int>` needs "List" in env, not just in type_defs)
            self.ctx
                .env
                .insert(name.clone(), TypeScheme::mono(ty.clone()));
            if bare_shadowed_by_private {
                self.register_metadata_nominal_parameter_slots(&type_desc.name, type_desc, &ty);
                self.ctx.define_type(type_desc.name.clone(), ty.clone());
                self.ctx
                    .env
                    .insert(type_desc.name.clone(), TypeScheme::mono(ty.clone()));
            }

            // A non-generic sum has an empty parameter telescope, not an
            // absent one. Share the lazy producer so both loaders retain the
            // original body and its slots under the exact declaring owner.
            if let TypeDescriptorKind::Variant { cases } = &type_desc.kind {
                // Eager iteration visits dependencies in declaration order.
                let mut pending_payload_deps = Default::default();
                register_variant_signature_for_lazy(
                    self, name, type_desc, cases, &mut pending_payload_deps,
                );
                if bare_shadowed_by_private {
                    register_variant_signature_for_lazy(
                        self, &type_desc.name, type_desc, cases, &mut pending_payload_deps,
                    );
                }
                if !type_desc.generic_params.is_empty() {
                    self.register_metadata_parameters(name, type_desc);
                    self.type_generics_count
                        .insert(name.clone(), type_desc.generic_params.len());
                    if bare_shadowed_by_private {
                        self.register_metadata_parameters(&type_desc.name, type_desc);
                        self.type_generics_count
                            .insert(type_desc.name.clone(), type_desc.generic_params.len());
                    }
                }
                continue;
            }

            // Register generic parameters count for later instantiation
            if !type_desc.generic_params.is_empty() {
                self.type_generics_count
                    .insert(name.clone(), type_desc.generic_params.len());
                if bare_shadowed_by_private {
                    self.type_generics_count
                        .insert(type_desc.name.clone(), type_desc.generic_params.len());
                }
            }

            // FUNDAMENTAL #3 — mirror the lazy loader's
            // `__newtype_inner_X` hook here so the eager path
            // (`load_stdlib_from_metadata`) also registers newtype
            // inner-types when it's the active loader.  Without this
            // hook, transparent-wrapper newtypes loaded eagerly
            // (which is the default for the embedded stdlib) miss
            // their inner-type binding and every `.0` access path
            // through the typechecker fails.
            if type_desc.is_transparent_wrapper
                && let TypeDescriptorKind::Record { fields } = &type_desc.kind
                && let Some(first_field) = fields.first()
                && !first_field.ty.is_empty()
            {
                let inner_ty = parse_descriptor_type_string(first_field.ty.as_str());
                let inner_key = format!("__newtype_inner_{}", name);
                self.ctx
                    .define_type(verum_common::Text::from(inner_key.as_str()), inner_ty.clone());
                if bare_shadowed_by_private {
                    let bare_key = format!("__newtype_inner_{}", type_desc.name);
                    self.ctx
                        .define_type(verum_common::Text::from(bare_key.as_str()), inner_ty);
                }
            }

            // **`__struct_fields_<name>` for non-transparent Record
            // types** — see commentary at the matching block in
            // `ensure_stdlib_type_loaded` (task #8 close).  Eager loader
            // needs the same key so non-AOT (interp) paths that bypass
            // the lazy loader (full-stdlib bootstrap) still produce
            // `lookup_field_type`-compatible Record entries for stdlib
            // records like MemProt / MapFlags / OSError / etc.
            if !type_desc.is_transparent_wrapper
                && let TypeDescriptorKind::Record { fields } = &type_desc.kind
                && !fields.is_empty()
            {
                let struct_key = format!("__struct_fields_{}", name);
                let struct_key_text = verum_common::Text::from(struct_key.as_str());
                if self.ctx.lookup_type(struct_key_text.as_str()).is_none() {
                    let mut field_map: indexmap::IndexMap<verum_common::Text, Type> =
                        indexmap::IndexMap::new();
                    for f in fields.iter() {
                        let field_ty = if f.ty.is_empty() {
                            Type::Var(crate::ty::TypeVar::fresh())
                        } else {
                            super::helpers::parse_metadata_member_type(f.ty.as_str(), type_desc, self.core_metadata.as_deref())
                        };
                        field_map.insert(f.name.clone(), field_ty);
                    }
                    self.ctx
                        .define_type(struct_key_text, Type::Record(field_map.clone()));
                    if bare_shadowed_by_private {
                        let bare_struct_key = format!("__struct_fields_{}", type_desc.name);
                        let bare_struct_key_text = verum_common::Text::from(bare_struct_key.as_str());
                        if self.ctx.lookup_type(bare_struct_key_text.as_str()).is_none() {
                            self.ctx
                                .define_type(bare_struct_key_text, Type::Record(field_map));
                        }
                    }
                }
            }
        }

        // Register protocols via protocol_checker (public API)
        // Sort for deterministic registration order (HashMap iteration is non-deterministic).
        let mut sorted_protocols: Vec<_> = metadata.protocols.iter().collect();
        sorted_protocols.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
        for (name, protocol_desc) in sorted_protocols {
            if let Some(descriptor) = metadata.types.get(name)
                && descriptor.source_declaration.is_some()
            {
                self.register_metadata_source_type(name, descriptor);
                continue;
            }
            let methods = Self::protocol_methods_from_metadata(protocol_desc);
            let (constraints, super_protocols) =
                Self::metadata_protocol_telescope_and_supers(protocol_desc);

            // Create Protocol struct
            let protocol = Protocol {
                source_parameters: None,
                constraints,
                name: name.clone(),
                kind: crate::protocol::ProtocolKind::Constraint,
                type_params: protocol_desc
                    .generic_params
                    .iter()
                    .map(|g| crate::protocol::TypeParam {
                        name: g.name.clone(),
                        bounds: g
                            .bounds
                            .iter()
                            .map(|b| Self::parse_metadata_protocol_bound(b, &Map::new(), None))
                            .collect(),
                        default: g.default.as_ref().map(|d| Type::Named {
                            path: Self::text_to_path(d),
                            args: verum_common::List::new(),
                        }),
                    })
                    .collect(),
                methods,
                associated_types: Self::assoc_types_from_metadata(protocol_desc),
                associated_consts: verum_common::Map::new(),
                super_protocols,
                specialization_info: verum_common::Maybe::None,
                defining_crate: verum_common::Maybe::None,
                span: Span::default(),
            };

            self.unifier.register_protocol_name(protocol.name.as_str());

            let _ = self.protocol_checker.write().register_protocol(protocol);
        }

        // Eager and lazy consumers share source admission and its exact receipts.
        // In particular, eager loading must not also reconstruct an implementation
        // from runtime strings after admitting its declaration-owned telescope.
        let mut admitted_owners = verum_common::Set::new();
        let installed_idx = self.core_metadata.clone().expect("installed metadata");
        for implementation in metadata.implementations.iter() {
            let owner = Self::metadata_impl_owner(implementation.attachment_owner(), &installed_idx);
            if admitted_owners.insert(owner) {
                self.register_stdlib_impls_for_target(implementation.attachment_owner());
            }
        }

        // Register inductive constructors for pattern matching
        self.register_stdlib_constructors_from_metadata(metadata);
        // #97 — register stdlib consts as values; mirrors the lazy
        // path above so bare `let s = SSO_CAPACITY;` resolves through
        // env.lookup in eager mode too.
        self.register_stdlib_consts_from_metadata(metadata);
    }

    /// Helper function to create a Path from a type name string.
    pub(super) fn text_to_path(name: &verum_common::Text) -> verum_ast::ty::Path {
        use verum_ast::ty::{Ident, Path};
        use verum_common::span::Span;
        let ident = Ident::new(name.as_str(), Span::default());
        Path::single(ident)
    }

    /// Walk metadata types in stdlib source declaration order.
    ///
    /// Returns `(name, descriptor)` pairs ordered first by `type_declaration_order`
    /// (which records insertion order: archive layer → .vr declaration order),
    /// then any orphan types not present in that list appended in alphabetical
    /// (BTreeMap) order. The orphan tail is defensive — every type inserted via
    /// `archive_metadata::register_module_metadata` or `pipeline::cached → metadata`
    /// is already pushed to `type_declaration_order`.
    ///
    /// First-registered-wins iteration is the architectural alternative to
    /// hardcoded priority lists like `["Result", "Maybe", "Ordering", "Bool"]`.
    /// Compiler stays stdlib-agnostic; correctness comes from source order.
    pub(super) fn stdlib_iteration_order(
        metadata: &crate::core_metadata::CoreMetadata,
    ) -> Vec<(&Text, &crate::core_metadata::TypeDescriptor)> {
        let mut seen: std::collections::HashSet<&Text> =
            std::collections::HashSet::with_capacity(metadata.types.len());
        let mut out: Vec<(&Text, &crate::core_metadata::TypeDescriptor)> =
            Vec::with_capacity(metadata.types.len());

        for name in metadata.type_declaration_order.iter() {
            if let Some(desc) = metadata.types.get(name) {
                if seen.insert(name) {
                    out.push((name, desc));
                }
            }
        }

        for (name, desc) in metadata.types.iter() {
            // MOUNT-TYPE-AUTHORITY-1: the archive→metadata convert
            // publishes a QUALIFIED `<module>.<Name>` mirror key for
            // every type (collision-immune slot for mount-scoped
            // resolution).  Those mirrors are not distinct types —
            // sweeping them into the orphan tail would re-register
            // constructors / consts / static methods under dotted
            // parent names.  Skip them here; qualified entries that
            // a producer DELIBERATELY put into
            // `type_declaration_order` (archive_metadata) still flow
            // through the ordered loop above.
            if name.as_str().contains('.') {
                continue;
            }
            if !seen.contains(name) {
                seen.insert(name);
                out.push((name, desc));
            }
        }

        out
    }

    /// Convert a core_metadata::TypeDescriptor to a Type.
    pub(super) fn type_descriptor_to_type(&self, desc: &crate::core_metadata::TypeDescriptor) -> Type {
        use crate::core_metadata::{TypeDescriptorKind, VariantPayload};
        use crate::ty::Type;
        use verum_common::Text;

        // Task #39 — Variant descriptors must produce a real
        // `Type::Variant(case_payload_map)`, not a bare `Type::Named`.
        // The record-literal typechecker at `infer_expr_record`
        // (line ~7773) probes `ctx.lookup_type` and expects
        // `Type::Variant(variants)` form to validate
        // `RetryBackoff.Jittered { base_ms: …, max_ms: … }`
        // record-payload constructor.  Pre-fix every stdlib variant
        // type lazy-loaded via metadata appeared as `Type::Named`,
        // so the variant-case detection skipped to the single-
        // segment-variant fallback which mis-types the constructor's
        // result as the qualified case path (`RetryBackoff.Jittered`)
        // instead of the parent variant type (`RetryBackoff`).
        // Downstream method dispatch then fails with
        // `no method named delay_for_attempt for type
        // RetryBackoff.Jittered`.
        // Task #41 — parse payload types via the structural parser so
        // generic instantiations like "List<Byte>" / "Maybe<Text>" /
        // "Result<T, E>" become proper `Type::Named { path, args }`,
        // not a single Ident with the whole generic name baked in.
        let parse = |raw: &str| super::helpers::parse_metadata_member_type(raw, desc, self.core_metadata.as_deref());
        let build_variant_payloads = |cases: &verum_common::List<
            crate::core_metadata::VariantCase,
        >|
         -> indexmap::IndexMap<Text, Type> {
            let mut map: indexmap::IndexMap<Text, Type> = indexmap::IndexMap::new();
            for case in cases.iter() {
                let payload_ty = match &case.payload {
                    verum_common::Maybe::None => Type::Unit,
                    verum_common::Maybe::Some(VariantPayload::Tuple(types)) => {
                        if types.len() == 1 {
                            parse(types[0].as_str())
                        } else {
                            // Multi-arg tuple payload — wrap in Tuple.
                            let inner: verum_common::List<Type> =
                                types.iter().map(|t| parse(t.as_str())).collect();
                            Type::Tuple(inner)
                        }
                    }
                    verum_common::Maybe::Some(VariantPayload::Record(fields)) => {
                        let mut field_map: indexmap::IndexMap<Text, Type> =
                            indexmap::IndexMap::new();
                        for f in fields.iter() {
                            field_map
                                .insert(Text::from(f.name.as_str()), parse(f.ty.as_str()));
                        }
                        Type::Record(field_map)
                    }
                };
                map.insert(case.name.clone(), payload_ty);
            }
            map
        };

        if desc.generic_params.is_empty() {
            // Concrete type
            match &desc.kind {
                TypeDescriptorKind::Record { .. } => Type::Named {
                    path: Self::text_to_path(&Self::metadata_declaring_key(desc)),
                    args: verum_common::List::new(),
                },
                TypeDescriptorKind::Variant { cases } => {
                    Type::Variant(build_variant_payloads(cases))
                }
                TypeDescriptorKind::Protocol { .. } => Type::Named {
                    path: Self::text_to_path(&Self::metadata_declaring_key(desc)),
                    args: verum_common::List::new(),
                },
                TypeDescriptorKind::Alias { target } => crate::infer::helpers::parse_descriptor_type_string(target.as_str()),
                TypeDescriptorKind::Opaque => Type::Named {
                    path: Self::text_to_path(&Self::metadata_declaring_key(desc)),
                    args: verum_common::List::new(),
                },
            }
        } else {
            // Generic type — for variants we still want the
            // Type::Variant form so record-payload literals
            // typecheck; the generic params surface via fresh
            // TypeVars inside each case payload.  Tuple/Record
            // payload types that reference the generic params get
            // their fresh-var substitution in the
            // `try_resolve_variant_constructor` path; this
            // descriptor returns the structural shape only.
            match &desc.kind {
                TypeDescriptorKind::Variant { cases } => {
                    Type::Variant(build_variant_payloads(cases))
                }
                _ => Type::Generic {
                    name: Self::metadata_declaring_key(desc),
                    args: desc
                        .generic_params
                        .iter()
                        .map(|_| Type::Var(crate::ty::TypeVar::fresh()))
                        .collect(),
                },
            }
        }
    }

    // Environment management methods (register_stdlib*, pre_register_module*, defer_constraint*, …)
    // → see infer/env.rs in this module
    // Type resolution and normalization methods (ast_to_type*, normalize_type*, check_cast, …)
    // → see infer/types.rs in this module
}

impl Default for TypeChecker {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/nominal_head_identity.rs"]
mod nominal_head_identity_tests;

#[cfg(test)]
#[path = "../../tests/unit/metadata_record_shape_precedence.rs"]
mod metadata_record_shape_precedence;

#[cfg(test)]
#[path = "../../tests/unit/sharded_type_replay.rs"]
mod sharded_type_replay;
