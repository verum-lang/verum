//! Source declaration loads publish success only after recursive loading closes.
use crate::{Result, Type, TypeError};
use verum_ast::TypeDecl;
use verum_common::{List, Map, Shared, Text};
use verum_modules::{ModuleDependencies, ModuleObservations, ModuleRegistry};

/// Resolving a bound can load another type while we are admitting an
/// implementation. Its nominal declaration is needed immediately, but its
/// members can be admitted after leaving the current implementation scope.
#[derive(Debug, Default)]
pub(super) struct MetadataMemberQueue {
    scheduled: verum_common::Set<Text>,
    pending: List<MetadataMemberLoad>,
}

#[derive(Debug)]
pub(super) struct MetadataMemberLoad {
    pub name: Text,
    pub descriptor_key: Text,
    pub module: Text,
}

impl MetadataMemberQueue {
    pub fn schedule(&mut self, name: &Text, descriptor_key: &Text, module: &Text) {
        // Each name comes from the installed metadata or its declaring key.
        // Retain completed names until the drain ends so cycles stay bounded.
        if self.scheduled.insert(name.clone()) {
            self.pending.push(MetadataMemberLoad {
                name: name.clone(),
                descriptor_key: descriptor_key.clone(),
                module: module.clone(),
            });
        }
    }

    pub fn pop(&mut self) -> Option<MetadataMemberLoad> {
        self.pending.pop()
    }
}

#[derive(Debug)]
pub(super) struct CapturedResultSite {
    pub function: verum_ast::Span,
    pub parameter: u16,
    pub binder: Text,
    pub input: Text,
    pub method: Text,
    pub declared_protocol: Option<Text>,
}

#[derive(Debug)]
pub(super) struct ReceiverResultForwarder {
    pub function: verum_ast::Span,
    pub call: verum_ast::Span,
    pub callee: verum_ast::Span,
    pub shared_factory_argument: bool,
    pub parameters: Map<crate::ty::TypeVar, u16>,
    pub owned_parameters: verum_common::Set<crate::ty::TypeVar>,
}

#[derive(Debug, Clone, Copy)]
pub(super) struct PendingContextualResult {
    pub(super) slot: crate::ty::TypeVar,
    pub(super) span: verum_ast::Span,
    pub(super) defer_rigid: bool,
}

#[derive(Debug, Clone)]
pub(super) struct PendingGenericGlueTransfer {
    pub(super) source_body_span: Option<verum_ast::Span>,
    pub(super) untransferred_vars: List<crate::ty::TypeVar>,
    pub(super) span: verum_ast::Span,
}

#[derive(Debug, Clone)]
pub(super) struct DeferredForwardGlueTransfer {
    pub(super) actual_types: List<crate::ty::Type>,
    pub(super) caller_span: Option<verum_ast::Span>,
    pub(super) span: verum_ast::Span,
}

#[derive(Debug, Default)]
pub(super) struct DeclaringTypeCache {
    registry_gen: (usize, u64),
    local_modules: Vec<(Text, Shared<verum_ast::Module>)>,
    entries: std::collections::HashMap<
        (Text, Text),
        Option<(super::source_declarations::SourceTypeDeclaration, Text)>,
    >,
}

impl DeclaringTypeCache {
    pub(super) fn matches_state(
        &self,
        registry_gen: (usize, u64),
        local: &[(Text, Shared<verum_ast::Module>)],
    ) -> bool {
        self.registry_gen == registry_gen
            && self.local_modules.len() == local.len()
            && self
                .local_modules
                .iter()
                .zip(local.iter())
                .all(|((o1, m1), (o2, m2))| {
                    o1 == o2
                        && std::ptr::eq(&**m1, &**m2)
                        && m1.items.len() == m2.items.len()
                })
    }

    pub(super) fn reset(
        &mut self,
        registry_gen: (usize, u64),
        local: &[(Text, Shared<verum_ast::Module>)],
    ) {
        self.entries.clear();
        self.registry_gen = registry_gen;
        self.local_modules.clear();
        self.local_modules.extend(local.iter().cloned());
    }

    pub(super) fn clear(&mut self) {
        self.entries.clear();
        self.registry_gen = (0, 0);
        self.local_modules.clear();
    }

    pub(super) fn get(
        &self,
        module: &Text,
        name: &str,
    ) -> Option<&Option<(super::source_declarations::SourceTypeDeclaration, Text)>> {
        // Avoid allocating a second key when looking up via (module, name).
        // `entries` is small per-module (tens of entries), and exact lookup
        // only constructs a Text key on miss/insert or via key pair.
        self.entries.get(&(module.clone(), Text::from(name)))
    }

    pub(super) fn insert(
        &mut self,
        module: Text,
        name: Text,
        value: Option<(super::source_declarations::SourceTypeDeclaration, Text)>,
    ) {
        self.entries.insert((module, name), value);
    }
}

#[derive(Debug, Default)]
pub(crate) struct SourceTypeRegistration {
    /// Selected unary call sites whose result may still be constrained by context.
    pub(super) pending_scalar_calls: List<verum_ast::Span>,
    /// Open builtin results awaiting the caller's final type constraints.
    pub(super) pending_contextual_results: List<PendingContextualResult>,
    /// Generic instantiations whose return type mentions untransferred parameters.
    pub(super) pending_generic_glue_transfers: List<PendingGenericGlueTransfer>,
    /// Source function currently being checked for contextual-result propagation.
    pub(super) current_contextual_owner: Option<verum_ast::Span>,
    /// Source functions whose checked bodies depend on deferred transport results.
    pub(super) deferred_transport_spans: verum_common::Set<verum_ast::Span>,
    /// Source functions whose bodies have already completed contextual checks.
    pub(super) checked_contextual_bodies: verum_common::Set<verum_ast::Span>,
    /// Forward calls awaiting the callee's contextual-builtin check.
    pub(super) deferred_forward_glue_transfers:
        Map<verum_ast::Span, List<DeferredForwardGlueTransfer>>,
    /// Replay each owned slot exchange once per attached immutable archive.
    pub(super) slot_exchanges: std::cell::RefCell<Map<Text, bool>>,
    /// Cache executable replay, never the caller's actual loans or argument types.
    pub(super) record_constructors: Map<Text, Option<Shared<crate::context::ReturnedValue>>>,
    /// Write-only proof of a selected lender, keyed by its canonical linkage.
    pub(super) lending_writes: std::cell::RefCell<Map<Text, bool>>,
    pub(super) metadata_members: Option<MetadataMemberQueue>,
    pub(super) prelude: super::source_declarations::SourcePrelude,
    pub(super) evidence_declarations: Option<verum_common::Heap<super::callable_properties::EvidenceDeclarations>>,
    /// Function and output spans of the owning protocol default under its selected-method assumptions.
    pub(super) checking_mutator_input: bool,
    pub(super) result_mutators: Option<super::result_mutators::ResultMutators>,
    pub(super) result_factory_site: Option<(verum_ast::Span, crate::protocol::FactoryForward)>,
    pub(super) consumed_default_scope: Option<(verum_ast::Span, verum_ast::Span)>,
    pub(super) projected_result_rechecks: verum_common::Map<verum_ast::Span, Option<verum_common::Text>>,
    pub(super) consumed_mutation_scope: Option<(verum_ast::Span, verum_ast::Span)>,
    pub(super) consumed_receiver_reborrows: verum_common::Set<verum_ast::Span>,
    pub(super) captured_result_sites: Map<verum_ast::Span, CapturedResultSite>,
    pub(super) captured_callable_sites: super::callable_result_conditions::CaptureResultSites,
    pub(super) borrowed_callback_sites: super::borrowed_callback_results::BorrowedCallbackSites,
    pub(super) owned_parameter_result_site: Option<super::owned_parameter_results::OwnedParameterResultSite>,
    pub(super) owned_parameter_scope: Option<super::owned_parameter_results::OwnedParameterScope>,
    pub(super) payload_callback_inputs: Map<verum_ast::Span, verum_common::Set<(u16, u16)>>,
    pub(super) independent_callable_inputs:
        Map<verum_ast::Span, verum_common::Set<verum_ast::ty::CallableResultInput>>,
    pub(super) callable_result_forwarder:
        Option<super::callable_result_conditions::CallableResultForwarder>,
    pub(super) enclosing_callable_result_scope:
        Option<(verum_ast::Span, Map<crate::ty::TypeVar, u16>)>,
    pub(super) receiver_result_forwarder: Option<ReceiverResultForwarder>,
    pub(super) implementation_receiver_binders: Option<Map<crate::ty::TypeVar, u16>>,
    pub(super) applied_consumption:
        Option<super::applied_consumed_results::AppliedConsumptionScope>,
    pub(super) concrete_consuming_result: bool,
    pub(super) consume_discovery:
        Option<super::callable_properties::applied_source_queue::ConsumptionDiscovery>,
    pub(super) module_consumption_proofs:
        Option<verum_common::Heap<super::callable_properties::applied_source_queue::ModuleConsumptionProofs>>,
    /// A source evidence query checks its obligations on an iterative worklist.
    pub(super) checking_callable_evidence: bool,
    /// Dependencies of callbacks checked inside a selected declaration. Only
    /// its enclosing synchrony proof may discharge these on its worklist.
    pub(super) nested_callable_calls: Option<List<super::callable_properties::CallObligation>>,
    /// Environment slots known at a literal or static function value. An
    /// erased callable parameter has no such receipt.
    pub(super) callable_inputs: Map<verum_ast::Span, Option<List<Type>>>,
    /// A selected bound method can borrow a pointee that already lives outside
    /// its callable. All observations of the expression must agree.
    pub(super) bound_method_external_storage: Map<verum_ast::Span, bool>,
    pub(super) lending_callable_values: Map<verum_ast::Span, List<List<Text>>>,
    /// Isolated source evidence retained during a single top-level item.
    pub(super) receiver_proofs: Option<super::callable_properties::ReceiverProofs>,
    /// The callee of a direct call has its own selected-call receipt.
    pub(super) direct_callee: Option<verum_ast::Span>,
    /// Availability failure held only while preparing its direct application.
    pub(super) direct_stub: Option<Box<crate::TypeError>>,
    /// Concrete signature required at this one function-value expression.
    pub(super) expected_callable: Option<(verum_ast::Span, Type)>,
    /// Contextual result at this exact method expression. A nested call cannot inherit it.
    pub(super) expected_method_result: Option<(verum_ast::Span, Type)>,
    /// Collected only while checking one selected method in its declaring scope.
    pub(super) returned_loan_inputs: Option<super::reference_origin::ReturnedLoanInputs>,
    pub(super) receiver_payload_writes: Option<(verum_ast::Span, Shared<crate::context::ReceiverPayloadWrites>)>,
    /// Each checked occurrence at this operator site received two scalar values.
    pub(super) scalar_binary_operands: Map<verum_ast::Span, bool>,
    /// The checked assignment can only retain the previous payload of its own field.
    pub(super) payload_preserving_assignments: Map<verum_ast::Span, Option<List<verum_ast::Span>>>,
    /// Lexical source declarations available while preparing one module.
    pub local_declarations: List<(Text, verum_common::Shared<verum_ast::Module>)>,
    /// Source of the last complete preparation, available to subsequent
    /// `check_item` calls even for a file outside the module registry.
    pub(super) prepared_source: Option<(Text, Shared<verum_ast::Module>)>,
    /// Exact source methods index their published lookup locations. Body
    /// checking updates these locations without scanning unrelated methods.
    pub method_publications: Map<(Text, verum_ast::Span), List<(Text, Text)>>,
    /// Checked static bodies whose parameter cleanup still depends on the
    /// selected application. A declaration conflict invalidates the evidence.
    pub(super) static_body_properties: Map<(Text, verum_ast::Span),
        Option<(Shared<verum_ast::FunctionDecl>, crate::computational_properties::PropertySet)>>,
    /// Input fields whose previous values are checked at source instantiation.
    pub(super) referent_overwrites: List<crate::context::ReferentOverwrite>,
    /// Result declared by the current catch_unwind wrapper and the enclosing closure identity.
    pub(super) catch_unwind_body: Option<(Option<crate::aliasing::RefId>, Type)>,
    /// Literal callback evaluated once by the selected synchronous unwind primitive.
    pub(super) unwind_callback: Option<verum_ast::Span>,
    /// The unsafe function currently authorizing raw operations. A nested
    /// callable runs under its own declaration and closure identity.
    pub(super) unsafe_function_body: Option<Option<crate::aliasing::RefId>>,
    pub active_impl_bounds: verum_common::Set<(Text, Text)>,
    pub(super) loading_owner_candidates:
        verum_common::Set<(Text, super::implementation_sources::ProtocolOwnerSelection)>,
    /// Public sequence methods imported by each source scope. Store the
    /// actual receiver pattern so a method on [Int] cannot apply to [Bool].
    pub(super) structural_methods:
        Map<Text, Vec<super::implementation_sources::ImportedStructuralMethod>>,
    pub headers: Vec<super::source_protocol_header::SourceProtocolHeader>,
    /// A non-stable input still shadows its spelling in outer scopes.
    /// Only the inner Some carries a checked term usable as an index.
    pub(super) term_parameters: Option<Map<Text, Option<Type>>>,
    /// A function *type* in an expression can close over immutable places.
    /// A declaration signature always starts a separate scope.
    pub(super) lexical_telescope: bool,
    /// Definitional bodies for checked, immutable local families, indexed by
    /// the same stable place as an application in a dependent type.
    pub(super) constant_families: Map<u64, Type>,
    /// Named declarations whose dependent headers are currently being elaborated.
    pub(super) index_declarations: List<Text>,
    /// Prepared schemes and longest outgoing chain depths scoped to the active
    /// iterative indexed-declaration pass (T5708).
    pub(super) prepared_index_schemes: Option<Map<Text, (crate::context::TypeScheme, usize)>>,
    pub(super) body_terms: Map<u64, Type>,
    /// Scoped to the pattern currently binding this particular tuple value.
    pub(super) tuple_pattern_receiver: Option<(verum_ast::Span, Type)>,
    /// The current ordered tuple's open terms and names confined to an earlier predicate.
    pub(super) tuple_predicate_inputs: Map<Text, Option<Type>>,
    pub projection_assumptions: Vec<crate::protocol::WhereClause>,
    /// A body can use several operators with independent Output types on the same parameter.
    pub(super) abstract_operator_outputs: List<(Type, crate::protocol::ProtocolBound, Type)>,
    pub callable_assumptions: List<(Type, Type)>,
    pub type_equalities: List<crate::context::TypeEquality>,
    /// Qualified constructor values staged with the declaration transaction.
    pub constructor_values: Map<Text, crate::context::TypeScheme>,
    /// Memoized lexical source type lookups for the active immutable registry
    /// snapshot (bypassed whenever read observations or inline modules are active).
    pub(super) declaring_type_cache: std::cell::RefCell<DeclaringTypeCache>,
    // Forks share the accepted prelude. A successful local transaction
    // publishes only its own entries, even on the first write after a fork.
    inherited: Option<Shared<Map<Text, AcceptedSourceType>>>,
    completed: Map<Text, AcceptedSourceType>,
    /// Explicit type imports retain the lexical owner and exact source selected
    /// by the visibility check. A second distinct target invalidates the binding.
    pub(super) mounted_types: Map<(Text, Text), Option<(Text, super::source_declarations::SourceTypeDeclaration)>>,
    pub(super) pending: Map<Text, super::source_declarations::SourceTypeDeclaration>,
    /// Exact nominal back-edges permitted by the active payload traversal.
    pub(super) forward_payloads: Map<Text, super::source_declarations::SourceTypeDeclaration>,
    /// Completed alias bodies usable by this transaction's own proof queries.
    /// Other checkers see them only after the entire registration commits.
    staged_aliases: Map<Text, crate::protocol::AssociatedTypeAssignment>,
    /// Fully elaborated nested declarations. Only proof queries issued by
    /// this transaction may use their kind and arity before publication.
    pub(super) staged_heads: crate::protocol::DeclarationHeads,
    pub depth: usize,
    pub failure: Option<Text>,
    pub protocols: Map<Text, SourceProtocolRegistration>,
    /// Recursive-group `dyn` obligations deferred until every protocol in the
    /// active source registration transaction has its complete definition.
    pub(super) pending_dyn_checks: List<(Text, verum_ast::Span, verum_common::Set<Text>)>,
    pub variants: SourceVariantRegistration,
}

#[derive(Clone, Debug)]
struct AcceptedSourceType {
    declaration: super::source_declarations::SourceTypeDeclaration,
    /// The actual file used when this type was prepared. Its imports remain
    /// available when a later pass checks the item outside the lexical frame.
    lexical_source: Option<Shared<verum_ast::Module>>,
    /// Recursive declarations commit together and share their checked inputs.
    dependencies: Shared<ModuleDependencies>,
}

/// Immutable snapshot of `SourceTypeRegistration` tables populated by the
/// implicit prelude (`core.prelude.*`) for fast per-file forking (M2C-4 / T5591).
pub(crate) struct SourceTypeRegistrationSeed {
    completed: Shared<Map<Text, AcceptedSourceType>>,
    structural_methods: Map<Text, Vec<super::implementation_sources::ImportedStructuralMethod>>,
    headers: Vec<super::source_protocol_header::SourceProtocolHeader>,
    method_publications: Map<(Text, verum_ast::Span), List<(Text, Text)>>,
    record_constructors: Map<Text, Option<Shared<crate::context::ReturnedValue>>>,
}

impl SourceTypeRegistration {
    pub(crate) fn capture_seed(
        &self,
        frozen_deps: Option<(&verum_modules::ModuleRegistry, Shared<ModuleDependencies>)>,
    ) -> Option<SourceTypeRegistrationSeed> {
        if self.depth != 0
            || !self.pending.is_empty()
            || !self.protocols.is_empty()
            || !self.index_declarations.is_empty()
            || self.prepared_index_schemes.is_some()
            || self.failure.is_some()
        {
            return None;
        }
        // A new seed is flat, including when captured from an existing fork.
        // An explicitly frozen registry must replace every inherited receipt.
        let completed = if let Some(base) = &self.inherited
            && self.completed.is_empty()
            && frozen_deps.is_none()
        {
            base.clone()
        } else {
            let inherited = self
                .inherited
                .iter()
                .flat_map(|base| base.iter())
                .filter(|(key, _)| !self.completed.contains_key(key));
            let entries = inherited
                .chain(self.completed.iter())
                .map(|(key, accepted)| {
                    // A checker can be rebound after registration. Validate
                    // each old receipt before replacing it with the new one.
                    let dependencies = if let Some((registry, receipt)) = &frozen_deps {
                        if !accepted.dependencies.unchanged(registry) {
                            return None;
                        }
                        receipt.clone()
                    } else {
                        accepted.dependencies.clone()
                    };
                    let entry = AcceptedSourceType {
                        declaration: accepted.declaration.clone(),
                        lexical_source: accepted.lexical_source.clone(),
                        dependencies,
                    };
                    Some((key.clone(), entry))
                });
            Shared::new(entries.collect::<Option<_>>()?)
        };
        Some(SourceTypeRegistrationSeed {
            completed,
            structural_methods: self.structural_methods.clone(),
            headers: self.headers.clone(),
            method_publications: self.method_publications.clone(),
            record_constructors: self.record_constructors.clone(),
        })
    }

    pub(crate) fn from_seed(seed: &SourceTypeRegistrationSeed) -> Self {
        Self {
            inherited: (!seed.completed.is_empty()).then(|| seed.completed.clone()),
            structural_methods: seed.structural_methods.clone(),
            headers: seed.headers.clone(),
            method_publications: seed.method_publications.clone(),
            record_constructors: seed.record_constructors.clone(),
            ..Self::default()
        }
    }

    pub(super) fn observe_callable_inputs(&mut self, site: verum_ast::Span, inputs: Option<List<Type>>) {
        self.callable_inputs.entry(site).and_modify(|previous| {
            if *previous != inputs { *previous = None; }
        }).or_insert(inputs);
    }

    pub(super) fn proof_environment<'a>(
        &'a self, protocols: &'a [crate::protocol::WhereClause],
        callables: &'a Map<crate::ty::TypeVar, Type>,
    ) -> crate::protocol::ConstraintEnvironment<'a> {
        crate::protocol::ConstraintEnvironment::new(protocols, callables)
            .with_source_declarations(
                (!self.staged_heads.is_empty()).then_some(&self.staged_heads),
                self.headers.last().map(|header| header.declaration()),
            )
    }

    fn accepted(&self, key: &Text) -> Option<&AcceptedSourceType> {
        self.completed
            .get(key)
            .or_else(|| self.inherited.as_ref()?.get(key))
    }

    pub(super) fn declaration(&self, key: &Text) -> Option<&TypeDecl> {
        self.pending
            .get(key)
            .map(|decl| &**decl)
            .or_else(|| self.completed_declaration(key))
    }

    pub(super) fn declaration_matches(&self, key: &Text, declaration: &TypeDecl) -> Option<bool> {
        if let Some(pending) = self.pending.get(key) {
            return Some(pending.matches(declaration));
        }
        self.completed_source(key)
            .map(|source| source.matches(declaration))
    }

    pub(super) fn completed_source(
        &self, key: &Text,
    ) -> Option<&super::source_declarations::SourceTypeDeclaration> {
        self.accepted(key).map(|accepted| &accepted.declaration)
    }

    pub(super) fn completed_declaration(&self, key: &Text) -> Option<&TypeDecl> {
        self.completed_source(key).map(|source| &**source)
    }

    pub(super) fn is_completed(&self, key: &Text) -> bool {
        self.accepted(key).is_some()
    }

    pub(super) fn lexical_source(
        &self, key: &Text, declaration: &TypeDecl,
    ) -> Option<Shared<verum_ast::Module>> {
        let accepted = self.accepted(key)?;
        if !accepted.declaration.matches(declaration) {
            return None;
        }
        accepted.lexical_source.clone()
    }
}

#[derive(Debug)]
pub(crate) struct SourceProtocolRegistration {
    pub publications: Vec<crate::protocol::ProtocolBindingReceipt>,
    pub unifier_name: bool,
    pub defaults: Option<(verum_common::Set<Text>, verum_common::Set<Text>)>,
}

#[derive(Debug, Default)]
pub(crate) struct SourceVariantRegistration {
    pub names: List<(Text, Option<Text>)>,
    pub parents: List<(Text, Option<List<Text>>)>,
    pub records: List<(Text, Option<indexmap::IndexMap<Text, Type>>)>,
    pub paths: List<(Text, Option<List<crate::ty::PathConstructor>>)>,
    pub arities: List<(Text, Option<usize>)>,
    pub shared_names: Vec<(Text, Text)>,
    pub collisions: List<(Text, Text, Text)>,
}

impl SourceVariantRegistration {
    fn clear(&mut self) {
        self.names.clear();
        self.parents.clear();
        self.records.clear();
        self.paths.clear();
        self.arities.clear();
        self.shared_names.clear();
        self.collisions.clear();
    }
}

fn restore_entries<T>(target: &mut Map<Text, T>, journal: &mut List<(Text, Option<T>)>) {
    while let Some((name, previous)) = journal.pop() {
        match previous {
            Some(value) => {
                target.insert(name, value);
            }
            None => {
                target.remove(&name);
            }
        }
    }
}

impl super::TypeChecker {
    /// Existing derived fields, constructors and protocol publications belong
    /// to this checker. Rebinding one of their inputs requires a fresh checker.
    pub(super) fn require_source_dependencies(
        &mut self, key: &Text, span: verum_ast::Span,
    ) -> Result<()> {
        self.require_source_dependencies_in(key, span, None)
    }

    fn require_source_dependencies_in(
        &mut self, key: &Text, span: verum_ast::Span, snapshot: Option<&ModuleRegistry>,
    ) -> Result<()> {
        let Some(accepted) = self.source_type_registration.accepted(key) else {
            return Ok(());
        };
        let current;
        let registry = match snapshot {
            Some(snapshot) => snapshot,
            None => {
                current = self.module_registry.read().clone();
                &current
            }
        };
        if let Err(reason) = accepted.dependencies.reuse_in(registry) {
            let message: Text = format!("source dependencies changed while loading {key}: {reason}").into();
            if self.source_type_registration.depth != 0 {
                self.source_type_registration.failure = Some(message.clone());
            }
            return Err(TypeError::SourceRegistration { message, span });
        }
        Ok(())
    }

    /// The whole registration reads one immutable registry generation. Lazy
    /// writes still reach the live session registry, which is restored on exit.
    /// A changed observed input rolls back through the existing journals.
    fn observe_source_registration<T>(
        &mut self,
        declaration: &TypeDecl,
        key: &Text,
        (snapshot, reads): (ModuleRegistry, ModuleObservations),
        register: impl FnOnce(&mut Self) -> Result<T>,
    ) -> (Result<T>, Shared<ModuleDependencies>) {
        let live = std::mem::replace(
            &mut self.module_registry,
            Shared::new(parking_lot::RwLock::new(snapshot)),
        );
        let result = register(self);
        self.module_registry = live;
        let dependencies = reads.finish();
        let result = result.and_then(|value| {
            let current = self.module_registry.read().clone();
            dependencies.check(&current).map_err(|reason| TypeError::SourceRegistration {
                message: format!("source dependencies changed while loading {key}: {reason}").into(),
                span: declaration.span,
            })?;
            Ok(value)
        });
        (result, Shared::new(dependencies))
    }

    /// All declaration entry points share the source-load transaction. A
    /// provisional recursive carrier is usable only until this whole load
    /// succeeds; a later field or dependency error rolls its namespace back.
    pub(super) fn with_source_type_registration<T>(
        &mut self,
        declaration: &(impl super::source_declarations::SourceTypeDeclarationRef + ?Sized),
        key: Text,
        register: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let decl_ref = declaration.as_type_decl();
        if self
            .source_type_registration
            .pending
            .get(&key)
            .is_some_and(|pending| !pending.matches(decl_ref))
        {
            let message: Text =
                format!("conflicting source declarations while loading {key}").into();
            self.source_type_registration.failure = Some(message.clone());
            return Err(TypeError::SourceRegistration {
                message,
                span: decl_ref.span,
            });
        }
        let outermost = self.source_type_registration.depth == 0;
        // An eager second pass replaces the completed entry on commit. Include
        // its prior inputs in the new receipt before opening either journal.
        // Nested loads already operate on the outer transaction's recorder.
        let observation = outermost.then(|| self.module_registry.read().observe_snapshot());
        self.require_source_dependencies_in(
            &key, decl_ref.span, observation.as_ref().map(|(registry, _)| registry),
        )?;
        if outermost {
            self.ctx.begin_type_definition_journal();
            self.unifier.begin_variant_registration_journal();
        }
        self.source_type_registration
            .pending
            .insert(key.clone(), declaration.to_source_declaration());
        if matches!(
            decl_ref.body,
            verum_ast::TypeDeclBody::Protocol(_) | verum_ast::TypeDeclBody::Coinductive(_)
        ) {
            self.source_type_registration
                .protocols
                .entry(key.clone())
                .or_insert_with(|| SourceProtocolRegistration {
                    publications: Vec::new(),
                    unifier_name: self.unifier.protocol_name_is_registered(&key),
                    defaults: self.protocols_with_known_defaults.get(&key).cloned(),
                });
        }
        let previous_arity = self.type_generics_count.get(&decl_ref.name.name).copied();
        self.source_type_registration
            .variants
            .arities
            .push((decl_ref.name.name.clone(), previous_arity));
        self.source_type_registration.depth += 1;
        // Eager preparation and lazy loads share the declaration's lexical
        // imports. A prior consumer may have populated the nominal cache
        // before this module reaches its ordinary two-pass registration.
        let register = |checker: &mut Self| {
            let owner = checker.current_module_path.clone();
            let has_source = key == Self::source_type_declaration_key(&owner, &decl_ref.name.name)
                && (checker.source_type_registration.local_declarations.iter()
                    .any(|(path, _)| path == &owner)
                    || checker.inline_modules.contains_key(&owner)
                    || checker.registered_module_with_path_aliases(&owner)
                        .is_some_and(|module| !module.ast.items.is_empty()));
            if has_source {
                checker.with_source_signature_scope(&owner, register)
            } else {
                register(checker)
            }
        };
        let (mut result, dependencies) = if let Some(observation) = observation {
            let (result, reads) = self.observe_source_registration(decl_ref, &key, observation, register);
            (result, Some(reads))
        } else {
            (register(self), None)
        };
        self.source_type_registration.depth -= 1;
        if let Err(error) = &result {
            self.source_type_registration.failure = Some(error.to_string().into());
        } else if !outermost {
            let (arity, alias) = self.completed_protocol_type_authority(&key, decl_ref);
            self.source_type_registration.staged_heads.insert(key.clone(), (decl_ref.body.kind(), arity));
            if let Some(alias) = alias {
                self.source_type_registration.staged_aliases.insert(key.clone(), alias);
            }
        }
        if outermost {
            self.source_type_registration.staged_heads.clear();
            self.source_type_registration.staged_aliases.clear();
            if self.source_type_registration.failure.is_none()
                && !self.source_type_registration.pending_dyn_checks.is_empty()
            {
                let pending_dyn_checks: List<_> = self
                    .source_type_registration
                    .pending_dyn_checks
                    .drain(..)
                    .collect();
                for (protocol_name, span, available) in pending_dyn_checks {
                    if let Err(error) = self.check_registered_protocol_object_safety(
                        &protocol_name,
                        &available,
                        span,
                    ) {
                        self.source_type_registration.failure = Some(error.to_string().into());
                        result = Err(error);
                        break;
                    }
                }
            } else {
                self.source_type_registration.pending_dyn_checks.clear();
            }
            if let Some(failure) = self.source_type_registration.failure.take() {
                self.ctx.finish_type_definition_journal(false);
                self.finish_source_variant_registrations(false);
                self.source_type_registration.constructor_values.clear();
                for (name, binding) in self.source_type_registration.protocols.drain() {
                    for publication in binding.publications.into_iter().rev() {
                        self.protocol_checker
                            .write()
                            .restore_protocol_binding(publication);
                    }
                    self.unifier
                        .restore_protocol_name(name.clone(), binding.unifier_name);
                    match binding.defaults {
                        Some(defaults) => {
                            self.protocols_with_known_defaults.insert(name, defaults);
                        }
                        None => {
                            self.protocols_with_known_defaults.remove(&name);
                        }
                    }
                }
                for (key, declaration) in self.source_type_registration.pending.drain() {
                    // Pass one may precede this transaction. Only this exact
                    // declaration owns its restored forward placeholder. Keep
                    // previously accepted carriers and another owner's local
                    // placeholder; the journal already restored their aliases.
                    for name in [&key, &declaration.name.name] {
                        if matches!(self.ctx.type_defs.get(name), Some(Type::Placeholder { name: owner, .. }) if owner == &key)
                        {
                            self.ctx.type_defs.remove(name);
                        }
                    }
                }
                return match result {
                    Err(error) => Err(error),
                    Ok(_) => Err(TypeError::SourceRegistration {
                        message: format!("source declaration load for {key} failed: {failure}")
                            .into(),
                        span: decl_ref.span,
                    }),
                };
            }
            self.source_type_registration.protocols.clear();
            self.ctx.finish_type_definition_journal(true);
            self.finish_source_variant_registrations(true);
            let pending: List<_> = self.source_type_registration.pending.drain().collect();
            for (key, declaration) in &pending {
                let (arity, alias) = self.completed_protocol_type_authority(key, declaration);
                self.protocol_checker.write().register_type_declaration_kind(
                    key.clone(), declaration.body.kind(), arity, alias,
                );
                self.publish_context_protocol_binding(declaration, key, key.clone());
                // Loading a dependency does not mount its short name. Only a
                // surviving lexical type binding publishes that context name.
                if matches!(self.ctx.lookup_type(&declaration.name.name),
                    Some(Type::Named { path, .. }) if self.path_to_string(path) == *key)
                {
                    self.publish_context_protocol_binding(declaration, key, declaration.name.name.clone());
                }
            }
            // Lazy loads may finish inside a temporary value scope. Canonical
            // constructor identity survives it only after the entire load succeeds.
            for (name, constructor) in self.source_type_registration.constructor_values.drain() {
                self.ctx.env.insert_root(name, constructor);
            }
            let dependencies = dependencies.expect("outermost registration observes its dependencies");
            let lexical = &self.source_type_registration.local_declarations;
            self.source_type_registration.completed.extend(pending.into_iter().map(|(key, declaration)| {
                let owner = key.rsplit_once('.').map_or("", |(path, _)| path);
                let lexical_source = lexical.iter().rev()
                    .find(|(path, _)| path.as_str() == owner)
                    .map(|(_, file)| file.clone());
                (key, AcceptedSourceType { declaration, lexical_source, dependencies: dependencies.clone() })
            }));
        }
        result
    }

    /// Normalize only a fully checked alias, preserving its predicate, binder roles
    /// and exact owner. Keep the named subject separately for implementation lookup.
    pub(super) fn staged_proof_receiver(&self, subject: &Type, span: verum_ast::Span)
        -> Result<Option<Type>>
    {
        use crate::ty::{Substitution, nominal_path_name};
        if self.source_type_registration.staged_aliases.is_empty() {
            return Ok(None);
        }
        let mut expanded = None;
        let mut visited = verum_common::Set::new();
        loop {
            let (key, arguments) = match expanded.as_ref().unwrap_or(subject) {
                Type::Named { path, args } => match nominal_path_name(path) {
                    Some(name) => (Text::from(name.as_ref()), args),
                    None => break,
                },
                Type::Generic { name, args } => (name.clone(), args),
                _ => break,
            };
            let Some(alias) = self.source_type_registration.staged_aliases.get(&key) else { break };
            if !visited.insert(key.clone()) {
                return Err(TypeError::OtherWithCodeSpanned { code: "E405".into(),
                    msg: format!("cyclic alias `{key}` in a protocol obligation").into(), span });
            }
            expanded = Some(alias.instantiate(arguments, &Substitution::new())
                .map_err(|msg| TypeError::OtherWithCodeSpanned { code: "E405".into(), msg, span })?);
        }
        Ok(expanded)
    }

    /// Canonicalize only slots listed by the selected declaration. The same
    /// checked mixed-family carrier supplies role, domain and capture-safe
    /// substitution to protocol proofs; spelling is never an argument binder.
    fn completed_protocol_type_authority(
        &self, key: &Text, declaration: &TypeDecl,
    ) -> (Option<usize>, Option<crate::protocol::AssociatedTypeAssignment>) {
        use crate::context::GenericBinder;
        let Some(Type::Record(roster)) = self.ctx.lookup_type(&format!("__type_params_{key}")) else {
            return (None, None);
        };
        let arity = Some(roster.len());
        if !matches!(declaration.body, verum_ast::TypeDeclBody::Alias(_)) {
            return (arity, None);
        }
        let alias = (|| {
            let body = self.unifier.alias_binding(key).0?;
            let mut named = indexmap::IndexMap::new();
            let mut parameters = List::new();
            for (name, role) in roster {
                let role = self.substitute_declared_named_slots(role, &named).ok()?;
                let binder = match GenericBinder::declared(&role) {
                    Ok(binder) => binder,
                    Err(_) if matches!(&role, Type::Named { path, args }
                        if args.is_empty() && path.as_ident().is_some_and(|ident| ident.name == *name))
                        || matches!(&role, Type::Generic { name: own, args } if args.is_empty() && own == name) => {
                        let variable = crate::ty::TypeVar::fresh();
                        named.insert(name.clone(), Type::Var(variable));
                        GenericBinder::Type(variable)
                    }
                    _ => return None,
                };
                parameters.push(binder);
            }
            let body = self.substitute_declared_named_slots(&body, &named).ok()?;
            crate::protocol::AssociatedTypeAssignment::mixed_family(parameters, body).ok()
        })();
        // Failure retains Alias kind, so it cannot become nominal disjointness.
        (arity, alias)
    }

    pub(super) fn journal_variant_parent(&mut self, name: &Text) {
        if self.source_type_registration.depth != 0 {
            let previous = self.variant_constructor_parents.get(name).cloned();
            self.source_type_registration
                .variants
                .parents
                .push((name.clone(), previous));
        }
    }

    pub(super) fn journal_variant_record(&mut self, name: &Text) {
        if self.source_type_registration.depth != 0 {
            let previous = self.variant_record_fields.get(name).cloned();
            self.source_type_registration
                .variants
                .records
                .push((name.clone(), previous));
        }
    }

    pub(super) fn journal_variant_paths(&mut self, name: &Text) {
        if self.source_type_registration.depth != 0 {
            let previous = self.hit_path_constructors.get(name).cloned();
            self.source_type_registration
                .variants
                .paths
                .push((name.clone(), previous));
        }
    }

    pub(super) fn finish_source_variant_registrations(&mut self, commit: bool) {
        self.unifier.finish_variant_registration_journal(commit);
        let variants = &mut self.source_type_registration.variants;
        if commit {
            // The shared registry only receives complete declaration groups.
            // No failed group's provisional name can escape to another checker.
            if !variants.shared_names.is_empty() {
                let mut registry = self.protocol_checker.write();
                for (signature, name) in variants.shared_names.drain(..) {
                    registry.register_variant_type_name(signature, name);
                }
            }
            if !variants.collisions.is_empty() {
                self.variant_collision_log
                    .extend(variants.collisions.drain(..));
            }
            variants.clear();
        } else {
            restore_entries(&mut self.variant_type_names, &mut variants.names);
            restore_entries(&mut self.variant_constructor_parents, &mut variants.parents);
            restore_entries(&mut self.variant_record_fields, &mut variants.records);
            restore_entries(&mut self.hit_path_constructors, &mut variants.paths);
            restore_entries(&mut self.type_generics_count, &mut variants.arities);
            variants.shared_names.clear();
            variants.collisions.clear();
        }
    }
}
